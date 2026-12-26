import TwoLayers

/-! Passage from logarithmic projection loss to the arithmetic determinant. -/
namespace PrimeCubeGrid
open Finset
noncomputable section

def primeLoss (α : ℝ) (p : ℕ) := -Real.log (1 - ((p : ℝ)^(-α))^2)

def dyadicChain (n : ℕ) := (range n).image (fun k => (2 : ℕ)^k)

theorem ratio_between (α : ℝ) (ha : 0 < α) (p : ℕ) (hp : p.Prime) :
    0 < (p : ℝ)^(-α) ∧ (p : ℝ)^(-α) < 1 := by
  have h1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)⟩

theorem loss_pos (α : ℝ) (ha : 0 < α) (p : ℕ) (hp : p.Prime) :
    0 < primeLoss α p := by
  obtain ⟨h,h'⟩ := ratio_between α ha p hp
  exact neg_pos.mpr (Real.log_neg (by nlinarith) (by nlinarith))

theorem next_loss (α : ℝ) (ha : 0 < α) (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    primeLoss α p ≤ primeLoss α 3 := by
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 3) h3 (neg_nonpos.mpr ha.le)
  obtain ⟨hx,hy⟩ := ratio_between α ha 3 Nat.prime_three
  obtain ⟨hz,_⟩ := ratio_between α ha p hp
  unfold primeLoss
  norm_num at hx hy ⊢
  exact Real.log_le_log (by nlinarith) (by nlinarith)

theorem packed_chain (P : Finset ℕ) (h2 : 2 ∈ P) (m n : ℕ) (hs : n ≤ m+1) :
    (layer (⟨2,h2⟩ : P) (fun _ => (0 : Fin (m+1))) n).image (powerPack P m)
      = dyadicChain n := by
  let j : P := ⟨2,h2⟩
  have pack : ∀ x ∈ layer j (fun _ => (0 : Fin (m+1))) n,
      powerPack P m x = 2^(x j).val := by
    intro x hx
    unfold powerPack
    rw [prod_eq_single j]
    · intro i _ hi
      rw [(mem_layer.mp hx).2 i hi]; simp
    · exact fun h => False.elim (h (mem_univ _))
  ext a
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(x j).val,mem_range.mpr (mem_layer.mp hx).1,(pack x hx).symm⟩
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    let i : Fin (m+1) := ⟨k,lt_of_lt_of_le (mem_range.mp hk) hs⟩
    let x := replaceAt (fun _ : P => (0 : Fin (m+1))) j i
    have hx : x ∈ layer j (fun _ => (0 : Fin (m+1))) n := by
      apply mem_layer.mpr
      exact ⟨by simpa [x,replaceAt,i] using mem_range.mp hk,fun a ha => by simp [x,replaceAt,ha]⟩
    exact mem_image.mpr ⟨x,hx,(pack x hx).trans (by simp [x,replaceAt,i])⟩


theorem packed_det (α : ℝ) (ha : 0 < α) (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (m : ℕ) (T : Finset (P → Fin (m+1))) (hT : ProductDownset m T) :
    gcdDet α (T.image (powerPack P m)) =
      Real.exp (-weightedLoss T (fun p : P => primeLoss α p.val)) := by
  have hIm : (univ.image (fun x:T => powerPack P m x.val)) = T.image (powerPack P m) := by
    ext v
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  let r := fun p : P => (p.val:ℝ)^(-α)
  have hdet : gcdDet α (T.image (powerPack P m)) =
      ((productKernel m r).submatrix (fun i:T => i.val) (fun i:T => i.val)).det := by
    rw [gcdDet,←hIm,det_image_injective (fun x:T => powerPack P m x.val)
      (fun _ _ h => Subtype.ext (powerPack_injective P hP m h)) (normalizedGCD α)]
    apply congrArg Matrix.det
    ext a b
    exact gcd_entry_pack α P m hP a.val b.val
  rw [hdet,product_downset_det m r T hT,weightedLoss,←Finset.sum_neg_distrib,Real.exp_sum]
  apply prod_congr rfl
  intro p _
  have hpos : 0 < 1 - (r p)^2 := by
    obtain ⟨hx,hy⟩ := ratio_between α ha p.val (hP _ p.property)
    unfold r
    nlinarith
  change (1-(r p)^2)^(projectionLoss m T p) =
    Real.exp (-(-Real.log (1-(r p)^2) * (projectionLoss m T p:ℝ)))
  rw [neg_mul,neg_neg,mul_comm,Real.exp_nat_mul,Real.exp_log hpos]

theorem divisor_representation (S : Finset ℕ) (hS : ∀ a ∈ S, a ≠ 0)
    (hd : ∀ a ∈ S,∀ d,d ∣ a → d ∈ S) :
    ∃ (P : Finset ℕ) (m : ℕ) (T : Finset (P → Fin (m+1))),
      (∀ p ∈ P, p.Prime) ∧ 2 ∈ P ∧ 3 ∈ P ∧ S.card ≤ m+1 ∧
      ProductDownset m T ∧ T.card = S.card ∧ T.image (powerPack P m) = S := by
  obtain ⟨Q,hQ,hSQ⟩ := prime_support_exists S
  let P := insert 2 (insert 3 Q)
  have hP : ∀ p ∈ P,p.Prime := by
    intro p hp
    simp only [P,mem_insert] at hp
    rcases hp with rfl|rfl|h
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact hQ _ h
  have hSP : ∀ a ∈ S, a.primeFactors ⊆ P := by
    intro a ha i hi
    exact mem_insert_of_mem (mem_insert_of_mem (hSQ _ ha hi))
  obtain ⟨M,hM⟩ := exponent_bound_exists P S
  let m := M + S.card
  have hb : ∀ a ∈ S,∀ p ∈ P,a.factorization p ≤ m :=
    fun a ha p hp => (hM a ha p hp).trans (Nat.le_add_right _ _)
  let f := exponentMap P S m hb
  have pack : ∀ x : S, powerPack P m (f x) = x.val := pack_exponent P S m hS hSP hb
  refine ⟨P,m,univ.image f,hP,by simp [P],by simp [P],by unfold m; omega,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    have hdvd : powerPack P m y ∣ a.val := by
      rw [←pack a]
      exact prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow _ (Fin.le_def.mp (hy p)))
    let b : S := ⟨_,hd _ a.property _ hdvd⟩
    exact mem_image.mpr ⟨b,mem_univ _,powerPack_injective P hP m (pack b)⟩
  · rw [card_image_of_injective _ (exponentMap_injective P S m hS hSP hb)]
    simp
  · ext a
    rw [image_image]
    simp only [mem_image,Function.comp_apply,mem_univ,true_and,pack]
    exact ⟨fun ⟨x,h⟩ => h ▸ x.property, fun h => ⟨⟨a,h⟩,rfl⟩⟩


theorem dyadic_det (α : ℝ) (ha : 0 < α) (n : ℕ) (hn : 0 < n) :
    gcdDet α (dyadicChain n) = Real.exp (-(primeLoss α 2 * ((n-1:ℕ):ℝ))) := by
  let P : Finset ℕ := {2}
  have hP : ∀ p ∈ P,p.Prime := by simp [P,Nat.prime_two]
  rw [←packed_chain P (by simp [P]) n n (by omega),
    packed_det α ha P hP n _ (layer_closed _ n n),chain_loss n n (by omega) hn]

theorem primeLoss_formula (α : ℝ) (p : ℕ) (hp : p.Prime) :
    primeLoss α p = -Real.log (1 - (p:ℝ)^(-(2*α))) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  unfold primeLoss
  rw [←Real.rpow_mul_natCast h.le]
  norm_num
  ring_nf

#print axioms ratio_between
#print axioms loss_pos
#print axioms next_loss
#print axioms packed_chain
#print axioms packed_det
#print axioms divisor_representation
#print axioms dyadic_det
#print axioms primeLoss_formula
end
end PrimeCubeGrid
