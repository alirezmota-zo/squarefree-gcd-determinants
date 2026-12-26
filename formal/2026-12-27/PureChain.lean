import ChainProjectionCertificate

/-! The strict case of the chain criterion on a finite exponent grid. -/
namespace PrimeCubeGrid
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

def layer (j : I) (b : I → Fin (m+1)) (t : ℕ) : Finset (I → Fin (m+1)) :=
  ((univ : Finset (Fin (m+1))).filter fun a => a.val < t).image fun a => replaceAt b j a

theorem mem_layer {j : I} {b x : I → Fin (m+1)} {t : ℕ} :
    x ∈ layer j b t ↔ (x j).val < t ∧ ∀ i, i ≠ j → x i = b i := by
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ⟨by simpa [replaceAt] using (mem_filter.mp ha).2,fun i hi => by simp [replaceAt, hi]⟩
  · rintro ⟨ha,h⟩
    refine mem_image.mpr ⟨x j,mem_filter.mpr ⟨mem_univ _,ha⟩,?_⟩
    funext i
    by_cases hi : i = j
    · simp [replaceAt,hi]
    · simp [replaceAt,hi,h i hi]

theorem card_layer (j : I) (b : I → Fin (m+1)) (t : ℕ) (ht : t ≤ m+1) :
    (layer j b t).card = t := by
  unfold layer
  rw [card_image_of_injective _ (by
    intro a a' heq
    simpa [replaceAt] using congrFun heq j)]
  let f : Fin t → Fin (m+1) := Fin.castLE ht
  have image : univ.image f = univ.filter (fun a : Fin (m+1) => a.val < t) := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_univ _,i.isLt⟩
    · intro ha
      exact mem_image.mpr ⟨⟨a.val,(mem_filter.mp ha).2⟩,mem_univ _,rfl⟩
  rw [←image,card_image_of_injective _ (by
    intro i i' heq
    exact Fin.ext (congrArg (fun x : Fin (m+1) => x.val) heq)),card_univ,Fintype.card_fin]

theorem layer_closed (j : I) (m t : ℕ) :
    ProductDownset m (layer j (fun _ => (0 : Fin (m+1))) t) := by
  intro x hx y hy
  obtain ⟨hxj,hx0⟩ := mem_layer.mp hx
  refine mem_layer.mpr ⟨lt_of_le_of_lt (Fin.le_def.mp (hy j)) hxj,fun i hi => ?_⟩
  exact le_antisymm ((hy i).trans_eq (hx0 i hi)) (Fin.zero_le _)

theorem projection_one_chain (T : Finset (I → Fin (m+1))) (hT : ProductDownset m T)
    (hn : T.Nonempty) (j : I) (hs : T.card ≤ m+1)
    (hJ : (T.image (fun x => replaceAt x j 0)).card ≤ 1) :
    T = layer j (fun _ => (0 : Fin (m+1))) T.card := by
  let z := fun _ : I => (0 : Fin (m+1))
  obtain ⟨v,hv⟩ := hn
  have hz : z ∈ T := hT v hv z (fun _ => Fin.zero_le _)
  apply eq_of_subset_of_card_le _ (le_of_eq (card_layer j z T.card hs))
  intro x hx
  have hzero : ∀ i, i ≠ j → x i = z i := by
    have h := card_le_one.mp hJ _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hz)
    intro i hi
    simpa [replaceAt,hi] using congrFun h i
  refine mem_layer.mpr ⟨?_,hzero⟩
  have hsub : layer j z ((x j).val + 1) ⊆ T := by
    intro y hy
    obtain ⟨hyj,hy0⟩ := mem_layer.mp hy
    apply hT x hx
    intro i
    by_cases hi : i = j
    · subst i
      exact Fin.le_def.mpr (Nat.le_of_lt_succ hyj)
    · rw [hy0 i hi]
      exact Fin.zero_le _
  have hcard := card_le_card hsub
  rw [card_layer j z _ (x j).isLt] at hcard
  exact hcard

def weightedLoss (T : Finset (I → Fin (m+1))) (w : I → ℝ) : ℝ :=
  ∑ i : I, w i * (projectionLoss m T i : ℝ)

theorem strict_chain (T : Finset (I → Fin (m+1))) (hT : ProductDownset m T)
    (hn : T.Nonempty) (hs : T.card ≤ m+1) (j : I) (w : I → ℝ)
    (W : ℝ) (hW : 0 ≤ W) (hw : ∀ i, i ≠ j → w i ≤ W)
    (hdom : W*((T.card/2:ℕ):ℝ) < w j)
    (he : w j * ((T.card-1:ℕ):ℝ) ≤ weightedLoss T w) :
    T = layer j (fun _ => (0 : Fin (m+1))) T.card := by
  apply projection_one_chain T hT hn j hs
  let J := (T.image (fun x => replaceAt x j 0)).card
  change J ≤ 1
  by_contra! h
  have hj : J ≤ T.card := card_image_le
  have hlt : (0:ℝ) < ((J-1:ℕ):ℝ) := by exact_mod_cast (show 0 < J-1 by omega)
  apply (not_lt_of_ge he)
  apply lt_of_le_of_lt (weighted_projection_bound m T hT j w W hW hw)
  change w j*((T.card-J:ℕ):ℝ) + W*((T.card/2*(J-1):ℕ):ℝ) < _
  rw [Nat.cast_mul,←mul_assoc]
  calc
    _ < w j*((T.card-J:ℕ):ℝ)+w j*((J-1:ℕ):ℝ) :=
      add_lt_add_right (mul_lt_mul_of_pos_right hdom hlt) _
    _ = _ := by rw [←mul_add,←Nat.cast_add,show T.card-J+(J-1)=T.card-1 by omega]

#print axioms mem_layer
#print axioms card_layer
#print axioms layer_closed
#print axioms projection_one_chain
#print axioms strict_chain
end
end PrimeCubeGrid
