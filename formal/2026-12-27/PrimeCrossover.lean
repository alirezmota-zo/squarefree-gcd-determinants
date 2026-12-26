import PrimeLoss

/-! The pure prime-power chain in the actual determinant problem. -/
namespace PrimeCubeGrid
open Finset
noncomputable section

def MinimizesAt (α : ℝ) (n : ℕ) (U : Finset ℕ) : Prop :=
  U.card = n ∧ (∀ a ∈ U, a ≠ 0) ∧
    ∀ S : Finset ℕ, S.card = n → (∀ a ∈ S, a ≠ 0) → gcdDet α U ≤ gcdDet α S

theorem dyadic_feasible (n : ℕ) :
    (dyadicChain n).card = n ∧ ∀ a ∈ dyadicChain n, a ≠ 0 := by
  constructor
  · unfold dyadicChain
    rw [card_image_of_injective _ (pow_right_strictMono₀ (by norm_num : (1:ℕ)<2)).injective,card_range]
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact pow_ne_zero _ (by norm_num)

theorem prime_chain_iff (α : ℝ) (ha : 0 < α) (n : ℕ) (hn : 2 ≤ n) :
    MinimizesAt α n (dyadicChain n) ↔
      primeLoss α 3 * ((n/2:ℕ):ℝ) ≤ primeLoss α 2 := by
  constructor
  · intro hu
    let P : Finset ℕ := {2,3}
    have hP : ∀ p ∈ P,p.Prime := by simp [P,Nat.prime_two,Nat.prime_three]
    let j : P := ⟨2,by simp [P]⟩
    let l : P := ⟨3,by simp [P]⟩
    let w := fun p : P => primeLoss α p.val
    have hl : l ≠ j := by intro he; have := congrArg Subtype.val he; simp [l,j] at this
    have hmax : ∀ i, i ≠ j → w i ≤ w l :=
      fun p hp => next_loss α ha _ (hP _ p.property) (fun h => hp (Subtype.ext h))
    apply (chain_optimal_iff n n hn (by omega) j l hl w
      (loss_pos α ha 3 Nat.prime_three).le hmax).mp
    intro T hT ht
    have hcard : (T.image (powerPack P n)).card = n := by
      rw [card_image_of_injective _ (powerPack_injective P hP n),ht]
    have hpos : ∀ a ∈ T.image (powerPack P n), a ≠ 0 := by
      intro a h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact powerPack_ne_zero P hP n x
    have hh := hu.2.2 _ hcard hpos
    rw [dyadic_det α ha n (by omega),packed_det α ha P hP n T hT,
      Real.exp_le_exp,neg_le_neg_iff] at hh
    rw [chain_loss n n (by omega) (by omega)]
    exact hh
  · intro h
    refine ⟨(dyadic_feasible n).1,(dyadic_feasible n).2,?_⟩
    intro S hs hp
    obtain ⟨V,hv,hp',hd,hbound⟩ := arithmetic_compression α ha S hp
    obtain ⟨P,m,T,hP,h2,_,_,hT,ht,hpack⟩ := divisor_representation V hp' hd
    let j : P := ⟨2,h2⟩
    let w := fun p : P => primeLoss α p.val
    have hw : ∀ i, i ≠ j → w i ≤ primeLoss α 3 :=
      fun p hp => next_loss α ha _ (hP _ p.property) (fun h => hp (Subtype.ext h))
    apply le_trans _ hbound
    rw [←hpack,packed_det α ha P hP m T hT,dyadic_det α ha n (by omega),
      Real.exp_le_exp,neg_le_neg_iff]
    have hn' : T.card = n := ht.trans (hv.trans hs)
    rw [←hn']
    apply dominant_chain_upper m T hT (card_pos.mp (by omega)) j w (primeLoss α 3)
      (loss_pos α ha 3 Nat.prime_three).le hw
    rw [hn']
    exact h

theorem unique_closed_minimizer (α : ℝ) (ha : 0 < α) (n : ℕ) (hn : 2 ≤ n)
    (h : primeLoss α 3 * ((n/2:ℕ):ℝ) < primeLoss α 2)
    (S : Finset ℕ) (hu : MinimizesAt α n S)
    (hd : ∀ a ∈ S,∀ d,d ∣ a → d ∈ S) : S = dyadicChain n := by
  obtain ⟨P,m,T,hP,h2,_,hs,hT,ht,hpack⟩ := divisor_representation S hu.2.1 hd
  let j : P := ⟨2,h2⟩
  let w := fun p : P => primeLoss α p.val
  have hw : ∀ i, i ≠ j → w i ≤ primeLoss α 3 :=
    fun p hp => next_loss α ha _ (hP _ p.property) (fun h => hp (Subtype.ext h))
  have he := hu.2.2 _ (dyadic_feasible n).1 (dyadic_feasible n).2
  rw [←hpack,packed_det α ha P hP m T hT,dyadic_det α ha n (by omega),
    Real.exp_le_exp,neg_le_neg_iff] at he
  have hn' := ht.trans hu.1
  rw [←hn'] at h he
  have heq := strict_chain T hT (card_pos.mp (by omega)) (by omega) j w (primeLoss α 3)
    (loss_pos α ha 3 Nat.prime_three).le hw h he
  rw [hn'] at heq
  rw [←hpack,heq,packed_chain P h2 m n (by omega)]

theorem first_failing_cardinality (α : ℝ) (ha : 0 < α) (n : ℕ) (hn : 2 ≤ n) :
    ¬ MinimizesAt α n (dyadicChain n) ↔
      2*(⌊primeLoss α 2 / primeLoss α 3⌋₊+1) ≤ n := by
  rw [prime_chain_iff α ha n hn,not_le]
  exact first_loss_size n _ _ (loss_pos α ha 2 Nat.prime_two).le (loss_pos α ha 3 Nat.prime_three)

#print axioms dyadic_feasible
#print axioms prime_chain_iff
#print axioms unique_closed_minimizer
#print axioms first_failing_cardinality
end
end PrimeCubeGrid
