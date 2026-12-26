import PureChain

/-! Two parallel initial segments and the exact weighted criterion. -/
namespace PrimeCubeGrid
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

theorem positive_in_layer (j : I) (b : I → Fin (m+1)) (hb : b j = 0)
    (t : ℕ) (ht : t ≤ m+1) (hp : 0 < t) :
    ((layer j b t).filter (fun x => 0 < (x j).val)).card = t-1 := by
  have hmem : b ∈ layer j b t := mem_layer.mpr ⟨by simpa [hb],fun _ _ => rfl⟩
  have eq : (layer j b t).filter (fun x => 0 < (x j).val) = (layer j b t).erase b := by
    ext x
    rw [mem_filter,mem_erase]
    constructor
    · rintro ⟨hx,hp'⟩
      refine ⟨?_,hx⟩
      rintro rfl
      simp [hb] at hp'
    · rintro ⟨hne,hx⟩
      refine ⟨hx,Nat.pos_of_ne_zero fun he => hne ?_⟩
      funext i
      by_cases hi : i = j
      · subst i
        rw [hb]
        exact Fin.ext he
      · exact (mem_layer.mp hx).2 i hi
  rw [eq,card_erase_of_mem hmem,card_layer j b t ht]

theorem loss_away {T : Finset (I → Fin (m+1))} (hT : ProductDownset m T) (i : I)
    (hi : ∀ x ∈ T, x i = 0) : projectionLoss m T i = 0 := by
  rw [projectionLoss_positive_slice m T hT i,card_eq_zero,filter_eq_empty_iff]
  intro x hx
  simp [hi x hx]

theorem chain_loss (m t : ℕ) (ht : t ≤ m+1) (hp : 0 < t) (j : I) (w : I → ℝ) :
    weightedLoss (layer j (fun _ => (0 : Fin (m+1))) t) w = w j * ((t-1:ℕ):ℝ) := by
  unfold weightedLoss
  rw [sum_eq_single j]
  · rw [projectionLoss_positive_slice m _ (layer_closed j m t) j,
      positive_in_layer j _ rfl t ht hp]
  · intro i _ hi
    rw [loss_away (layer_closed j m t) i (fun _ hx => (mem_layer.mp hx).2 i hi)]
    simp
  · exact fun h => False.elim (h (mem_univ _))


theorem two_layers (m n : ℕ) (hn : 2 ≤ n) (hs : n ≤ m+1)
    (j l : I) (hl : l ≠ j) (w : I → ℝ) :
    ∃ T : Finset (I → Fin (m+1)), ProductDownset m T ∧ T.card = n ∧
      weightedLoss T w = w j * ((n-2:ℕ):ℝ) + w l * ((n/2:ℕ):ℝ) := by
  let d := n/2
  let c := n-d
  have hd : 0 < d := by unfold d; omega
  have hdc : d ≤ c := by unfold c d; omega
  have hc : c ≤ m+1 := by unfold c; omega
  let z : I → Fin (m+1) := fun _ => 0
  let b := replaceAt z l (⟨1,by omega⟩ : Fin (m+1))
  have hb : (b l).val = 1 := by simp [b,replaceAt]
  have hbi : ∀ i, i ≠ l → b i = 0 := by intro i hi; simp [b,replaceAt,hi,z]
  let A := layer j z c
  let B := layer j b d
  have ha : ∀ x ∈ A, (x l).val = 0 := by
    intro x hx
    rw [(mem_layer.mp hx).2 l hl]; rfl
  have hb' : ∀ x ∈ B, (x l).val = 1 := by
    intro x hx
    rw [(mem_layer.mp hx).2 l hl]; exact hb
  have dis : Disjoint A B := disjoint_left.mpr (by
    intro x hx hy
    have hh := ha x hx
    have hh' := hb' x hy
    omega)
  have sz : (A ∪ B).card = n := by
    rw [card_union_of_disjoint dis,card_layer j z c hc,card_layer j b d (hdc.trans hc)]
    unfold c d
    omega
  have closed : ProductDownset m (A ∪ B) := by
    intro x hx y hy
    rcases mem_union.mp hx with h|h
    · exact mem_union_left B (layer_closed j m c x h y hy)
    have hj := lt_of_le_of_lt (Fin.le_def.mp (hy j)) (mem_layer.mp h).1
    have hz : ∀ i, i ≠ j → i ≠ l → y i = 0 := by
      intro i hij hil
      have hi := hy i
      rw [(mem_layer.mp h).2 i hij,hbi i hil] at hi
      exact le_antisymm hi (Fin.zero_le _)
    by_cases h0 : (y l).val = 0
    · refine mem_union_left B (mem_layer.mpr ⟨hj.trans_le hdc,?_⟩)
      intro i hi
      by_cases hi' : i = l
      · subst i; exact Fin.ext h0
      · exact hz i hi hi'
    · refine mem_union_right A (mem_layer.mpr ⟨hj,?_⟩)
      intro i hi
      by_cases hi' : i = l
      · subst i
        apply Fin.ext
        have hy' := Fin.le_def.mp (hy l)
        rw [hb' x h] at hy'
        omega
      · rw [hbi i hi']; exact hz i hi hi'
  refine ⟨A ∪ B,closed,sz,?_⟩
  have pj : projectionLoss m (A ∪ B) j = n-2 := by
    rw [projectionLoss_positive_slice m _ closed, filter_union, card_union_of_disjoint
      (dis.mono (filter_subset _ _) (filter_subset _ _)),
      positive_in_layer j z rfl c hc (hd.trans_le hdc),
      positive_in_layer j b (hbi j hl.symm) d (hdc.trans hc) hd]
    unfold c d
    omega
  have pl : projectionLoss m (A ∪ B) l = n/2 := by
    have filt : (A ∪ B).filter (fun x => 0 < (x l).val) = B := by
      ext x
      rw [mem_filter,mem_union]
      constructor
      · rintro ⟨h|h,hx⟩
        · rw [ha x h] at hx; omega
        · exact h
      · intro h
        exact ⟨Or.inr h,by rw [hb' x h]; omega⟩
    rw [projectionLoss_positive_slice m _ closed,filt,card_layer j b d (hdc.trans hc)]
  unfold weightedLoss
  rw [←sum_erase_add _ _ (mem_univ j),sum_eq_single l]
  · rw [pj,pl,add_comm]
  · intro i hi hil
    have hij := ne_of_mem_erase hi
    have h0 : ∀ x ∈ A ∪ B, x i = 0 := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact (mem_layer.mp h).2 i hij
      · exact ((mem_layer.mp h).2 i hij).trans (hbi i hil)
    rw [loss_away closed i h0]
    simp
  · exact fun h => False.elim (h (mem_erase.mpr ⟨hl,mem_univ _⟩))


theorem chain_optimal_iff (m n : ℕ) (hn : 2 ≤ n) (hs : n ≤ m+1)
    (j l : I) (hl : l ≠ j) (w : I → ℝ) (hw : 0 ≤ w l)
    (hmax : ∀ i, i ≠ j → w i ≤ w l) :
    (∀ T : Finset (I → Fin (m+1)), ProductDownset m T → T.card = n →
      weightedLoss T w ≤ weightedLoss (layer j (fun _ => (0 : Fin (m+1))) n) w)
    ↔ w l * ((n/2:ℕ):ℝ) ≤ w j := by
  simp only [chain_loss m n hs (by omega) j w]
  constructor
  · intro h
    obtain ⟨T,hT,ht,he⟩ := two_layers m n hn hs j l hl w
    have bound := h T hT ht
    rw [he,show n-1 = n-2+1 by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one] at bound
    exact le_of_add_le_add_left bound
  · intro h T hT ht
    have hne := card_pos.mp (show 0 < T.card by omega)
    subst n
    exact dominant_chain_upper m T hT hne j w (w l) hw hmax h

theorem first_loss_size (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    a < b * ((n/2:ℕ):ℝ) ↔ 2*(⌊a/b⌋₊+1) ≤ n := by
  rw [←div_lt_iff₀' hb,←Nat.floor_lt (div_nonneg ha hb.le)]
  omega

#print axioms positive_in_layer
#print axioms loss_away
#print axioms chain_loss
#print axioms two_layers
#print axioms chain_optimal_iff
#print axioms first_loss_size
end
end PrimeCubeGrid
