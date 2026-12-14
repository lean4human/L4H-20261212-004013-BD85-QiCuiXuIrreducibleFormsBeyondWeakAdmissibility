import Weak4Upper
import Weak4OneBound

namespace XuYan

theorem occupied_mono {one : Finset SquareCell} {small big : Finset SquareEdge} (h : small ⊆ big) :
    occupied one small ⊆ occupied one big := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact Finset.mem_union_left _ hp
  · obtain ⟨e,he,hp⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,h he,hp⟩)

theorem holeSet_anti {one : Finset SquareCell} {small big : Finset SquareEdge} (h : small ⊆ big) :
    holeSet one big ⊆ holeSet one small := by
  intro p hp
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  exact fun hb => (Finset.mem_sdiff.mp hp).2 (occupied_mono h hb)

private theorem cross_mono {small big : List SquareCell} (h : ∀ p ∈ small, p ∈ big)
    (p : SquareCell) (e : SquareEdge) (hc : crossHasHole small p e = true) :
    crossHasHole big p e = true := by
  simp only [crossHasHole, Bool.or_eq_true_iff, List.contains_iff_mem] at hc ⊢
  rcases hc with ((a|b)|c)|d
  · exact Or.inl (Or.inl (Or.inl (h _ a)))
  · exact Or.inl (Or.inl (Or.inr (h _ b)))
  · exact Or.inl (Or.inr (h _ c))
  · exact Or.inr (h _ d)

theorem allowed_mono {ones small big : List SquareCell} (h : ∀ p ∈ small, p ∈ big)
    {e : SquareEdge} (he : allowedEdge ones small e = true) :
    allowedEdge ones big e = true := by
  simp only [allowedEdge, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true_iff] at he ⊢
  refine ⟨he.1,?_⟩
  intro p hp
  rcases he.2 p hp with hd | hh
  · exact Or.inl hd
  · exact Or.inr (cross_mono h p e hh)

private theorem dependency_anti {small big : List SquareCell} (h : ∀ p ∈ small, p ∈ big)
    {e f : SquareEdge} (he : dependency big e f = true) :
    dependency small e f = true := by
  have absent (p : SquareCell) (hb : big.contains p = false) : small.contains p = false := by
    by_cases hp : p ∈ small
    · have ht : big.contains p = true := List.contains_iff_mem.mpr (h p hp)
      rw [ht] at hb
      contradiction
    · simp [hp]
  simp only [dependency, Bool.and_eq_true, Bool.not_eq_true'] at he ⊢
  exact ⟨⟨⟨he.1.1.1, absent _ he.1.1.2⟩, absent _ he.1.2⟩,he.2⟩

theorem compatible_mono {small big : List SquareCell} (h : ∀ p ∈ small, p ∈ big)
    {e f : SquareEdge} (he : compatible small e f = true) : compatible big e f = true := by
  simp only [compatible, Bool.not_eq_true'] at he ⊢
  cases hb : dependency big e f && dependency big f e
  · rfl
  · simp only [Bool.and_eq_true] at hb
    obtain ⟨h1,h2⟩ := hb
    rw [dependency_anti h h1, dependency_anti h h2] at he
    contradiction

theorem weak_four_upper
    (one : Finset SquareCell) (two : Finset SquareEdge)
    (hs : SimpleConfig one two) (hc4 : NoFour one)
    (b : Fin 16) (hb : canonicalMask b)
    (hfirst : firstRow b = ((List.finRange 4).filter (fun j => decide (cell 0 j ∈ one))).map (cell 0))
    (h12 : rowMask one 1 ≤ rowMask one 2) (h23 : rowMask one 2 ≤ rowMask one 3)
    (hallow : ∀ e ∈ two, allowedEdge (cellList one) (cellList (holeSet one two)) e = true)
    (hcompat : ∀ e ∈ two, ∀ f ∈ two, e ≠ f →
      compatible (cellList (holeSet one two)) e f = true) :
    one.card + two.card < 11 := by
  by_contra hcontra
  have h9 := four_by_four_one_bound one hc4
  obtain ⟨t,hsub,hcard⟩ := Finset.exists_subset_card_eq (by omega : 11-one.card ≤ two.card)
  have hsimple : SimpleConfig one t := ⟨fun e he => hs.distinct e (hsub he),
    fun e he => hs.one_disjoint e (hsub he),
    fun e he f hf hn => hs.two_disjoint e (hsub he) f (hsub hf) hn⟩
  have hholes (p : SquareCell) (hp : p ∈ cellList (holeSet one two)) :
      p ∈ cellList (holeSet one t) :=
    (mem_cellList ..).mpr (holeSet_anti hsub ((mem_cellList ..).mp hp))
  exact no_config_eleven one t hsimple (by omega) h9 b hb hfirst h12 h23 (c4Free_of_noFour hc4)
    (fun e he => allowed_mono hholes (hallow e (hsub he)))
    (fun e he f hf hn => compatible_mono hholes (hcompat e (hsub he) f (hsub hf) hn))

end XuYan
