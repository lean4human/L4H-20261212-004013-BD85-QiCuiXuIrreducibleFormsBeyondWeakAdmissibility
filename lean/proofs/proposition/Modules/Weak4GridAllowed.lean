import Weak4GridBridge

namespace XuYan

@[simp] theorem codeEdge_first (e : Edge4) : (codeEdge e).1 = codeCell e.1 := rfl
@[simp] theorem codeEdge_second (e : Edge4) : (codeEdge e).2 = codeCell e.2 := rfl

@[simp] theorem codeCell_pair (i j : Fin 4) : codeCell (i,j) = cell i j := rfl

theorem code_opposite_first (e : Edge4) :
    (opposite (codeEdge e)).1 = codeCell (e.1.1,e.2.2) := by simp [opposite]

theorem code_opposite_second (e : Edge4) :
    (opposite (codeEdge e)).2 = codeCell (e.2.1,e.1.2) := by simp [opposite]

theorem code_nondegenerate (e : Edge4) :
    nondegenerate (codeEdge e) = true ↔ gridNondegenerate e := by
  simp [nondegenerate, gridNondegenerate]

theorem code_in_one (G : Grid4) (p : Cell4) :
    (cellList (encodeOne G)).contains (codeCell p) = true ↔ p ∈ G.1 := by
  rw [List.contains_iff_mem,mem_cellList,codeCell_mem]

theorem code_disjoint_single (p : Cell4) (e : Edge4) :
    disjointAt (codeCell p) (codeEdge e) = true ↔ gridVertexDisjoint {p} (gridHalves e) := by
  simp [disjointAt,gridVertexDisjoint,gridHalves]
  tauto

theorem mem_cross_cells (p q : Cell4) (e : Edge4) :
    q ∈ gridCrossCells {p} (gridHalves e) ↔
      q = (p.1,e.1.2) ∨ q = (p.1,e.2.2) ∨ q = (e.1.1,p.2) ∨ q = (e.2.1,p.2) := by
  rcases q with ⟨qi,qj⟩
  simp [gridCrossCells,gridHalves]
  tauto

theorem code_no_cross_bad (G : Grid4) (hw : ¬ gridCrossOneBad G)
    (p : Cell4) (hp : p ∈ G.1) (e : Edge4) (he : e ∈ G.2)
    (hd : disjointAt (codeCell p) (codeEdge e) = true) :
    crossHasHole (cellList (holeSet (encodeOne G) (encodeTwo G))) (codeCell p) (codeEdge e) = true := by
  classical
  have hx : ∃ q ∈ gridCrossCells {p} (gridHalves e), ¬ gridOccupied G q := by
    by_contra! hn
    exact hw ⟨p,hp,e,he,(code_disjoint_single ..).mp hd,hn⟩
  obtain ⟨q,hq,hole⟩ := hx
  simp only [crossHasHole,codeEdge_first,codeEdge_second,codeCell_row,codeCell_col,
    ← codeCell_pair,Bool.or_eq_true_iff,code_hole]
  rcases (mem_cross_cells ..).mp hq with rfl|rfl|rfl|rfl
  · exact Or.inl (Or.inl (Or.inl hole))
  · exact Or.inl (Or.inl (Or.inr hole))
  · exact Or.inl (Or.inr hole)
  · exact Or.inr hole

theorem code_allowed (G : Grid4) (hl : ¬ gridLocalBad G) (hw : ¬ gridCrossOneBad G) :
    ∀ e ∈ encodeTwo G, allowedEdge (cellList (encodeOne G))
      (cellList (holeSet (encodeOne G) (encodeTwo G))) e = true := by
  intro e he
  obtain ⟨d,rfl⟩ := codeEdge.surjective e
  have hd := (codeEdge_mem ..).mp he
  simp only [allowedEdge, Bool.and_eq_true, Bool.not_eq_true',List.all_eq_true,Bool.or_eq_true_iff]
  constructor
  · cases hz : nondegenerate (codeEdge d) &&
      ((cellList (encodeOne G)).contains (opposite (codeEdge d)).1 &&
        (cellList (encodeOne G)).contains (opposite (codeEdge d)).2)
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, code_nondegenerate, code_opposite_first,code_opposite_second,
        code_in_one] at hz
      refine hl ⟨d,hd,hz.1,?_⟩
      intro c hc
      simp only [gridOpposite, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl|rfl
      · exact hz.2.1
      · exact hz.2.2
  · intro p hp
    obtain ⟨c,rfl⟩ := codeCell.surjective p
    rw [mem_cellList,codeCell_mem] at hp
    cases hz : disjointAt (codeCell c) (codeEdge d)
    · left
      rfl
    · exact Or.inr (code_no_cross_bad G hw c hp d hd hz)

end XuYan
