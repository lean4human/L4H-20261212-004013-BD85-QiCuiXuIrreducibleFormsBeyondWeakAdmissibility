import Weak4Pairing
import Weak4Lists

namespace XuYan

def holeSet (one : Finset SquareCell) (two : Finset SquareEdge) : Finset SquareCell :=
  Finset.univ \ occupied one two

theorem disjoint_one_twoCells {one : Finset SquareCell} {two : Finset SquareEdge}
    (hs : SimpleConfig one two) : Disjoint one (twoCells two) := by
  rw [Finset.disjoint_left]
  intro p hp hpt
  obtain ⟨e,he,hp2⟩ := Finset.mem_biUnion.mp hpt
  exact Finset.disjoint_left.mp (hs.one_disjoint e he) hp2 hp

theorem holeSet_card {one : Finset SquareCell} {two : Finset SquareEdge}
    (hs : SimpleConfig one two) (h11 : one.card + two.card = 11) :
    6 ≤ one.card ∧ (holeSet one two).card = one.card - 6 := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (occupied one two))
  rw [occupied_card hs] at h
  simp only [Finset.card_univ,Fintype.card_fin] at h
  change (holeSet one two).card + (one.card + 2 * two.card) = 16 at h
  omega

theorem holes_sublist (one : Finset SquareCell) (two : Finset SquareEdge) :
    List.Sublist (cellList (holeSet one two))
      (squareCells.filter fun p => !(cellList one).contains p) := by
  let rest := squareCells.filter fun p => !(cellList one).contains p
  have eq : cellList (holeSet one two) =
      rest.filter (fun p => decide (p ∈ holeSet one two)) := by
    unfold rest cellList
    rw [List.filter_filter]
    apply List.filter_congr
    intro p hp
    by_cases hh : p ∈ holeSet one two
    · have hn : p ∉ one := by
        intro ho
        exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_union_left _ ho)
      simp [hh, mem_squareCells, hn]
    · simp [hh]
  rw [eq]
  exact List.filter_sublist

theorem matching_cells {one : Finset SquareCell} {two : Finset SquareEdge} (hs : SimpleConfig one two) :
    ((squareCells.filter fun p => !(cellList one).contains p).filter
      (fun p => !(cellList (holeSet one two)).contains p)) = cellList (twoCells two) := by
  unfold cellList at *
  rw [List.filter_filter]
  apply List.filter_congr
  intro p hp
  have hd := Finset.disjoint_left.mp (disjoint_one_twoCells hs)
  simp [hp, holeSet, Finset.mem_sdiff, occupied]
  by_cases hm : p ∈ one
  · simp [hm, fun hn => hd hm hn]
  · simp [hm]

private theorem nondegenerate_flip (e : SquareEdge) :
    nondegenerate e.swap = nondegenerate e := by
  rcases e with ⟨p,q⟩
  simp only [nondegenerate, Prod.swap, bne_comm]

private theorem opposite_flip (e : SquareEdge) :
    opposite e.swap = (opposite e).swap := by
  cases e
  rfl

private theorem pairMem_flip (p : SquareCell) (e : SquareEdge) :
    pairMem p e.swap = pairMem p e := by
  cases e
  exact Bool.or_comm _ _

private theorem pairMatches_flip_left (e f : SquareEdge) :
    pairMatches e.swap f = pairMatches e f := by
  cases e
  cases f
  simp only [pairMatches, Prod.swap]
  ac_rfl

private theorem pairMatches_flip_right (e f : SquareEdge) :
    pairMatches e f.swap = pairMatches e f := by
  cases e
  cases f
  exact Bool.or_comm _ _

private theorem disjointAt_flip (p : SquareCell) (e : SquareEdge) :
    disjointAt p e.swap = disjointAt p e := by
  cases e
  simp only [disjointAt, Prod.swap]
  ac_rfl

private theorem crossHasHole_flip (holes : List SquareCell) (p : SquareCell) (e : SquareEdge) :
    crossHasHole holes p e.swap = crossHasHole holes p e := by
  cases e
  simp only [crossHasHole, Prod.swap]
  ac_rfl

theorem allowed_flip (ones holes : List SquareCell) (e : SquareEdge) :
    allowedEdge ones holes e.swap = allowedEdge ones holes e := by
  simp only [allowedEdge, opposite_flip, nondegenerate_flip, disjointAt_flip, crossHasHole_flip,
    Prod.fst_swap, Prod.snd_swap]
  rw [Bool.and_comm (ones.contains (opposite e).2)]

theorem dependency_flip_left (holes : List SquareCell) (e f : SquareEdge) :
    dependency holes e.swap f = dependency holes e f := by
  simp only [dependency, opposite_flip, nondegenerate_flip, pairMatches_flip_left,
    Prod.fst_swap, Prod.snd_swap]
  rw [Bool.or_comm (pairMem (opposite e).2 f)]
  ac_rfl

theorem dependency_flip_right (holes : List SquareCell) (e f : SquareEdge) :
    dependency holes e f.swap = dependency holes e f := by
  simp only [dependency, nondegenerate_flip, pairMatches_flip_right, pairMem_flip]

theorem compatible_flip_left (holes : List SquareCell) (e f : SquareEdge) :
    compatible holes e.swap f = compatible holes e f := by
  simp only [compatible, dependency_flip_left, dependency_flip_right]

theorem compatible_flip_right (holes : List SquareCell) (e f : SquareEdge) :
    compatible holes e f.swap = compatible holes e f := by
  simp only [compatible, dependency_flip_left, dependency_flip_right]

end XuYan
