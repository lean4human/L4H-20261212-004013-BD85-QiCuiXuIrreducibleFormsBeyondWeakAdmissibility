import Weak4Completeness
import ElevenSquareGraph

namespace XuYan

def endpoint (e : SquareEdge) : Finset SquareCell := {e.1,e.2}

structure SimpleConfig (one : Finset SquareCell) (two : Finset SquareEdge) : Prop where
  distinct : ∀ e ∈ two, e.1 ≠ e.2
  one_disjoint : ∀ e ∈ two, Disjoint (endpoint e) one
  two_disjoint : ∀ e ∈ two, ∀ f ∈ two, e ≠ f → Disjoint (endpoint e) (endpoint f)

def twoCells (two : Finset SquareEdge) : Finset SquareCell := two.biUnion endpoint

def occupied (one : Finset SquareCell) (two : Finset SquareEdge) : Finset SquareCell :=
  one ∪ twoCells two

theorem twoCells_card {one : Finset SquareCell} {two : Finset SquareEdge}
    (h : SimpleConfig one two) : (twoCells two).card = 2 * two.card := by
  unfold twoCells
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => 2)]
    · simp [Nat.mul_comm]
    · intro e he
      simp [endpoint, h.distinct e he]
  · intro e he f hf hne
    exact h.two_disjoint e he f hf hne

theorem occupied_card {one : Finset SquareCell} {two : Finset SquareEdge}
    (h : SimpleConfig one two) : (occupied one two).card = one.card + 2 * two.card := by
  have hd : Disjoint one (twoCells two) := by
    rw [Finset.disjoint_left]
    intro c hc ht
    obtain ⟨e,he,ht⟩ := Finset.mem_biUnion.mp ht
    exact Finset.disjoint_left.mp (h.one_disjoint e he) ht hc
  rw [occupied, Finset.card_union_of_disjoint hd, twoCells_card h]

theorem pairCellCoverage {one : Finset SquareCell} {two : Finset SquareEdge}
    (h : SimpleConfig one two) (p : SquareCell) (hp : p ∈ twoCells two) :
    ∃! e : SquareEdge, e ∈ two ∧ p ∈ endpoint e := by
  obtain ⟨e,he,hp⟩ := Finset.mem_biUnion.mp hp
  refine ⟨e,⟨he,hp⟩,?_⟩
  intro f hf
  by_contra hne
  exact Finset.disjoint_left.mp (h.two_disjoint f hf.1 e he hne) hf.2 hp

theorem squareCellEquivExists (p : SquareCell) : cell (row p) (col p) = p := by
  apply Fin.ext
  change 4 * (p.val / 4) + p.val % 4 = p.val
  omega

theorem row_cell (i j : Fin 4) : row (cell i j) = i := by
  apply Fin.ext
  change (4 * i.val + j.val) / 4 = i.val
  omega

theorem col_cell (i j : Fin 4) : col (cell i j) = j := by
  apply Fin.ext
  change (4 * i.val + j.val) % 4 = j.val
  omega

theorem firstRowAndRest : squareCells = (List.finRange 4).map (cell 0) ++ remainingRows := by
  decide

theorem firstRow_select (one : Finset (Fin 4)) :
    ∃ b : Fin 16,
      firstRow b = ((List.finRange 4).filter (fun j => decide (j ∈ one))).map (cell 0) := by
  have h : ∀ one : Finset (Fin 4),
      ∃ b : Fin 16,
        firstRow b = ((List.finRange 4).filter (fun j => decide (j ∈ one))).map (cell 0) := by decide
  exact h one

end XuYan
