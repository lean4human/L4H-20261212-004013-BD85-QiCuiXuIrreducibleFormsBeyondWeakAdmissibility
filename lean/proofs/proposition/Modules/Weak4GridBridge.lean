import Weak4Truncate

namespace XuYan

abbrev Grid4 := Finset Cell4 × Finset Edge4

def gridHalves (e : Edge4) : Finset Cell4 := {e.1,e.2}

def gridOpposite (e : Edge4) : Finset Cell4 := {(e.1.1,e.2.2),(e.2.1,e.1.2)}

def gridNondegenerate (e : Edge4) : Prop := e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2

def gridOccupied (G : Grid4) (c : Cell4) : Prop :=
  c ∈ G.1 ∨ ∃ e ∈ G.2, c ∈ gridHalves e

def gridSimple (G : Grid4) : Prop :=
  (∀ e ∈ G.2, e.1 ≠ e.2 ∧ Disjoint (gridHalves e) G.1) ∧
  ∀ e ∈ G.2, ∀ f ∈ G.2, e ≠ f → Disjoint (gridHalves e) (gridHalves f)

def gridNoFour (G : Grid4) : Prop :=
  ∀ i k j l : Fin 4, i ≠ k → j ≠ l →
    ¬ ((i,j) ∈ G.1 ∧ (i,l) ∈ G.1 ∧ (k,j) ∈ G.1 ∧ (k,l) ∈ G.1)

def gridLocalBad (G : Grid4) : Prop :=
  ∃ e ∈ G.2, gridNondegenerate e ∧ ∀ c ∈ gridOpposite e, c ∈ G.1

def gridVertexDisjoint (A B : Finset Cell4) : Prop :=
  Disjoint (A.image Prod.fst) (B.image Prod.fst) ∧
  Disjoint (A.image Prod.snd) (B.image Prod.snd)

def gridCrossCells (A B : Finset Cell4) : Finset Cell4 :=
  (A.image Prod.fst).product (B.image Prod.snd) ∪
  (B.image Prod.fst).product (A.image Prod.snd)

def gridCrossOneBad (G : Grid4) : Prop :=
  ∃ c ∈ G.1, ∃ e ∈ G.2, gridVertexDisjoint {c} (gridHalves e) ∧
    ∀ q ∈ gridCrossCells {c} (gridHalves e), gridOccupied G q

def gridCrossTwoBad (G : Grid4) : Prop :=
  ∃ e ∈ G.2, ∃ f ∈ G.2, gridVertexDisjoint (gridHalves e) (gridHalves f) ∧
    ∀ q ∈ gridCrossCells (gridHalves e) (gridHalves f), gridOccupied G q

def gridDependency (G : Grid4) (e f : Edge4) : Prop :=
  e ∈ G.2 ∧ f ∈ G.2 ∧ gridNondegenerate e ∧ gridNondegenerate f ∧ e ≠ f ∧
    gridHalves f ≠ gridOpposite e ∧ (∀ c ∈ gridOpposite e, gridOccupied G c) ∧
    ∃ c ∈ gridHalves f, c ∈ gridOpposite e

def gridNoCycle (G : Grid4) : Prop :=
  ¬ ∃ (k : ℕ) (cycle : Fin k → Edge4), 2 ≤ k ∧ Function.Injective cycle ∧
    ∀ i : Fin k, gridDependency G (cycle i) (cycle (finRotate k i))

def codeCell : Cell4 ≃ SquareCell where
  toFun c := cell c.1 c.2
  invFun p := (row p,col p)
  left_inv c := Prod.ext (row_cell c.1 c.2) (col_cell c.1 c.2)
  right_inv p := squareCellEquivExists p

def codeEdge : Edge4 ≃ SquareEdge :=
  Equiv.prodCongr codeCell codeCell

def encodeOne (G : Grid4) : Finset SquareCell := G.1.map codeCell.toEmbedding

def encodeTwo (G : Grid4) : Finset SquareEdge := G.2.map codeEdge.toEmbedding

@[simp] theorem codeCell_mem (G : Grid4) (c : Cell4) : codeCell c ∈ encodeOne G ↔ c ∈ G.1 := by
  simp [encodeOne]

@[simp] theorem codeEdge_mem (G : Grid4) (e : Edge4) : codeEdge e ∈ encodeTwo G ↔ e ∈ G.2 := by
  simp [encodeTwo]

@[simp] theorem codeCell_row (c : Cell4) : row (codeCell c) = c.1 := row_cell _ _

@[simp] theorem codeCell_col (c : Cell4) : col (codeCell c) = c.2 := col_cell _ _

private theorem codeCell_mem_halves (p : Cell4) (e : Edge4) :
    codeCell p ∈ endpoint (codeEdge e) ↔ p ∈ gridHalves e := by
  simp [endpoint, gridHalves, codeEdge]

theorem code_occupied (G : Grid4) (p : Cell4) :
    codeCell p ∈ occupied (encodeOne G) (encodeTwo G) ↔ gridOccupied G p := by
  simp only [occupied, Finset.mem_union, codeCell_mem, gridOccupied]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨e, he, ht⟩ := Finset.mem_biUnion.mp h
    obtain ⟨f, rfl⟩ := codeEdge.surjective e
    exact ⟨f, (codeEdge_mem ..).mp he, (codeCell_mem_halves ..).mp ht⟩
  · rintro ⟨e, he, ht⟩
    exact Finset.mem_biUnion.mpr ⟨codeEdge e, (codeEdge_mem ..).mpr he,
      (codeCell_mem_halves ..).mpr ht⟩

theorem code_hole (G : Grid4) (p : Cell4) :
    (cellList (holeSet (encodeOne G) (encodeTwo G))).contains (codeCell p) = true ↔
      ¬ gridOccupied G p := by
  rw [List.contains_iff_mem, mem_cellList, holeSet, Finset.mem_sdiff, code_occupied]
  simp

theorem code_simple (G : Grid4) (hs : gridSimple G) : SimpleConfig (encodeOne G) (encodeTwo G) := by
  constructor
  · intro e he
    obtain ⟨f, rfl⟩ := codeEdge.surjective e
    exact fun hn => (hs.1 f ((codeEdge_mem ..).mp he)).1 (codeCell.injective hn)
  · intro e he
    obtain ⟨f,rfl⟩ := codeEdge.surjective e
    rw [Finset.disjoint_left]
    intro p hp hn
    obtain ⟨q,rfl⟩ := codeCell.surjective p
    exact Finset.disjoint_left.mp (hs.1 f ((codeEdge_mem ..).mp he)).2
      ((codeCell_mem_halves ..).mp hp) ((codeCell_mem ..).mp hn)
  · intro e he f hf hne
    obtain ⟨g,rfl⟩ := codeEdge.surjective e
    obtain ⟨h,rfl⟩ := codeEdge.surjective f
    rw [Finset.disjoint_left]
    intro p hp hn
    obtain ⟨q,rfl⟩ := codeCell.surjective p
    exact Finset.disjoint_left.mp (hs.2 g ((codeEdge_mem ..).mp he) h ((codeEdge_mem ..).mp hf)
      (fun heq => hne (congrArg codeEdge heq))) ((codeCell_mem_halves ..).mp hp)
      ((codeCell_mem_halves ..).mp hn)

theorem code_noFour (G : Grid4) (h : gridNoFour G) : NoFour (encodeOne G) := by
  intro i k j l hik hjl
  change ¬ (codeCell (i,j) ∈ encodeOne G ∧ codeCell (i,l) ∈ encodeOne G ∧
    codeCell (k,j) ∈ encodeOne G ∧ codeCell (k,l) ∈ encodeOne G)
  simpa only [codeCell_mem] using h i k j l hik hjl

end XuYan
