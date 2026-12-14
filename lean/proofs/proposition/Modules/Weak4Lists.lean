import Weak4Core

namespace XuYan

def cellList (s : Finset SquareCell) : List SquareCell :=
  squareCells.filter (fun p => decide (p ∈ s))

theorem mem_squareCells (p : SquareCell) : p ∈ squareCells := by simp [squareCells]

theorem mem_cellList (s : Finset SquareCell) (p : SquareCell) : p ∈ cellList s ↔ p ∈ s := by
  simp [cellList, mem_squareCells]

theorem nodup_cellList (s : Finset SquareCell) : (cellList s).Nodup := by
  refine List.Nodup.filter _ ?_
  exact List.nodup_finRange _

theorem length_cellList (s : Finset SquareCell) : (cellList s).length = s.card := by
  rw [← List.toFinset_card_of_nodup (nodup_cellList s)]
  congr
  ext p
  exact List.mem_toFinset.trans (mem_cellList s p)

theorem c4Free_of_noFour {one : Finset SquareCell}
    (h : ∀ i k j l : Fin 4, i ≠ k → j ≠ l →
      ¬ (cell i j ∈ one ∧ cell i l ∈ one ∧ cell k j ∈ one ∧ cell k l ∈ one)) :
    c4Free (cellList one) = true := by
  simp only [c4Free, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not]
  intro i k
  by_cases hik : i.val < k.val
  · right
    intro j l
    by_cases hjl : j.val < l.val
    · right
      simpa [and_assoc, mem_cellList] using h i k j l (Fin.ne_of_val_ne (ne_of_lt hik))
        (Fin.ne_of_val_ne (ne_of_lt hjl))
    · exact Or.inl hjl
  · exact Or.inl hik

def rowSet (one : Finset SquareCell) (i : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => cell i j ∈ one)

def maskSet (b : Fin 16) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => b.val.testBit j.val)

theorem maskSet_surjective : Function.Surjective maskSet := by
  decide

noncomputable def rowMask (one : Finset SquareCell) (i : Fin 4) : Fin 16 :=
  Classical.choose (maskSet_surjective (rowSet one i))

theorem rowMask_spec (one : Finset SquareCell) (i : Fin 4) :
    maskSet (rowMask one i) = rowSet one i :=
  Classical.choose_spec (maskSet_surjective (rowSet one i))

theorem maskSet_injective : Function.Injective maskSet := by
  decide

theorem maskRow_select (i : Fin 4) (b : Fin 16) :
    maskRow i b = ((List.finRange 4).filter (fun j => decide (j ∈ maskSet b))).map (cell i) := by
  have h : ∀ (i : Fin 4) (b : Fin 16),
    maskRow i b = ((List.finRange 4).filter (fun j => decide (j ∈ maskSet b))).map (cell i) := by
    decide
  exact h i b

private theorem fourRows :
    squareCells = (List.finRange 4).map (cell 0) ++ (List.finRange 4).map (cell 1) ++
      (List.finRange 4).map (cell 2) ++ (List.finRange 4).map (cell 3) := by decide

theorem length11From_of_success {one : Finset SquareCell}
    (hmatch : s11ForOnes (cellList one) = true) (b : Fin 16)
    (hb : firstRow b = ((List.finRange 4).filter (fun j => decide (cell 0 j ∈ one))).map (cell 0))
    (h12 : rowMask one 1 ≤ rowMask one 2) (h23 : rowMask one 2 ≤ rowMask one 3) :
    length11From b = true := by
  have hm (i : Fin 4) :
      maskRow i (rowMask one i) =
      ((List.finRange 4).filter (fun j => decide (cell i j ∈ one))).map (cell i) := by
    rw [maskRow_select,rowMask_spec]
    simp [rowSet]
  have hl : firstRow b ++ maskRow 1 (rowMask one 1) ++ maskRow 2 (rowMask one 2) ++
      maskRow 3 (rowMask one 3) = cellList one := by
    rw [hb, hm, hm, hm,cellList,fourRows]
    simp only [List.filter_append,List.filter_map]
    rfl
  unfold length11From length11FromRowPair
  apply List.any_eq_true.mpr
  refine ⟨rowMask one 1,by simp,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨rowMask one 2,by simp,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨h12,List.any_eq_true.mpr ⟨rowMask one 3,by simp,?_⟩⟩
  rw [Bool.and_eq_true,decide_eq_true_eq,hl]
  exact ⟨h23,hmatch⟩

end XuYan
