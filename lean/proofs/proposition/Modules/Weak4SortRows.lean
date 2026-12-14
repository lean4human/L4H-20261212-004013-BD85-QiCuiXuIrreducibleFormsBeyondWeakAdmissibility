import Weak4Normalize
import Weak4GridAllowed

namespace XuYan

def unusedRowPermutation (p : Equiv.Perm (Fin 3)) : ColumnPerm :=
  (finSumFinEquiv (m := 1) (n := 3)).symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin 1)) p).trans finSumFinEquiv)

theorem unusedRowPermutation_zero (p : Equiv.Perm (Fin 3)) :
    unusedRowPermutation p 0 = 0 := by
  change unusedRowPermutation p (Fin.castAdd 3 (0 : Fin 1)) = 0
  unfold unusedRowPermutation
  rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem unusedRowPermutation_other (p : Equiv.Perm (Fin 3)) (i : Fin 3) :
    unusedRowPermutation p (Fin.natAdd 1 i) = Fin.natAdd 1 (p i) := by
  unfold unusedRowPermutation
  rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

private theorem row_set_after_relabel (G : Grid4) (r : ColumnPerm) (i : Fin 4) :
    rowSet (encodeOne (relabel r (Equiv.refl _) G)) (r i) = rowSet (encodeOne G) i := by
  ext j
  unfold rowSet
  have hp : cellPerm r (Equiv.refl _) (i,j) = (r i,j) := rfl
  have hm : codeCell (r i,j) ∈ encodeOne (relabel r (Equiv.refl _) G) ↔
      codeCell (i,j) ∈ encodeOne G := by
    rw [codeCell_mem,codeCell_mem,← hp,relabel_one]
  constructor
  · intro hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm.mp (Finset.mem_filter.mp hz).2⟩
  · intro hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm.mpr (Finset.mem_filter.mp hz).2⟩

private theorem row_mask_after_relabel (G : Grid4) (r : ColumnPerm) (i : Fin 4) :
    rowMask (encodeOne (relabel r (Equiv.refl _) G)) (r i) = rowMask (encodeOne G) i := by
  apply maskSet_injective
  rw [rowMask_spec,rowMask_spec,row_set_after_relabel]

private theorem first_row_preserved (G : Grid4) (r : ColumnPerm) (hr : r 0 = 0)
    (hn : normalizedFirstRow G) : normalizedFirstRow (relabel r (Equiv.refl _) G) := by
  obtain ⟨b,hb,he⟩ := hn
  refine ⟨b,hb,?_⟩
  rw [← he]
  ext j
  simp only [gridNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]
  have hp : cellPerm r (Equiv.refl _) (0,j) = (0,j) := Prod.ext hr rfl
  nth_rw 1 [← hp]
  exact relabel_one r (Equiv.refl _) G (0,j)

theorem sort_other_rows (G : Grid4) (hn : normalizedFirstRow G) :
    ∃ r : ColumnPerm,
      let H := relabel r (Equiv.refl _) G
      normalizedFirstRow H ∧
      rowMask (encodeOne H) 1 ≤ rowMask (encodeOne H) 2 ∧
      rowMask (encodeOne H) 2 ≤ rowMask (encodeOne H) 3 := by
  let f (i : Fin 3) := rowMask (encodeOne G) (Fin.natAdd 1 i)
  let p := Tuple.sort f
  let r := unusedRowPermutation p.symm
  let H := relabel r (Equiv.refl _) G
  have hh (i : Fin 3) : rowMask (encodeOne H) (Fin.natAdd 1 i) = f (p i) := by
    have hr : r (Fin.natAdd 1 (p i)) = Fin.natAdd 1 i := by
      simp [r,unusedRowPermutation_other]
    have he := row_mask_after_relabel G r (Fin.natAdd 1 (p i))
    rw [hr] at he
    exact he
  refine ⟨r,first_row_preserved G r (unusedRowPermutation_zero _) hn,?_,?_⟩
  · change rowMask (encodeOne H) (Fin.natAdd 1 (0 : Fin 3)) ≤
      rowMask (encodeOne H) (Fin.natAdd 1 (1 : Fin 3))
    rw [hh,hh]
    exact Tuple.monotone_sort f (by decide : (0 : Fin 3) ≤ 1)
  · change rowMask (encodeOne H) (Fin.natAdd 1 (1 : Fin 3)) ≤
      rowMask (encodeOne H) (Fin.natAdd 1 (2 : Fin 3))
    rw [hh,hh]
    exact Tuple.monotone_sort f (by decide : (1 : Fin 3) ≤ 2)

end XuYan
