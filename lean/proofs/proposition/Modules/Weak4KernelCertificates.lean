import Weak4Search

namespace XuYan

abbrev canonicalMask (b : Fin 16) : Prop := b = 3 ∨ b = 7 ∨ b = 15

private theorem noMatch_3_0 : length11FromRowPair 3 0 = false := by decide +kernel
private theorem noMatch_3_1 : length11FromRowPair 3 1 = false := by decide +kernel
private theorem noMatch_3_2 : length11FromRowPair 3 2 = false := by decide +kernel
private theorem noMatch_3_3 : length11FromRowPair 3 3 = false := by decide +kernel
private theorem noMatch_3_4 : length11FromRowPair 3 4 = false := by decide +kernel
private theorem noMatch_3_5 : length11FromRowPair 3 5 = false := by decide +kernel
private theorem noMatch_3_6 : length11FromRowPair 3 6 = false := by decide +kernel
private theorem noMatch_3_7 : length11FromRowPair 3 7 = false := by decide +kernel
private theorem noMatch_3_8 : length11FromRowPair 3 8 = false := by decide +kernel
private theorem noMatch_3_9 : length11FromRowPair 3 9 = false := by decide +kernel
private theorem noMatch_3_10 : length11FromRowPair 3 10 = false := by decide +kernel
private theorem noMatch_3_11 : length11FromRowPair 3 11 = false := by decide +kernel
private theorem noMatch_3_12 : length11FromRowPair 3 12 = false := by decide +kernel
private theorem noMatch_3_13 : length11FromRowPair 3 13 = false := by decide +kernel
private theorem noMatch_3_14 : length11FromRowPair 3 14 = false := by decide +kernel
private theorem noMatch_3_15 : length11FromRowPair 3 15 = false := by decide +kernel

private theorem noMatch_3 (row : Fin 16) : length11FromRowPair 3 row = false := by
  fin_cases row
  · exact noMatch_3_0
  · exact noMatch_3_1
  · exact noMatch_3_2
  · exact noMatch_3_3
  · exact noMatch_3_4
  · exact noMatch_3_5
  · exact noMatch_3_6
  · exact noMatch_3_7
  · exact noMatch_3_8
  · exact noMatch_3_9
  · exact noMatch_3_10
  · exact noMatch_3_11
  · exact noMatch_3_12
  · exact noMatch_3_13
  · exact noMatch_3_14
  · exact noMatch_3_15

private theorem noMatch_7_0 : length11FromRowPair 7 0 = false := by decide +kernel
private theorem noMatch_7_1 : length11FromRowPair 7 1 = false := by decide +kernel
private theorem noMatch_7_2 : length11FromRowPair 7 2 = false := by decide +kernel
private theorem noMatch_7_3 : length11FromRowPair 7 3 = false := by decide +kernel
private theorem noMatch_7_4 : length11FromRowPair 7 4 = false := by decide +kernel
private theorem noMatch_7_5 : length11FromRowPair 7 5 = false := by decide +kernel
private theorem noMatch_7_6 : length11FromRowPair 7 6 = false := by decide +kernel
private theorem noMatch_7_7 : length11FromRowPair 7 7 = false := by decide +kernel
private theorem noMatch_7_8 : length11FromRowPair 7 8 = false := by decide +kernel
private theorem noMatch_7_9 : length11FromRowPair 7 9 = false := by decide +kernel
private theorem noMatch_7_10 : length11FromRowPair 7 10 = false := by decide +kernel
private theorem noMatch_7_11 : length11FromRowPair 7 11 = false := by decide +kernel
private theorem noMatch_7_12 : length11FromRowPair 7 12 = false := by decide +kernel
private theorem noMatch_7_13 : length11FromRowPair 7 13 = false := by decide +kernel
private theorem noMatch_7_14 : length11FromRowPair 7 14 = false := by decide +kernel
private theorem noMatch_7_15 : length11FromRowPair 7 15 = false := by decide +kernel

private theorem noMatch_7 (row : Fin 16) : length11FromRowPair 7 row = false := by
  fin_cases row
  · exact noMatch_7_0
  · exact noMatch_7_1
  · exact noMatch_7_2
  · exact noMatch_7_3
  · exact noMatch_7_4
  · exact noMatch_7_5
  · exact noMatch_7_6
  · exact noMatch_7_7
  · exact noMatch_7_8
  · exact noMatch_7_9
  · exact noMatch_7_10
  · exact noMatch_7_11
  · exact noMatch_7_12
  · exact noMatch_7_13
  · exact noMatch_7_14
  · exact noMatch_7_15

private theorem noMatch_15_0 : length11FromRowPair 15 0 = false := by decide +kernel
private theorem noMatch_15_1 : length11FromRowPair 15 1 = false := by decide +kernel
private theorem noMatch_15_2 : length11FromRowPair 15 2 = false := by decide +kernel
private theorem noMatch_15_3 : length11FromRowPair 15 3 = false := by decide +kernel
private theorem noMatch_15_4 : length11FromRowPair 15 4 = false := by decide +kernel
private theorem noMatch_15_5 : length11FromRowPair 15 5 = false := by decide +kernel
private theorem noMatch_15_6 : length11FromRowPair 15 6 = false := by decide +kernel
private theorem noMatch_15_7 : length11FromRowPair 15 7 = false := by decide +kernel
private theorem noMatch_15_8 : length11FromRowPair 15 8 = false := by decide +kernel
private theorem noMatch_15_9 : length11FromRowPair 15 9 = false := by decide +kernel
private theorem noMatch_15_10 : length11FromRowPair 15 10 = false := by decide +kernel
private theorem noMatch_15_11 : length11FromRowPair 15 11 = false := by decide +kernel
private theorem noMatch_15_12 : length11FromRowPair 15 12 = false := by decide +kernel
private theorem noMatch_15_13 : length11FromRowPair 15 13 = false := by decide +kernel
private theorem noMatch_15_14 : length11FromRowPair 15 14 = false := by decide +kernel
private theorem noMatch_15_15 : length11FromRowPair 15 15 = false := by decide +kernel

private theorem noMatch_15 (row : Fin 16) : length11FromRowPair 15 row = false := by
  fin_cases row
  · exact noMatch_15_0
  · exact noMatch_15_1
  · exact noMatch_15_2
  · exact noMatch_15_3
  · exact noMatch_15_4
  · exact noMatch_15_5
  · exact noMatch_15_6
  · exact noMatch_15_7
  · exact noMatch_15_8
  · exact noMatch_15_9
  · exact noMatch_15_10
  · exact noMatch_15_11
  · exact noMatch_15_12
  · exact noMatch_15_13
  · exact noMatch_15_14
  · exact noMatch_15_15

theorem no_length_eleven (b : Fin 16) (h : canonicalMask b) : length11From b = false := by
  unfold length11From
  apply List.any_eq_false.mpr
  intro row _
  rcases h with rfl | rfl | rfl
  · rw [noMatch_3 row]
    decide
  · rw [noMatch_7 row]
    decide
  · rw [noMatch_15 row]
    decide

end XuYan
