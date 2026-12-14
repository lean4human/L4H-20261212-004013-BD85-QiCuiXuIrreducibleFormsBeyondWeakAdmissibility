import Weak4Search

namespace XuYan

theorem chooseAny_of_sublist {α : Type} {xs ys : List α} (hs : List.Sublist ys xs)
    (test : List α → Bool) (ht : test ys = true) :
    chooseAny ys.length xs test = true := by
  induction hs generalizing test with
  | slnil => simpa [chooseAny] using ht
  | @cons ys xs x h ih =>
    cases ys with
    | nil => simpa [chooseAny] using ht
    | cons y ys =>
      have hle := h.length_le
      simp only [List.length_cons] at hle ⊢
      rw [chooseAny, ite_eq_right (by omega)]
      apply Bool.or_eq_true_iff.mpr
      right
      exact ih test ht
  | @cons_cons ys xs x h ih =>
    simp only [List.length_cons]
    rw [chooseAny, ite_eq_right (Nat.not_lt.mpr h.length_le)]
    apply Bool.or_eq_true_iff.mpr
    left
    exact ih (fun ys => test (x::ys)) ht

theorem searchMatching_of_involution
    (ones holes : List SquareCell) (mate : SquareCell → SquareCell)
    (involutive : Function.Involutive mate)
    (allowed : ∀ p, mate p ≠ p → allowedEdge ones holes (p,mate p) = true)
    (separate : ∀ p q, mate p ≠ p → mate q ≠ q →
      p ≠ q → p ≠ mate q → compatible holes (p,mate p) (q,mate q) = true)
    (k : ℕ) (free : List SquareCell) (used : List SquareEdge)
    (length_eq : free.length = 2*k) (nodup : free.Nodup)
    (closed : ∀ p ∈ free, mate p ∈ free ∧ mate p ≠ p)
    (history : ∀ e ∈ used, e.2 = mate e.1 ∧ e.2 ≠ e.1 ∧ e.1 ∉ free ∧ e.2 ∉ free) :
    searchMatching ones holes k free used = true := by
  induction k generalizing free used with
  | zero =>
    have : free = [] := List.length_eq_zero_iff.mp (by simpa using length_eq)
    simp [this, searchMatching]
  | succ k ih =>
    cases free with
    | nil => simp at length_eq
    | cons p rest =>
      have hp : p ∈ p::rest := List.mem_cons_self
      obtain ⟨hq, hne⟩ := closed p hp
      have hqrest : mate p ∈ rest := (List.mem_cons.mp hq).resolve_left hne
      have hnodup := List.nodup_cons.mp nodup
      rw [searchMatching]
      apply List.any_eq_true.mpr
      refine ⟨mate p,hqrest,?_⟩
      simp only [Bool.and_eq_true]
      refine ⟨⟨allowed p hne,?_⟩,?_⟩
      · apply List.all_eq_true.mpr
        intro e he
        obtain ⟨hq, heq, h1, h2⟩ := history e he
        have hp1 : p ≠ e.1 := fun h => h1 (h ▸ hp)
        have hp2 : p ≠ e.2 := fun h => h2 (h ▸ hp)
        cases e with
        | mk q v =>
          change v = mate q at hq
          subst v
          exact separate p q hne heq hp1 hp2
      · apply ih (rest.erase (mate p)) ((p,mate p)::used)
        · rw [List.length_erase_of_mem hqrest]
          simp only [List.length_cons] at length_eq
          omega
        · exact hnodup.2.erase _
        · intro a ha
          obtain ⟨ha1,ha2⟩ := (hnodup.2.mem_erase_iff).mp ha
          obtain ⟨ham, ha_ne⟩ := closed a (List.mem_cons_of_mem _ ha2)
          refine ⟨(hnodup.2.mem_erase_iff).mpr ⟨?_,?_⟩,ha_ne⟩
          · intro h
            exact hnodup.1 (involutive.injective h ▸ ha2)
          · refine (List.mem_cons.mp ham).resolve_left ?_
            intro h
            exact ha1 (by rw [← involutive a, h])
        · intro e he
          rcases List.mem_cons.mp he with he | he
          · subst e
            exact ⟨rfl,hne,fun h => hnodup.1 ((hnodup.2.mem_erase_iff).mp h).2,
              hnodup.2.not_mem_erase⟩
          · obtain ⟨h, hneq, h1, h2⟩ := history e he
            exact ⟨h,hneq,fun h => h1 (List.mem_cons_of_mem _ (List.mem_of_mem_erase h)),
              fun h => h2 (List.mem_cons_of_mem _ (List.mem_of_mem_erase h))⟩

end XuYan
