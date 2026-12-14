import Target
import Weak4GridUpper

open XuYan

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨4,4,by decide,le_rfl,(witnessOne,witnessTwo), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact witness_simple
  · exact witness_noFour
  · exact Or.inr (Or.inl witness_cross_bad)
  · change ∃ f : Fin (witnessOne.card + witnessTwo.card) → Bilinear 4 4, _
    simp only [witness_form]
    exact elevenSquareForm_rank_upper
  · intro r h
    obtain ⟨f,hf⟩ := h
    have hlb : 11 ≤ r := elevenSquareForm_rank_lower (by
      intro x y
      rw [← witness_form]
      exact hf x y)
    exact hlb
  · intro G hs hc hd hl hw
    exact gridUpper G hs hc hd hl (fun h => hw (Or.inl h))
