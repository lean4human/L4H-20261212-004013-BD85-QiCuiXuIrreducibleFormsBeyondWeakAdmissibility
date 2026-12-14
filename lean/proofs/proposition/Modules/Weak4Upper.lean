import Weak4Filters
import Weak4KernelCertificates

namespace XuYan

theorem no_config_eleven
    (one : Finset SquareCell) (two : Finset SquareEdge)
    (hs : SimpleConfig one two) (h11 : one.card + two.card = 11)
    (h9 : one.card ≤ 9)
    (b : Fin 16) (hb : canonicalMask b)
    (hfirst : firstRow b = ((List.finRange 4).filter (fun j => decide (cell 0 j ∈ one))).map (cell 0))
    (h12 : rowMask one 1 ≤ rowMask one 2) (h23 : rowMask one 2 ≤ rowMask one 3)
    (hc4 : c4Free (cellList one) = true)
    (hallow : ∀ e ∈ two, allowedEdge (cellList one) (cellList (holeSet one two)) e = true)
    (hcompatible : ∀ e ∈ two, ∀ f ∈ two, e ≠ f →
      compatible (cellList (holeSet one two)) e f = true) : False := by
  let ms := mate two
  let ones := cellList one
  let holes := cellList (holeSet one two)
  obtain ⟨h6, hholes⟩ := holeSet_card hs h11
  have hma (p : SquareCell) (hp : ms p ≠ p) : allowedEdge ones holes (p, ms p) = true := by
    obtain ⟨e, he, h | h⟩ := mate_tracks_edge hs hp
    · rw [h]
      exact hallow _ he
    · change (p, ms p) = e.swap at h
      rw [h, allowed_flip]
      exact hallow _ he
  have hmc (p q : SquareCell) (hp : ms p ≠ p) (hq : ms q ≠ q)
      (hneq : p ≠ q) (hneq' : p ≠ ms q) : compatible holes (p,ms p) (q,ms q) = true := by
    obtain ⟨e, he, ep⟩ := mate_tracks_edge hs hp
    obtain ⟨f, hf, fq⟩ := mate_tracks_edge hs hq
    change (p,ms p) = e ∨ (p,ms p) = e.swap at ep
    change (q,ms q) = f ∨ (q,ms q) = f.swap at fq
    have hef : e ≠ f := by
      intro h
      subst f
      rcases ep with a | a <;> rcases fq with b | b
      · exact hneq ((congrArg Prod.fst a).trans (congrArg Prod.fst b).symm)
      · exact hneq' ((congrArg Prod.fst a).trans (congrArg Prod.snd b).symm)
      · exact hneq' ((congrArg Prod.fst a).trans (congrArg Prod.snd b).symm)
      · exact hneq ((congrArg Prod.fst a).trans (congrArg Prod.fst b).symm)
    rcases ep with ep | ep <;> rcases fq with fq | fq <;>
      simpa only [ep, fq, compatible_flip_left, compatible_flip_right] using hcompatible e he f hf hef
  have hmatch : searchMatching ones holes (11-ones.length) (cellList (twoCells two)) [] = true := by
    apply searchMatching_of_involution ones holes ms (mate_involutive hs) hma hmc
    · rw [length_cellList, twoCells_card hs]
      change 2 * two.card = 2 * (11 - (cellList one).length)
      rw [length_cellList]
      omega
    · exact nodup_cellList _
    · intro p hp
      obtain ⟨hm, hn⟩ := mate_mem_and_ne hs ((mem_cellList ..).mp hp)
      exact ⟨(mem_cellList ..).mpr hm,hn⟩
    · simp
  have honel : ones.length = one.card := length_cellList _
  have hhollen : holes.length = (holeSet one two).card := length_cellList _
  have success : s11ForOnes ones = true := by
    unfold s11ForOnes
    have htest : ¬ (ones.length < 6 || 9 < ones.length || !c4Free ones) = true := by
      simp [honel, not_lt.mpr h6, not_lt.mpr h9]
      exact hc4
    rw [ite_eq_right htest]
    have hcount : ones.length - 6 = holes.length := by rw [honel, hhollen,hholes]
    rw [hcount]
    apply chooseAny_of_sublist (holes_sublist one two)
    rw [matching_cells hs]
    exact hmatch
  have hfound := length11From_of_success success b hfirst h12 h23
  rw [no_length_eleven b hb] at hfound
  contradiction

end XuYan
