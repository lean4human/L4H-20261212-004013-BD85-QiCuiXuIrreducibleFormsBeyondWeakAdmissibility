import Weak4Core

namespace XuYan

noncomputable def edgeAt (two : Finset SquareEdge) (p : SquareCell) (hp : p ∈ twoCells two) :
    SquareEdge := (Finset.mem_biUnion.mp hp).choose

theorem edgeAt_spec (two : Finset SquareEdge) (p : SquareCell) (hp : p ∈ twoCells two) :
    edgeAt two p hp ∈ two ∧ p ∈ endpoint (edgeAt two p hp) :=
  (Finset.mem_biUnion.mp hp).choose_spec

theorem edgeAt_eq {one : Finset SquareCell} {two : Finset SquareEdge} (hs : SimpleConfig one two)
    (p : SquareCell) (hp : p ∈ twoCells two) (e : SquareEdge) (he : e ∈ two)
    (hep : p ∈ endpoint e) : edgeAt two p hp = e := by
  by_contra hn
  have h := edgeAt_spec two p hp
  exact (Finset.disjoint_left.mp (hs.two_disjoint _ h.1 e he hn) h.2) hep

noncomputable def mate (two : Finset SquareEdge) (p : SquareCell) : SquareCell :=
  if hp : p ∈ twoCells two then
    let e := edgeAt two p hp
    if p = e.1 then e.2 else e.1
  else p

theorem mate_first {one : Finset SquareCell} {two : Finset SquareEdge} (hs : SimpleConfig one two)
    {e : SquareEdge} (he : e ∈ two) : mate two e.1 = e.2 := by
  have hm : e.1 ∈ endpoint e := by simp [endpoint]
  have hp : e.1 ∈ twoCells two := Finset.mem_biUnion.mpr ⟨e,he,hm⟩
  simp [mate, hp, edgeAt_eq hs e.1 hp e he hm]

theorem mate_second {one : Finset SquareCell} {two : Finset SquareEdge} (hs : SimpleConfig one two)
    {e : SquareEdge} (he : e ∈ two) : mate two e.2 = e.1 := by
  have hm : e.2 ∈ endpoint e := by simp [endpoint]
  have hp : e.2 ∈ twoCells two := Finset.mem_biUnion.mpr ⟨e,he,hm⟩
  simp [mate, hp, edgeAt_eq hs e.2 hp e he hm, (hs.distinct e he).symm]

theorem mate_involutive {one : Finset SquareCell} {two : Finset SquareEdge}
    (hs : SimpleConfig one two) : Function.Involutive (mate two) := by
  intro p
  by_cases hp : p ∈ twoCells two
  · obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp hp
    simp only [endpoint, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · rw [h, mate_first hs he, mate_second hs he]
    · rw [h, mate_second hs he, mate_first hs he]
  · simp [mate,hp]

theorem mate_mem_and_ne {one : Finset SquareCell} {two : Finset SquareEdge}
    (hs : SimpleConfig one two) {p : SquareCell} (hp : p ∈ twoCells two) :
    mate two p ∈ twoCells two ∧ mate two p ≠ p := by
  obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp hp
  simp only [endpoint, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · rw [h, mate_first hs he]
    exact ⟨Finset.mem_biUnion.mpr ⟨e,he,by simp [endpoint]⟩,(hs.distinct e he).symm⟩
  · rw [h, mate_second hs he]
    exact ⟨Finset.mem_biUnion.mpr ⟨e,he,by simp [endpoint]⟩,hs.distinct e he⟩

theorem mate_tracks_edge {one : Finset SquareCell} {two : Finset SquareEdge}
    (hs : SimpleConfig one two) {p : SquareCell} (hp : mate two p ≠ p) :
    ∃ e ∈ two, (p, mate two p) = e ∨ (p, mate two p) = (e.2,e.1) := by
  have hm : p ∈ twoCells two := by
    by_contra hnot
    exact hp (by simp [mate,hnot])
  obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hm
  refine ⟨e,he,?_⟩
  simp only [endpoint, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h
  · left
    obtain ⟨a,b⟩ := e
    rw [h, mate_first hs he]
  · right
    rw [h, mate_second hs he]

end XuYan
