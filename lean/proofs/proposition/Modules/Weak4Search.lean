import Mathlib

namespace XuYan

abbrev SquareCell := Fin 16
abbrev SquareEdge := SquareCell × SquareCell

def squareCells : List SquareCell := List.finRange 16

def row (p : SquareCell) : Fin 4 := ⟨p.val / 4, by have := p.isLt; omega⟩

def col (p : SquareCell) : Fin 4 := ⟨p.val % 4, by omega⟩

def cell (i j : Fin 4) : SquareCell := ⟨4 * i.val + j.val, by
  have := i.isLt
  have := j.isLt
  omega⟩

def opposite (e : SquareEdge) : SquareEdge :=
  (cell (row e.1) (col e.2), cell (row e.2) (col e.1))

def nondegenerate (e : SquareEdge) : Bool :=
  row e.1 != row e.2 && col e.1 != col e.2

def pairMem (d : SquareCell) (e : SquareEdge) : Bool := d == e.1 || d == e.2

def pairMatches (d e : SquareEdge) : Bool :=
  (d.1 == e.1 && d.2 == e.2) || (d.1 == e.2 && d.2 == e.1)

def disjointAt (p : SquareCell) (e : SquareEdge) : Bool :=
  row p != row e.1 && row p != row e.2 && col p != col e.1 && col p != col e.2

def crossHasHole (holes : List SquareCell) (p : SquareCell) (e : SquareEdge) : Bool :=
  holes.contains (cell (row p) (col e.1)) ||
  holes.contains (cell (row p) (col e.2)) ||
  holes.contains (cell (row e.1) (col p)) ||
  holes.contains (cell (row e.2) (col p))

def allowedEdge (ones holes : List SquareCell) (e : SquareEdge) : Bool :=
  let o := opposite e
  !(nondegenerate e && (ones.contains o.1 && ones.contains o.2)) &&
  ones.all (fun p => !disjointAt p e || crossHasHole holes p e)

def dependency (holes : List SquareCell) (e f : SquareEdge) : Bool :=
  let o := opposite e
  nondegenerate e && nondegenerate f && !pairMatches o f &&
  !holes.contains o.1 && !holes.contains o.2 &&
    (pairMem o.1 f || pairMem o.2 f)

def compatible (holes : List SquareCell) (e f : SquareEdge) : Bool :=
  !(dependency holes e f && dependency holes f e)

def searchMatching (ones holes : List SquareCell) :
    Nat → List SquareCell → List SquareEdge → Bool
  | 0, free, _ => free.isEmpty
  | _+1, [], _ => false
  | k+1, p::rest, used => rest.any fun q =>
      let e : SquareEdge := (p,q)
      allowedEdge ones holes e && used.all (compatible holes e) &&
      searchMatching ones holes k (rest.erase q) (e::used)

def c4Free (ones : List SquareCell) : Bool :=
  let coords := List.finRange 4
  coords.all fun i =>
  coords.all fun k =>
  !(i.val < k.val) ||
  (coords.all fun j =>
  coords.all fun l =>
  !(j.val < l.val) ||
  !(ones.contains (cell i j) && ones.contains (cell i l) &&
    ones.contains (cell k j) && ones.contains (cell k l)))

def chooseAny {α : Type} (k : ℕ) (xs : List α) (test : List α → Bool) : Bool :=
  match k, xs with
  | 0, _ => test []
  | _+1, [] => false
  | k+1, x::xs =>
    if xs.length < k then false else
    chooseAny k xs (fun tail => test (x::tail)) || chooseAny (k+1) xs test
termination_by xs.length

def s11ForOnes (ones : List SquareCell) : Bool :=
  if ones.length < 6 || 9 < ones.length || !c4Free ones then false else
    let rest := squareCells.filter fun p => !ones.contains p
    chooseAny (ones.length - 6) rest (fun holes =>
      let free := rest.filter fun p => !holes.contains p
      searchMatching ones holes (11 - ones.length) free [])

def maskRow (i : Fin 4) (b : Fin 16) : List SquareCell :=
  (List.finRange 4).filterMap fun j => if b.val.testBit j.val then some (cell i j) else none

def firstRow (b : Fin 16) : List SquareCell := maskRow 0 b

def remainingRows : List SquareCell :=
  squareCells.filter (fun p => row p != 0)

def length11FromRowPair (b b₁ : Fin 16) : Bool :=
  (List.finRange 16).any fun b₂ =>
  b₁ ≤ b₂ && (List.finRange 16).any fun b₃ =>
    b₂ ≤ b₃ && s11ForOnes (firstRow b ++ maskRow 1 b₁ ++ maskRow 2 b₂ ++ maskRow 3 b₃)

def length11From (b : Fin 16) : Bool :=
  (List.finRange 16).any (length11FromRowPair b)

end XuYan
