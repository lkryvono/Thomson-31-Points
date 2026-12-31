module
meta import T31Reader
public import T31.ResidualBits
public import T31.Extract

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
-- Two named projections of subexpressions, defined solely for proofs.
abbrev31 "Signals.bin"

namespace T31.Search
namespace Words

def chosen (w todo : Nat) := todo &&& ((guard w ||| todo) ^^^ (guard w ||| todo) - ones31 w)
def rest (w todo : Nat) := chosen w todo ^^^ (todo ||| chosen w todo)
def previous (w todo : Nat) := rep w &&& (rest w todo <<< 32)
def fresh (w todo : Nat) := rep w ^^^ nonzero w (previous w todo)
def mux (m x y : Nat) := y ^^^ (m &&& (x ^^^ y))
def dif (x : Nat) := x ^^^ (x <<< 32)
def hole (w code : Nat) := code &&& (ones31 w * 15)
def dupError (w beginMask a b h : Nat) :=
  rep w &&& (beginMask ^^^ (beginMask ||| (dif a ||| (dif b ||| dif h))))

end Words
open Words

structure Controls (t : Tables31) (s : State31) (h : Hints31) (p : Move31) : Prop where
  filled : rep h.width ^^^ s.active = 0
  stop : rest h.width h.todo >>> ((h.width - 1)*32) = 0
  safe : low h.width ^^^ (low h.width ||| h.todo) = 0
  link : h.todo ^^^ mux (fresh h.width h.todo) (options31 t s h p) (previous h.width h.todo) = 0
  roots : fresh h.width h.todo ^^^ p.mask = 0
  copies : dupError h.width (fresh h.width h.todo) (leftEnd31 t s h p)
             h.b (hole h.width h.code) = 0

theorem ctl_filled (t : Tables31) (s : State31) (h : Hints31) (p : Move31)
    (one : h.one = ones31 h.width) (ok : (branch31 t s h p).bad = 0) : rep h.width ^^^ s.active = 0 := by
  obtain ⟨w,o,b,todo,left,code⟩ := h
  change o = ones31 w at one
  subst o
  let L {a b : Nat} (r : Nat.lor a b = 0) : a = 0 := (Nat.or_eq_zero_iff.mp r).1
  let R {a b : Nat} (r : Nat.lor a b = 0) : b = 0 := (Nat.or_eq_zero_iff.mp r).2
  exact R (R (L (L (L (L (L (L (L (L (L (L (L (ok)))))))))))))

theorem ctl_stop (t : Tables31) (s : State31) (h : Hints31) (p : Move31)
    (one : h.one = ones31 h.width) (ok : (branch31 t s h p).bad = 0) : rest h.width h.todo >>> ((h.width - 1)*32) = 0 := by
  obtain ⟨w,o,b,todo,left,code⟩ := h
  change o = ones31 w at one
  subst o
  let L {a b : Nat} (r : Nat.lor a b = 0) : a = 0 := (Nat.or_eq_zero_iff.mp r).1
  let R {a b : Nat} (r : Nat.lor a b = 0) : b = 0 := (Nat.or_eq_zero_iff.mp r).2
  exact R (L (L (L (L (L (L (ok)))))))

theorem ctl_safe (t : Tables31) (s : State31) (h : Hints31) (p : Move31)
    (one : h.one = ones31 h.width) (ok : (branch31 t s h p).bad = 0) : low h.width ^^^ (low h.width ||| h.todo) = 0 := by
  obtain ⟨w,o,b,todo,left,code⟩ := h
  change o = ones31 w at one
  subst o
  let L {a b : Nat} (r : Nat.lor a b = 0) : a = 0 := (Nat.or_eq_zero_iff.mp r).1
  let R {a b : Nat} (r : Nat.lor a b = 0) : b = 0 := (Nat.or_eq_zero_iff.mp r).2
  exact L (L (R (L (L (L (L (L (ok))))))))

theorem linkSplit {a b c d x y z u : Nat}
    (h : Nat.xor a (Nat.xor b (Nat.land c (Nat.xor d b))) = 0)
    (e : x = a) (f : y = b) (g : z = c) (l : u = d) : x ^^^ mux z u y = 0 := by
  rw [e,f,g,l]
  exact h

theorem ctl_link (t : Tables31) (s : State31) (h : Hints31) (p : Move31)
    (one : h.one = ones31 h.width) (ok : (branch31 t s h p).bad = 0) : h.todo ^^^ mux (fresh h.width h.todo) (options31 t s h p) (previous h.width h.todo) = 0 := by
  let L {a b : Nat} (r : Nat.lor a b = 0) : a = 0 := (Nat.or_eq_zero_iff.mp r).1
  let R {a b : Nat} (r : Nat.lor a b = 0) : b = 0 := (Nat.or_eq_zero_iff.mp r).2
  have raw := R (R (L (L (L (L (L (ok)))))))
  refine linkSplit raw rfl ?_ ?_ ?_
  · obtain ⟨w,o,b,todo,left,code⟩ := h
    change o = ones31 w at one
    subst o
    rfl
  · obtain ⟨w,o,b,todo,left,code⟩ := h
    change o = ones31 w at one
    subst o
    rfl
  · rfl

theorem ctl_roots (t : Tables31) (s : State31) (h : Hints31) (p : Move31)
    (one : h.one = ones31 h.width) (ok : (branch31 t s h p).bad = 0) : fresh h.width h.todo ^^^ p.mask = 0 := by
  obtain ⟨w,o,b,todo,left,code⟩ := h
  change o = ones31 w at one
  subst o
  let L {a b : Nat} (r : Nat.lor a b = 0) : a = 0 := (Nat.or_eq_zero_iff.mp r).1
  let R {a b : Nat} (r : Nat.lor a b = 0) : b = 0 := (Nat.or_eq_zero_iff.mp r).2
  exact R (L (L (L (L (ok)))))

theorem ctl_copies (t : Tables31) (s : State31) (h : Hints31) (p : Move31)
    (one : h.one = ones31 h.width) (ok : (branch31 t s h p).bad = 0) : dupError h.width (fresh h.width h.todo) (leftEnd31 t s h p) h.b (hole h.width h.code) = 0 := by
  obtain ⟨w,o,b,todo,left,code⟩ := h
  change o = ones31 w at one
  subst o
  let L {a b : Nat} (r : Nat.lor a b = 0) : a = 0 := (Nat.or_eq_zero_iff.mp r).1
  let R {a b : Nat} (r : Nat.lor a b = 0) : b = 0 := (Nat.or_eq_zero_iff.mp r).2
  exact R (L (L (L (ok))))

theorem controls_ok (t : Tables31) (s : State31) (h : Hints31) (p : Move31)
    (one : h.one = ones31 h.width) (ok : (branch31 t s h p).bad = 0) : Controls t s h p :=
  ⟨ctl_filled t s h p one ok,
    ctl_stop t s h p one ok,
    ctl_safe t s h p one ok,
    ctl_link t s h p one ok,
    ctl_roots t s h p one ok,
    ctl_copies t s h p one ok⟩

end T31.Search
