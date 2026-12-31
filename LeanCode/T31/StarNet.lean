module
meta import T31Reader
public import T31.Exclusion
public import T31.Core.Plain
public import T31.KernelRfl

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

structure Job where
  t : Tables31
  s : State31
  x : Star31
  heads : Nat

def input (t : Tables31) (b : Size31) (d : Data31) (p : State31) : Job :=
  ⟨t,spreadStars p b,billInputs b d,p.active⟩

namespace Job
variable (a : Job)
def w := a.x.width
def o := ones31 a.w
def all := Words.rep a.w
def todo := a.x.todo
def fee := a.x.fee
def v := Words.chosen a.w a.todo
def rest := a.todo ^^^ a.v
def prev := (a.rest <<< 32) &&& a.all
def head := flip a.w (nz a.w a.prev)
def nbr (k : Nat) := sel a.w 31 k (adj a.w a.s)
def nv := a.nbr a.v
def L : Nat → Nat
 | 0 => a.s.l4
 | 1 => a.s.l5
 | 2 => a.s.l6
 | 3 => a.s.l7
 | _ => a.o * a.t.d8
def digit (k u : Nat) := agg 5 fun i => (nz a.w (k &&& a.L i) &&& a.o)*(i+u)
def h := a.digit a.v 4
def go (j : Nat) := over a.w a.h (a.o*j)
def curr : Nat → Nat
 | 0 => a.x.first
 | 1 => a.x.second
 | j+2 => cut (a.nbr (curr (j+1)) &&& a.nv) (curr j)
def seen : Nat → Nat
 | 0 => 0
 | 1 => (a.go 0 &&& a.curr 0) ||| 0
 | j+2 => seen (j+1) ||| (a.go (j+1) &&& a.curr (j+1))
def letter (j : Nat) := a.digit (a.curr j) 1
def word : Nat → Nat
 | 0 => 0
 | 1 => ((((a.letter 0+0) ^^^ 0) &&& a.go 0) ^^^ 0)
 | j+2 => mux (a.go (j+1)) (word (j+1)*6+a.letter (j+1)) (word (j+1))
def avail (i g : Nat) := over a.w (g*a.o) (count a.w (a.L i)) &&& a.o
def av := a.avail 0 a.t.d4 ||| (a.avail 3 a.t.d7 <<< 1)
def tyBit (m : Nat) := flip a.w (nz a.w (a.v &&& m)) &&& a.o
def ty := a.tyBit a.o + a.tyBit (a.o * (a.t.d8*256+255))
def cls := a.ty + ((a.h+a.o*4) &&& (a.o*7))*3
def key := (a.word 8 <<< 8) ||| (a.av <<< 2) ||| (a.cls <<< 4) ||| a.s.lane
def across : Nat → Nat
 | 0 => flip a.w a.head
 | j+1 => across j &&& (across j <<< (32*2^j))
def bank : Nat → Nat
 | 0 => a.fee
 | j+1 => bank j + ((bank j <<< (32*2^j)) &&& a.across j)
def prep := a.s.bad ||| (a.all ^^^ a.s.active) ||| (a.all ^^^ nz a.w a.v)
def ready := (a.head ^^^ a.heads) ||| cut (a.prev ^^^ a.todo) a.head |||
      (a.rest >>> ((a.w-1)*32))
def small := many a.w a.x.first ||| many a.w a.x.second |||
      ((a.x.first ||| a.x.second ||| a.todo ||| a.fee) &&& Words.guard a.w)
def some := flip a.w (nz a.w a.x.first &&& nz a.w a.x.second)
def close := (a.h ^^^ count a.w a.nv) ||| flip a.w (nz a.w a.h)
def edge := cut a.x.second (cut (a.nbr a.x.first &&& a.nv) 0)
def guard (j : Nat) := a.go j &&& (cut (a.curr j) a.nv ||| (a.curr j &&& a.seen j) |||
        flip a.w (nz a.w (a.curr j)) ||| many a.w (a.curr j))
def bad : Nat → Nat
 | 0 => a.prep ||| a.ready ||| a.small ||| a.some ||| a.close
 | 1 => bad 0 ||| a.guard 0 ||| a.edge
 | j+2 => bad (j+1) ||| a.guard (j+1)
def enough := flip a.w (nz a.w a.rest ||| over a.w (a.bank 5) (a.o*10000000))
def err := a.bad 8 ||| (a.nv ^^^ a.seen 8) ||| over a.w a.fee (a.o*10000001) ||| a.enough
end Job
end
end T31.Search.Packed.Star
