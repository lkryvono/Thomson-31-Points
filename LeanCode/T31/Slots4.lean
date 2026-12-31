module
public import T31.Overlay4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

abbrev Matrix := ℕ → Slots

structure Stack (n : ℕ) (v : Slots) (b : Tests) (s : Matrix) : Prop where
  used : v.used = flags 128 n b
  self : Stored n v.self (4*bulk) b (fun i => (s i).self)
  pl : Stored n v.pl (2*bulk) b (fun i => (s i).pl)
  ph : Stored n v.ph (2*bulk) b (fun i => (s i).ph)
  nl : Stored n v.nl (2*bulk) b (fun i => (s i).nl)
  nh : Stored n v.nh (2*bulk) b (fun i => (s i).nh)
  zl : Stored n v.zl (2*bulk) b (fun i => (s i).zl)
  zh : Stored n v.zh (2*bulk) b (fun i => (s i).zh)
  jl : Stored n v.jl (4*bulk) b (fun i => (s i).jl)
  jh : Stored n v.jh (4*bulk) b (fun i => (s i).jh)
  kl : Stored n v.kl (4*bulk) b (fun i => (s i).kl)
  kh : Stored n v.kh (4*bulk) b (fun i => (s i).kh)

structure Ticket (n : ℕ) (w : Slots) (t : Matrix) : Prop where
  self : Bound n w.self (4*bulk) (fun i => (t i).self)
  pl : Bound n w.pl (2*bulk) (fun i => (t i).pl)
  ph : Bound n w.ph (2*bulk) (fun i => (t i).ph)
  nl : Bound n w.nl (2*bulk) (fun i => (t i).nl)
  nh : Bound n w.nh (2*bulk) (fun i => (t i).nh)
  zl : Bound n w.zl (2*bulk) (fun i => (t i).zl)
  zh : Bound n w.zh (2*bulk) (fun i => (t i).zh)
  jl : Bound n w.jl (4*bulk) (fun i => (t i).jl)
  jh : Bound n w.jh (4*bulk) (fun i => (t i).jh)
  kl : Bound n w.kl (4*bulk) (fun i => (t i).kl)
  kh : Bound n w.kh (4*bulk) (fun i => (t i).kh)

def emptyM : Matrix := fun _ => nil4
def insertM (b : Tests) (s t : Matrix) : Matrix := fun i => if b i then t i else s i
def grow (v w : Slots) (u : ℕ) : Slots :=
  let ap := fun x y => x + (bits u 128 &&& y)
  ⟨v.used+u,ap v.self w.self,
    ap v.pl w.pl,
    ap v.ph w.ph,
    ap v.nl w.nl,
    ap v.nh w.nh,
    ap v.zl w.zl,
    ap v.zh w.zh,
    ap v.jl w.jl,
    ap v.jh w.jh,
    ap v.kl w.kl,
    ap v.kh w.kh⟩

theorem init_stack (n : ℕ) : Stack n nil4 never emptyM :=
  ⟨empty_flags n,empty_store n _,empty_store n _,empty_store n _,empty_store n _,empty_store n _,empty_store n _,empty_store n _,empty_store n _,empty_store n _,empty_store n _,empty_store n _⟩

theorem insert_field {n : ℕ} {a b : Tests} {s t : Matrix} {x y k : ℕ} (f : Slots → ℕ)
    (u : Stored n x k a (fun i => f (s i))) (v : Bound n y k (fun i => f (t i)))
    (d : Apart n b a) (w : k < 2^128) :
    Stored n (x+(bits (flags 128 n b) 128 &&& y)) k (combine a b) (fun i => f (insertM b s t i)) := by
  have eq : nextR b (fun i => f (s i)) (fun i => f (t i)) = fun i => f (insertM b s t i) := by
    funext i;cases z : b i <;> simp [z,nextR,insertM]
  rw [← eq]
  exact u.overlay v d w

theorem more_stack {n : ℕ} {a b : Tests} {v w : Slots} {s t : Matrix}
    (u : Stack n v a s) (k : Ticket n w t) (d : Apart n b a) :
    Stack n (grow v w (flags 128 n b)) (combine a b) (insertM b s t) := by
  refine ⟨?_,
    insert_field Slots.self u.self k.self d (by decide),
    insert_field Slots.pl u.pl k.pl d (by decide),
    insert_field Slots.ph u.ph k.ph d (by decide),
    insert_field Slots.nl u.nl k.nl d (by decide),
    insert_field Slots.nh u.nh k.nh d (by decide),
    insert_field Slots.zl u.zl k.zl d (by decide),
    insert_field Slots.zh u.zh k.zh d (by decide),
    insert_field Slots.jl u.jl k.jl d (by decide),
    insert_field Slots.jh u.jh k.jh d (by decide),
    insert_field Slots.kl u.kl k.kl d (by decide),
    insert_field Slots.kh u.kh k.kh d (by decide)⟩
  change v.used + flags 128 n b = _
  rw [u.used,d.plus]

end
end T31.One.Lane.Block
