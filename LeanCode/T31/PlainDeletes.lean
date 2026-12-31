module
public import T31.PlainClose
public import T31.LabelDeletes

@[expose] public section

namespace T31.Labels.Plain
theorem deletes {p : Table} {w : Cert} (ok : accept p w = true) : Deletes p.rates w.code := by
  intro price T hp Y A σ g b r
  exact accepted hp g b r ok

theorem deletes_list {p : Table} {ws : List Cert} (ok : ws.all (accept p) = true)
    {w : Cert} (mem : w ∈ ws) : Deletes p.rates w.code :=
  deletes (List.all_eq_true.mp ok w mem)
end T31.Labels.Plain

-- The local theorem audit includes private lemmas.
