module
meta import T31Reader
public import T31.Edit

@[expose] public section
set_option Elab.async false
namespace T31.Search.Packed
theorem agg4 (f : Nat → Nat) : agg 4 f = ((f 0 ||| f 1) ||| (f 2 ||| f 3)) := by rfl
theorem agg31 (f : Nat → Nat) : agg 31 f = ((((f 0 ||| (f 1 ||| f 2)) ||| ((f 3 ||| f 4) ||| (f 5 ||| f 6))) ||| (((f 7 ||| f 8) ||| (f 9 ||| f 10)) ||| ((f 11 ||| f 12) ||| (f 13 ||| f 14)))) ||| ((((f 15 ||| f 16) ||| (f 17 ||| f 18)) ||| ((f 19 ||| f 20) ||| (f 21 ||| f 22))) ||| (((f 23 ||| f 24) ||| (f 25 ||| f 26)) ||| ((f 27 ||| f 28) ||| (f 29 ||| f 30))))) := by rfl
theorem agg32 (f : Nat → Nat) : agg 32 f = (((((f 0 ||| f 1) ||| (f 2 ||| f 3)) ||| ((f 4 ||| f 5) ||| (f 6 ||| f 7))) ||| (((f 8 ||| f 9) ||| (f 10 ||| f 11)) ||| ((f 12 ||| f 13) ||| (f 14 ||| f 15)))) ||| ((((f 16 ||| f 17) ||| (f 18 ||| f 19)) ||| ((f 20 ||| f 21) ||| (f 22 ||| f 23))) ||| (((f 24 ||| f 25) ||| (f 26 ||| f 27)) ||| ((f 28 ||| f 29) ||| (f 30 ||| f 31))))) := by rfl
end T31.Search.Packed
