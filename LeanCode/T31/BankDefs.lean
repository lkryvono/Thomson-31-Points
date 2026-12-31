module
public import T31.BankMini
public import T31.Certificates.Bank.Bank4
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
theorem mini_debit (q : B4.Pack) (f : Cert.Face) (x : B4.Extra) (g : Account) (n i : ℕ) :
    Mini.debitPage q g n f x i = debitPage q g n f x i := rfl
theorem mini_item (q : B4.Pack) (g : Account) (i : ℕ) :
    Mini.bankItem q g i = bankItem q g i := rfl
theorem mini_seg (f : ℕ → Bool) (k n : ℕ) : Mini.segment f k n = segment f k n := rfl

end
end T31.One.Lane.Fix
