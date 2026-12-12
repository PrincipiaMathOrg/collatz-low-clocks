import Collatz.Community.Ledger.OneBottomTransport
/-! # Three small donors for row 298 on the class q = 12730685455813 mod 2^45

For `d = 298 + 3456 q` with `q = 12730685455813 + 2^45 k` (the class missed by the single-bottom
table with donor `407764 + 4718592 q`), each of
`X1 = 244 + 1728 q = (d+190)/2`, `X2 = 523 + 4608 q = (4d+377)/3`, `X3 = 2836 + 27648 q = 8d+452`
meets `d` on the lower arm and `9d-1` on the upper arm, uniformly in `k`. Hence the comparison
`P d ↔ P (9d-1)` is equivalent to the comparison at the donor for every step-invariant `P`.
`X1 < d`. Rows: `X1, X3 = 244 mod 288`, `X2 = 91 mod 144`. Found by exact inverse-tree search. -/
namespace CollatzConjecture.Row298Q45SmallDonor
open Function
open OneBottomTransport (d)
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000

def r : ℕ := 12730685455813

private theorem label {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

def X1 (q : ℕ) := 244+1728*q

theorem X1_lower (k : ℕ) :
    shortcutStep^[16] (d (r+2^45*k))=shortcutStep^[15] (X1 (r+2^45*k)) := by
  rw [show d (r+2^45*k)=43997248935290026+2^16*(1855425871872*k) by unfold d r;omega,
    show X1 (r+2^45*k)=21998624467645108+2^15*(1855425871872*k) by unfold X1 r;omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[16] 43997248935290026=163136772022637 by decide +kernel,show shortcutStep^[15] 21998624467645108=163136772022637 by decide +kernel,
    show shortcutSlope 16 43997248935290026=243 by decide +kernel,show shortcutSlope 15 21998624467645108=243 by decide +kernel]

theorem X1_upper (k : ℕ) :
    shortcutStep^[44] (9*d (r+2^45*k)-1)=shortcutStep^[43] (9*X1 (r+2^45*k)-1) := by
  rw [show 9*d (r+2^45*k)-1=395975240417610233+2^44*(62208*k) by unfold d r;omega,
    show 9*X1 (r+2^45*k)-1=197987620208805971+2^43*(62208*k) by unfold X1 r;omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[44] 395975240417610233=78482588120912 by decide +kernel,show shortcutStep^[43] 197987620208805971=78482588120912 by decide +kernel,
    show shortcutSlope 44 395975240417610233=3486784401 by decide +kernel,show shortcutSlope 43 197987620208805971=3486784401 by decide +kernel]
theorem X1_transport {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {q : ℕ}
    (phase : q%2^45=r) : (P (d q) ↔ P (9*d q-1)) ↔ (P (X1 q) ↔ P (9*X1 q-1)) := by
  have form : q=r+2^45*(q/2^45) := by rw [←phase,Nat.mod_add_div]
  have lo:=X1_lower (q/2^45)
  have up:=X1_upper (q/2^45)
  rw [←form] at lo up
  have ld:=label inv 16 (d q);rw [lo] at ld
  have left:=ld.trans (label inv 15 (X1 q)).symm
  have ud:=label inv 44 (9*d q-1);rw [up] at ud
  have right:=ud.trans (label inv 43 (9*X1 q-1)).symm
  exact ⟨fun p=>left.symm.trans (p.trans right),fun p=>left.trans (p.trans right.symm)⟩

theorem X1_row (q : ℕ) : X1 q%288=244 := by unfold X1;omega

def X2 (q : ℕ) := 523+4608*q

theorem X2_lower (k : ℕ) :
    shortcutStep^[11] (d (r+2^45*k))=shortcutStep^[13] (X2 (r+2^45*k)) := by
  rw [show d (r+2^45*k)=43997248935290026+2^11*(59373627899904*k) by unfold d r;omega,
    show X2 (r+2^45*k)=58662998580386827+2^13*(19791209299968*k) by unfold X2 r;omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[11] 43997248935290026=580041856080485 by decide +kernel,show shortcutStep^[13] 58662998580386827=580041856080485 by decide +kernel,
    show shortcutSlope 11 43997248935290026=27 by decide +kernel,show shortcutSlope 13 58662998580386827=81 by decide +kernel]
  omega

theorem X2_upper (k : ℕ) :
    shortcutStep^[44] (9*d (r+2^45*k)-1)=shortcutStep^[46] (9*X2 (r+2^45*k)-1) := by
  rw [show 9*d (r+2^45*k)-1=395975240417610233+2^44*(62208*k) by unfold d r;omega,
    show 9*X2 (r+2^45*k)-1=527966987223481442+2^46*(20736*k) by unfold X2 r;omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[44] 395975240417610233=78482588120912 by decide +kernel,show shortcutStep^[46] 527966987223481442=78482588120912 by decide +kernel,
    show shortcutSlope 44 395975240417610233=3486784401 by decide +kernel,show shortcutSlope 46 527966987223481442=10460353203 by decide +kernel]
  omega

theorem X2_transport {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {q : ℕ}
    (phase : q%2^45=r) : (P (d q) ↔ P (9*d q-1)) ↔ (P (X2 q) ↔ P (9*X2 q-1)) := by
  have form : q=r+2^45*(q/2^45) := by rw [←phase,Nat.mod_add_div]
  have lo:=X2_lower (q/2^45)
  have up:=X2_upper (q/2^45)
  rw [←form] at lo up
  have ld:=label inv 11 (d q);rw [lo] at ld
  have left:=ld.trans (label inv 13 (X2 q)).symm
  have ud:=label inv 44 (9*d q-1);rw [up] at ud
  have right:=ud.trans (label inv 46 (9*X2 q-1)).symm
  exact ⟨fun p=>left.symm.trans (p.trans right),fun p=>left.trans (p.trans right.symm)⟩

theorem X2_row (q : ℕ) : X2 q%144=91 := by unfold X2;omega

def X3 (q : ℕ) := 2836+27648*q

theorem X3_lower (k : ℕ) :
    shortcutStep^[10] (d (r+2^45*k))=shortcutStep^[13] (X3 (r+2^45*k)) := by
  rw [show d (r+2^45*k)=43997248935290026+2^10*(118747255799808*k) by unfold d r;omega,
    show X3 (r+2^45*k)=351977991482320660+2^13*(118747255799808*k) by unfold X3 r;omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[10] 43997248935290026=386694570720323 by decide +kernel,show shortcutStep^[13] 351977991482320660=386694570720323 by decide +kernel,
    show shortcutSlope 10 43997248935290026=9 by decide +kernel,show shortcutSlope 13 351977991482320660=9 by decide +kernel]

theorem X3_upper (k : ℕ) :
    shortcutStep^[44] (9*d (r+2^45*k)-1)=shortcutStep^[47] (9*X3 (r+2^45*k)-1) := by
  rw [show 9*d (r+2^45*k)-1=395975240417610233+2^44*(62208*k) by unfold d r;omega,
    show 9*X3 (r+2^45*k)-1=3167801923340885939+2^47*(62208*k) by unfold X3 r;omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[44] 395975240417610233=78482588120912 by decide +kernel,show shortcutStep^[47] 3167801923340885939=78482588120912 by decide +kernel,
    show shortcutSlope 44 395975240417610233=3486784401 by decide +kernel,show shortcutSlope 47 3167801923340885939=3486784401 by decide +kernel]

theorem X3_transport {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {q : ℕ}
    (phase : q%2^45=r) : (P (d q) ↔ P (9*d q-1)) ↔ (P (X3 q) ↔ P (9*X3 q-1)) := by
  have form : q=r+2^45*(q/2^45) := by rw [←phase,Nat.mod_add_div]
  have lo:=X3_lower (q/2^45)
  have up:=X3_upper (q/2^45)
  rw [←form] at lo up
  have ld:=label inv 10 (d q);rw [lo] at ld
  have left:=ld.trans (label inv 13 (X3 q)).symm
  have ud:=label inv 44 (9*d q-1);rw [up] at ud
  have right:=ud.trans (label inv 47 (9*X3 q-1)).symm
  exact ⟨fun p=>left.symm.trans (p.trans right),fun p=>left.trans (p.trans right.symm)⟩

theorem X3_row (q : ℕ) : X3 q%288=244 := by unfold X3;omega

theorem X1_lt (q : ℕ) : X1 q<d q := by unfold X1 d;omega

#print axioms X1_transport
#print axioms X2_transport
#print axioms X3_transport
end CollatzConjecture.Row298Q45SmallDonor
