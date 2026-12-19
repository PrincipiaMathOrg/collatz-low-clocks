import Collatz.Community.Ledger.WalletFullBinary
namespace CollatzConjecture.WalletTwinDigit
open WalletFullBinary (buyer small)
theorem pair (x t : ℕ) (head : x=12+64*t) : shortcutStep^[6] x=2+9*t ∧ shortcutStep^[6] (3*x-4)=2+9*t:=by
  have l : x=12+2^6*t:=head
  have h : 3*x-4=32+2^6*(3*t):=by omega
  constructor
  · rw [l,shortcutIterate_add_pow];rfl
  · rw [h,shortcutIterate_add_pow,show shortcutStep^[6] 32=2 by decide +kernel,show shortcutSlope 6 32=3 by decide +kernel];ring
theorem front {x : ℕ} (head : 64∣9*x+20) : ∃ v,64*v=9*x+20 ∧ shortcutStep^[6] x=v ∧ shortcutStep^[6] (3*x-4)=v:=by
  obtain ⟨u,h⟩:=head
  have d : 64∣9*(x+52):=⟨u+7,by omega⟩
  obtain ⟨w,div⟩:=(show Nat.Coprime 64 9 by decide).dvd_of_dvd_mul_left d
  have eq : x=12+64*(x/64):=by omega
  exact ⟨2+9*(x/64),by omega,(pair x _ eq).1,(pair x _ eq).2⟩
theorem raw {w : ℕ} (head : 64∣9*small w+20) :
    ∃ v,64*v=9*small w+20 ∧ shortcutStep^[36] (buyer w)=v ∧ shortcutStep^[36] (9*buyer w-1)=v:=by
  obtain ⟨v,fee,l,h⟩:=front head
  obtain ⟨a,b⟩:=WalletFullBinary.raw w
  exact ⟨v,fee,WalletWholePairZero.join (j:=30) (k:=6) a l,WalletWholePairZero.join (j:=30) (k:=6) b h⟩
theorem six {w : ℕ} (hit : w%64=59) : shortcutStep^[36] (buyer w)=shortcutStep^[36] (9*buyer w-1):=by
  have h : 64∣9*small w+20:=by
    obtain ⟨s,eq⟩:=(show ∃ s,w=59+64*s from ⟨w/64,by omega⟩)
    exact ⟨119913581+129140163*s,by dsimp [small];omega⟩
  obtain ⟨_,_,l,u⟩:=raw h;exact l.trans u.symm
end CollatzConjecture.WalletTwinDigit
