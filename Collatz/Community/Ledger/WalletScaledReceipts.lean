import Collatz.Community.Ledger.WalletLiteralReciprocal
import Collatz.Community.Ledger.WalletReciprocalOpposite
namespace CollatzConjecture.WalletScaledReceipts
open WalletFiveEqualRank (Q)
open private lift from Collatz.Community.Ledger.WalletReciprocalReplacement
open private across from Collatz.Community.Ledger.WalletLiteralReciprocal
open private forever from Collatz.Community.Ledger.WalletReciprocalOpposite

structure Ticket where
  b0 : ℕ
  bs : ℕ
  g0 : ℕ
  gs : ℕ
  deriving DecidableEq

def B (r : Ticket) (t : ℕ) := r.b0+r.bs*t
def A (r : Ticket) (t : ℕ) := 64*B r t
def G (r : Ticket) (t : ℕ) := r.g0+r.gs*t
def Test (r : Ticket) (c : ℕ) := decide (c% (64*r.bs)=64*r.b0)
def Caller (r : Ticket) (b : ℕ) := decide (b%r.bs=r.b0)
structure Valid (r : Ticket) : Prop where
  pos : 0<r.b0
  width : r.b0<r.bs
  bought : ∀ t,TriplingNineStackedThree.Bottom (B r t)
  prices : ∀ t,0<G r t ∧ TriplingNineStackedThree.Bottom (G r t) ∧ 128*(G r t+1)≤A r t ∧ A r t/128<B r t
  outer : ∀ {P : ℕ→Prop},(∀ x,P x ↔ P (shortcutStep x))→∀ t,Q P (A r t)→Q P (B r t)
  inner : ∀ {P : ℕ→Prop},(∀ x,P x ↔ P (shortcutStep x))→∀ t,Q P (G r t)→Q P (A r t)
  opposite_b : ∀ j,shortcutStep^[j] r.b0≠shortcutStep^[j] (9*r.b0-1)
  opposite_a : ∀ j,shortcutStep^[j] (64*r.b0)≠shortcutStep^[j] (9*(64*r.b0)-1)
def r0 : Ticket :=⟨19252,39582418599936,4843,9895604649984⟩
private theorem r0_lo (t : ℕ) : shortcutStep^[0] (B r0 t)=shortcutStep^[6] (A r0 t) :=by
  rw [show (B r0 t)=(19252+39582418599936*t) by simp only [A,B,G,r0] <;> omega,show (A r0 t)=(1232128+2533274790395904*t) by simp only [A,B,G,r0] <;> omega]
  rw [lift 19252 39582418599936 0 19252 39582418599936 t (by decide) (by decide +kernel),lift 1232128 2533274790395904 6 19252 39582418599936 t (by decide) (by decide +kernel),show shortcutSlope 0 19252=1 by decide +kernel,show shortcutSlope 6 1232128=1 by decide +kernel]
private theorem r0_up (t : ℕ) : shortcutStep^[27] (9*B r0 t-1)=shortcutStep^[33] (9*A r0 t-1) :=by
  rw [show (9*B r0 t-1)=(173267+356241767399424*t) by simp only [A,B,G,r0] <;> omega,show (9*A r0 t-1)=(11089151+22799473113563136*t) by simp only [A,B,G,r0] <;> omega]
  rw [lift 173267 356241767399424 27 6176 2654208 t (by decide) (by decide +kernel),lift 11089151 22799473113563136 33 6176 2654208 t (by decide) (by decide +kernel),show shortcutSlope 27 173267=4782969 by decide +kernel,show shortcutSlope 33 11089151=4782969 by decide +kernel]
private theorem r0_ilo (t : ℕ) : shortcutStep^[21] (A r0 t)=shortcutStep^[13] (9*G r0 t-1) :=by
  rw [show (A r0 t)=(1232128+2533274790395904*t) by simp only [A,B,G,r0] <;> omega,show (9*G r0 t-1)=(43586+89060441849856*t) by simp only [A,B,G,r0] <;> omega]
  rw [lift 1232128 2533274790395904 21 431 1207959552 t (by decide) (by decide +kernel),lift 43586 89060441849856 13 431 10871635968 t (by decide) (by decide +kernel),show shortcutSlope 21 1232128=729 by decide +kernel,show shortcutSlope 13 43586=81 by decide +kernel]
private theorem r0_iup (t : ℕ) : shortcutStep^[48] (9*A r0 t-1)=shortcutStep^[40] (G r0 t) :=by
  rw [show (9*A r0 t-1)=(11089151+22799473113563136*t) by simp only [A,B,G,r0] <;> omega,show (G r0 t)=(4843+9895604649984*t) by simp only [A,B,G,r0] <;> omega]
  rw [lift 11089151 22799473113563136 48 47 81 t (by decide) (by decide +kernel),lift 4843 9895604649984 40 47 9 t (by decide) (by decide +kernel),show shortcutSlope 48 11089151=1162261467 by decide +kernel,show shortcutSlope 40 4843=10460353203 by decide +kernel]
private theorem r0_valid : Valid r0 :=by
  constructor
  · decide
  · decide
  · intro t;dsimp [B,r0];exact Or.inl (by omega)
  · intro t;dsimp [G,A,B,r0];exact ⟨by omega,Or.inr (Or.inl (by omega)),by omega,by omega⟩
  · intro P hp t;exact across hp _ _ _ _ 0 6 27 33 (r0_lo t) (r0_up t)
  · intro P hp t paid;exact across hp _ _ _ _ 21 13 48 40 (r0_ilo t) (r0_iup t) paid.symm
  · exact forever 19252 107 (by decide +kernel) (by decide +kernel)
  · exact forever 1232128 113 (by decide +kernel) (by decide +kernel)
def r1 : Ticket :=⟨9595,5188146770730811392,1396,739537035580145664⟩
private theorem r1_lo (t : ℕ) : shortcutStep^[0] (B r1 t)=shortcutStep^[6] (A r1 t) :=by
  rw [show (B r1 t)=(9595+5188146770730811392*t) by simp only [A,B,G,r1] <;> omega,show (A r1 t)=(614080+332041393326771929088*t) by simp only [A,B,G,r1] <;> omega]
  rw [lift 9595 5188146770730811392 0 9595 5188146770730811392 t (by decide) (by decide +kernel),lift 614080 332041393326771929088 6 9595 5188146770730811392 t (by decide) (by decide +kernel),show shortcutSlope 0 9595=1 by decide +kernel,show shortcutSlope 6 614080=1 by decide +kernel]
private theorem r1_up (t : ℕ) : shortcutStep^[39] (9*B r1 t-1)=shortcutStep^[45] (9*A r1 t-1) :=by
  rw [show (9*B r1 t-1)=(86354+46693320936577302528*t) by simp only [A,B,G,r1] <;> omega,show (9*A r1 t-1)=(5526719+2988372539940947361792*t) by simp only [A,B,G,r1] <;> omega]
  rw [lift 86354 46693320936577302528 39 14789 84934656 t (by decide) (by decide +kernel),lift 5526719 2988372539940947361792 45 14789 84934656 t (by decide) (by decide +kernel),show shortcutSlope 39 86354=94143178827 by decide +kernel,show shortcutSlope 45 5526719=94143178827 by decide +kernel]
private theorem r1_ilo (t : ℕ) : shortcutStep^[40] (A r1 t)=shortcutStep^[9] (G r1 t) :=by
  rw [show (A r1 t)=(614080+332041393326771929088*t) by simp only [A,B,G,r1] <;> omega,show (G r1 t)=(1396+739537035580145664*t) by simp only [A,B,G,r1] <;> omega]
  rw [lift 614080 332041393326771929088 40 74 301989888 t (by decide) (by decide +kernel),lift 1396 739537035580145664 9 74 1444408272617472 t (by decide) (by decide +kernel),show shortcutSlope 40 614080=129140163 by decide +kernel,show shortcutSlope 9 1396=27 by decide +kernel]
private theorem r1_iup (t : ℕ) : shortcutStep^[65] (9*A r1 t-1)=shortcutStep^[34] (9*G r1 t-1) :=by
  rw [show (9*A r1 t-1)=(5526719+2988372539940947361792*t) by simp only [A,B,G,r1] <;> omega,show (9*G r1 t-1)=(12563+6655833320221310976*t) by simp only [A,B,G,r1] <;> omega]
  rw [lift 5526719 2988372539940947361792 65 11 81 t (by decide) (by decide +kernel),lift 12563 6655833320221310976 34 11 387420489 t (by decide) (by decide +kernel),show shortcutSlope 65 5526719=68630377364883 by decide +kernel,show shortcutSlope 34 12563=14348907 by decide +kernel]
private theorem r1_valid : Valid r1 :=by
  constructor
  · decide
  · decide
  · intro t;dsimp [B,r1];exact Or.inr (Or.inl (by omega))
  · intro t;dsimp [G,A,B,r1];exact ⟨by omega,Or.inl (by omega),by omega,by omega⟩
  · intro P hp t;exact across hp _ _ _ _ 0 6 39 45 (r1_lo t) (r1_up t)
  · intro P hp t paid;exact across hp _ _ _ _ 40 9 65 34 (r1_ilo t) (r1_iup t) paid
  · exact forever 9595 68 (by decide +kernel) (by decide +kernel)
  · exact forever 614080 74 (by decide +kernel) (by decide +kernel)
def r2 : Ticket :=⟨12754,664082786653543858176,1396,79869999842655731712⟩
private theorem r2_lo (t : ℕ) : shortcutStep^[0] (B r2 t)=shortcutStep^[6] (A r2 t) :=by
  rw [show (B r2 t)=(12754+664082786653543858176*t) by simp only [A,B,G,r2] <;> omega,show (A r2 t)=(816256+42501298345826806923264*t) by simp only [A,B,G,r2] <;> omega]
  rw [lift 12754 664082786653543858176 0 12754 664082786653543858176 t (by decide) (by decide +kernel),lift 816256 42501298345826806923264 6 12754 664082786653543858176 t (by decide) (by decide +kernel),show shortcutSlope 0 12754=1 by decide +kernel,show shortcutSlope 6 816256=1 by decide +kernel]
private theorem r2_up (t : ℕ) : shortcutStep^[50] (9*B r2 t-1)=shortcutStep^[56] (9*A r2 t-1) :=by
  rw [show (9*B r2 t-1)=(114785+5976745079881894723584*t) by simp only [A,B,G,r2] <;> omega,show (9*A r2 t-1)=(7346303+382511685112441262309376*t) by simp only [A,B,G,r2] <;> omega]
  rw [lift 114785 5976745079881894723584 50 2333 5308416 t (by decide) (by decide +kernel),lift 7346303 382511685112441262309376 56 2333 5308416 t (by decide) (by decide +kernel),show shortcutSlope 50 114785=22876792454961 by decide +kernel,show shortcutSlope 56 7346303=22876792454961 by decide +kernel]
private theorem r2_ilo (t : ℕ) : shortcutStep^[55] (A r2 t)=shortcutStep^[19] (G r2 t) :=by
  rw [show (A r2 t)=(816256+42501298345826806923264*t) by simp only [A,B,G,r2] <;> omega,show (G r2 t)=(1396+79869999842655731712*t) by simp only [A,B,G,r2] <;> omega]
  rw [lift 816256 42501298345826806923264 55 20 1179648 t (by decide) (by decide +kernel),lift 1396 79869999842655731712 19 20 152339935002624 t (by decide) (by decide +kernel),show shortcutSlope 55 816256=847288609443 by decide +kernel,show shortcutSlope 19 1396=6561 by decide +kernel]
private theorem r2_iup (t : ℕ) : shortcutStep^[72] (9*A r2 t-1)=shortcutStep^[36] (9*G r2 t-1) :=by
  rw [show (9*A r2 t-1)=(7346303+382511685112441262309376*t) by simp only [A,B,G,r2] <;> omega,show (9*G r2 t-1)=(12563+718829998583901585408*t) by simp only [A,B,G,r2] <;> omega]
  rw [lift 7346303 382511685112441262309376 72 26 81 t (by decide) (by decide +kernel),lift 12563 718829998583901585408 36 26 10460353203 t (by decide) (by decide +kernel),show shortcutSlope 72 7346303=16677181699666569 by decide +kernel,show shortcutSlope 36 12563=129140163 by decide +kernel]
private theorem r2_valid : Valid r2 :=by
  constructor
  · decide
  · decide
  · intro t;dsimp [B,r2];exact Or.inr (Or.inr (by omega))
  · intro t;dsimp [G,A,B,r2];exact ⟨by omega,Or.inl (by omega),by omega,by omega⟩
  · intro P hp t;exact across hp _ _ _ _ 0 6 50 56 (r2_lo t) (r2_up t)
  · intro P hp t paid;exact across hp _ _ _ _ 55 19 72 36 (r2_ilo t) (r2_iup t) paid
  · exact forever 12754 73 (by decide +kernel) (by decide +kernel)
  · exact forever 816256 79 (by decide +kernel) (by decide +kernel)

def book :=[r0,r1,r2]
theorem valid {r : Ticket} (mem : r∈book) : Valid r :=by
  simp [book] at mem
  rcases mem with rfl|rfl|rfl
  · exact r0_valid
  · exact r1_valid
  · exact r2_valid
theorem hit {r : Ticket} (v : Valid r) {c : ℕ} (ok : Test r c=true) : ∃ t,c=A r t :=by
  have addr : c%(64*r.bs)=64*r.b0 :=of_decide_eq_true ok
  refine ⟨c/(64*r.bs),?_⟩
  unfold A B
  rw [Nat.mul_add]
  have e:=Nat.mod_add_div c (64*r.bs)
  rw [addr] at e
  simpa [Nat.mul_assoc] using e.symm
theorem owner {r : Ticket} (v : Valid r) {c : ℕ} (ok : Caller r c=true) : ∃ t,c=B r t :=by
  have addr : c%r.bs=r.b0 :=of_decide_eq_true ok
  refine ⟨c/r.bs,?_⟩
  have e:=Nat.mod_add_div c r.bs
  simpa [B,addr] using e.symm

theorem paid {r : Ticket} (vr : Valid r) (t : ℕ) : Test r (A r t)=true :=by
  apply decide_eq_true
  unfold A B
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left vr.width (by decide))

#print axioms valid
end CollatzConjecture.WalletScaledReceipts
