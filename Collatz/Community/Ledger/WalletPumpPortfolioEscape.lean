import Collatz.Community.Ledger.WalletPumpPortfolioBook
import Collatz.Community.Ledger.WalletPortAtlasFresh

namespace CollatzConjecture.WalletPortPumpMask
open WalletPortPumpSeries (Sheet checked line fits)
open WalletPumpedFresh (row distinct injective dyad binary Visible modulus addr)
open WalletCriticalSampleCheck (axis)
open WalletTernaryPorts (Cell)
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def centre (f:Sheet) (R:ℕ):ℤ :=
   (f.cell.m:ℤ)*f.cell.n+(f.cell.s:ℤ)*((R:ℤ)-f.cell.r)+f.rebate
theorem near {z f e R n q r} (ok:checked z f=true) (hit:line f e R n) (k:q≤e)
    (code:(3:ℤ)^q∣centre f r) (lt:r<3^q): R%3^q=r:=by
  obtain ⟨_,_,S,_,_,_⟩:=show _ from (by simpa only [checked,Bool.and_eq_true,decide_eq_true_eq] using ok)
  have eq:(3:ℤ)^e*((f.cell.m:ℤ)*n+f.rebate)=(2:ℤ)^e*centre f R:=by
    unfold line at hit;unfold centre;linear_combination hit
  have cop : IsCoprime ((3:ℤ)^e) (2^e):=((by decide:Nat.Coprime 3 2).isCoprime.pow_left.pow_right)
  have big: (3:ℤ)^e∣centre f R:=cop.dvd_of_dvd_mul_left ⟨_,eq.symm⟩
  have d: (3:ℤ)^q∣centre f R:=dvd_trans (pow_dvd_pow 3 k) big
  have both:=dvd_sub d code
  have mult:(3:ℤ)^q∣(2:ℤ)^f.bits*((R:ℤ)-r):=by
    convert both using 1
    unfold centre;rw [S];push_cast;ring
  have cop':IsCoprime ((3:ℤ)^q) (2^f.bits):=(by decide:Nat.Coprime 3 2).isCoprime.pow_left.pow_right
  have eqm: r ≡ R [MOD 3^q]:=Nat.modEq_iff_dvd.mpr (by exact_mod_cast cop'.dvd_of_dvd_mul_left mult)
  change r%3^q=R%3^q at eqm
  exact eqm.symm.trans (Nat.mod_eq_of_lt lt)

def chosen (b:Bool):Sheet := if b then WalletPortPumpBook.p10.f7 else WalletPortPumpBook.p2.f2
def exponent (b:Bool):ℕ:=if b then 21 else 18
def residue (b:Bool):ℕ:=if b then 2054917092 else 144072249
def ball (b:Bool):Cell:=⟨residue b,3^(exponent b),0,0,0,false⟩
def old (b:Bool):List Cell := WalletTernaryTables.book b ++
  WalletNestedAtlasTable.table (row b) ++ WalletPortAtlasTable.table (row b)

theorem chosen_ok (b:Bool): checked (row b) (chosen b)=true :=by
  cases b with
  | false=>exact WalletPortPumpBook.p2.f2_ok
  | true=>exact WalletPortPumpBook.p10.f7_ok
theorem centre_ok (b:Bool):(3:ℤ)^(exponent b)∣centre (chosen b) (residue b) :=by cases b <;> decide +kernel
theorem mask_ok (b:Bool):(old b).all (WalletPortAtlasFresh.separate (ball b))=true :=by cases b <;> decide +kernel
theorem other (b:Bool):modulus b∣(ball b).m ∧ residue b%modulus b≠addr b ∧
    729∣(ball b).m ∧ residue b%729≠WalletNestedFresh.addr b :=by cases b <;> decide +kernel
theorem paid_side {b e R n} (ln:line (chosen b) e R n) (length:exponent b≤e) :
    R%3^(exponent b)=residue b :=
  near (chosen_ok b) ln length (centre_ok b) (by cases b <;> decide +kernel)

theorem missed {b R} (phase:R%3^(exponent b)=residue b) (dy:R%256=0):
    ¬Visible (axis (row b) R) ∧ ¬WalletPumpedPhysical.location (row b) R ∧
    (∀m,¬WalletNestedSeed.Ball (row b) m R) ∧
    (∀c∈WalletNestedAtlasTable.table (row b),R%c.m≠c.r) ∧
    (∀c∈WalletPortAtlasTable.table (row b),R%c.m≠c.r):=by
  have rep:R=(ball b).r+(ball b).m*(R/(ball b).m):=by
    change R=residue b+3^(exponent b)*(R/3^(exponent b))
    rw [←phase,Nat.mod_add_div]
  have apart {c} (hit:c∈old b):R%c.m≠c.r:=
    WalletPortAtlasFresh.apart (List.all_eq_true.mp (mask_ok b) c hit) rep
  obtain ⟨p,a,q,h⟩:=other b
  change modulus b ∣ 3^(exponent b) at p
  change 729 ∣ 3^(exponent b) at q
  have split1 (c) (hit:c∈WalletTernaryTables.book b): c∈old b:=by simp [old,hit]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro (⟨s,t,eq,c,hit,yes⟩|⟨t,eq⟩|⟨z,c,hit,t,eq⟩)
    · have tag:=distinct eq
      have same:b=s:=by cases b <;> cases s <;> first | rfl | contradiction
      subst s;obtain rfl:=injective _ eq
      exact apart (split1 c hit) yes
    · have same:=distinct eq
      cases b <;> contradiction
    · have same:=distinct eq;subst z
      have h':c∈dyad b:=by cases b <;> exact hit
      exact binary dy h' t (injective _ eq)
  · intro ht
    have eq:R%modulus b=addr b:=by cases b <;> exact ht
    apply a;rw [←phase,Nat.mod_mod_of_dvd _ p,eq]
  · intro m ht
    apply h;rw [←phase,Nat.mod_mod_of_dvd _ q,WalletNestedFresh.phase ht]
  · intro c hit;exact apart (by simp [old,hit])
  · intro c hit;exact apart (by simp [old,hit])

#print axioms missed
#print axioms paid_side
end CollatzConjecture.WalletPortPumpMask

namespace CollatzConjecture.WalletPortPumpEscape
open WalletPortPumpMask (chosen exponent residue old chosen_ok paid_side missed)
open WalletPortPumpSeries (checked line fits)
open WalletChartNaturalPrice (D W)
open WalletCriticalSampleCheck (S axis)
open WalletPumpedFresh (row Visible)
open WalletPumpedContacts (clock value)
open WalletLadderWords (C up)
set_option maxRecDepth 30000
def gain (g:ℕ):ℕ:=max 7 g
def extra (g:ℕ):ℕ:=2*gain g+21
def stride (b:Bool) (g:ℕ):ℕ:=3^((chosen b).depth+extra g)
theorem powers (k:ℕ) : 2^k*2^(2*k+21)≤3^(2*k+21):=by
  have a : (2:ℕ)^k*4^k=8^k:=by rw [←mul_pow];rfl
  calc
    _=(2^k*4^k)*2^21:=by rw [pow_add,pow_mul];ring
    _=8^k*2^21:=by rw [a]
    _≤9^k*3^21:=Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)
    _=_:=by rw [pow_add,pow_mul];rfl
theorem accepts (b:Bool) (g:ℕ):fits (row b) (chosen b) (extra g) (gain g):=by
  have base:D*(chosen b).cell.s<W*S (row b)*(chosen b).cell.m:=by cases b <;> decide +kernel
  unfold fits
  calc
    _=D*(chosen b).cell.s*(2^(gain g)*2^(extra g)):=by ring
    _≤D*(chosen b).cell.s*3^(extra g):=Nat.mul_le_mul_left _ (powers _)
    _< _:=Nat.mul_lt_mul_of_pos_right base (by positivity)

theorem placement (b:Bool) (g h a:ℕ) :
    ∃v:ℕ,∀t:ℕ,let R:=256*(a+2^h*(v+stride b g*t))
      (∃n:ℤ,line (chosen b) (extra g) R n) ∧ R%3^(exponent b)=residue b ∧ R%256=0 :=by
  obtain ⟨r,hr,hit⟩:=WalletPortPumpAddresses.unique_class (chosen_ok b) (extra g)
  have cop:Nat.Coprime (2^(8+h)) (stride b g):=((by decide:Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨v,u,eq⟩:=WalletPumpedWords.progressions (2^(8+h)) (stride b g) (256*a) r
    (by positivity) (by unfold stride;positivity) cop
  refine ⟨v,fun t=>?_⟩
  let R:=256*(a+2^h*(v+stride b g*t))
  have form:R=r+stride b g*(u+2^(8+h)*t):=by
    rw [←eq];dsimp [R];rw [pow_add];ring
  change r<stride b g at hr
  have addr:R%stride b g=r:=by rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  obtain ⟨n,work⟩:=(hit R).mpr addr
  have le:exponent b≤extra g:=by cases b <;> simp [exponent,extra] <;> omega
  exact ⟨⟨n,work⟩,paid_side work le,Nat.mul_mod_right _ _⟩

theorem purchase (b:Bool) (g h a:ℕ) :
    ∃v:ℕ,∀t:ℕ,let R:=256*(a+2^h*(v+stride b g*t))
      (∃u:ℕ, 2^g*C u<W*axis (row b) R ∧
        shortcutStep^[20+((chosen b).seed.d+((chosen b).level+extra g)+(chosen b).seed.J)] (C u)=
          shortcutStep^[clock (row b)] (value (chosen b).seed.b (axis (row b) R)) ∧
        shortcutStep^[20+((chosen b).seed.d+((chosen b).level+extra g)+(chosen b).seed.J)] (up (C u))=
          shortcutStep^[clock (row b)] (value (!(chosen b).seed.b) (axis (row b) R))) ∧
      ¬Visible (axis (row b) R) ∧ ¬WalletPumpedPhysical.location (row b) R ∧
      (∀m,¬WalletNestedSeed.Ball (row b) m R) ∧
      (∀c∈WalletNestedAtlasTable.table (row b),R%c.m≠c.r) ∧
      (∀c∈WalletPortAtlasTable.table (row b),R%c.m≠c.r) :=by
  obtain ⟨v,H⟩:=placement b g h a
  refine ⟨v,fun t=>?_⟩
  obtain ⟨⟨n,ln⟩,phase,dy⟩:=H t
  have ok:=chosen_ok b
  have cut:=WalletPortPumpSeries.license ok ln
  have fee:=WalletPortPumpSeries.price ok (accepts b g)
  have work:WalletPortPumpWords.valid (row b) (chosen b).seed=true:=by
    simp only [checked,Bool.and_eq_true] at ok
    exact ok.1
  obtain ⟨u,_,price,left,right⟩:=WalletPortPumpPrice.all_members work cut fee (le_max_left _ _)
  exact ⟨⟨u,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le_max_right 7 g))).trans_lt price,left,right⟩,missed phase dy⟩

#print axioms purchase
end CollatzConjecture.WalletPortPumpEscape
