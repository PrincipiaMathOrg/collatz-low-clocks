import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

/- The last step into the thin 43 target.  Each row uses a common
   parameter for the target index and its actual companion-six supplier.
   This is only a necessary condition for Shield. -/
namespace CollatzConjecture.Thin43Shield
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4096

def target (x : ℕ) := 4278610 + 4718592*x

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def rows : List Row :=
  [⟨826,19683,144512434,3439853568⟩,
   ⟨12823402,129140163,227714482,2293235712⟩,
   ⟨4567388,4782969,6569621938,6879707136⟩,
   ⟨27360861,43046721,2186400178,3439853568⟩,
   ⟨3746403,4782969,12124658098,15479341056⟩,
   ⟨4375148,14348907,2796937138,9172942848⟩,
   ⟨9495274,14348907,122919967666,185752092672⟩,
   ⟨4712305,14348907,61002603442,185752092672⟩,
   ⟨1209868,4782969,7831108018,30958682112⟩,
   ⟨3991324,4782969,51669228466,61917364224⟩,
   ⟨280681,531441,49052718514,92876046336⟩,
   ⟨6838069,14348907,88521431986,185752092672⟩]

private theorem entryPhase (x : ℕ) : target x % 4718592 = 4278610 := by
  simpa only [target,Nat.add_mul_mod_self_left] using
    (Nat.mod_eq_of_lt (by decide : 4278610 < 4718592))

private theorem entryDirect {z : ℕ} (hit : Row314RepriceLower.DirectImages z) :
    z % 4718592 ≠ 4278610 := by
  cases hit <;> apply avoids_at <;> decide +kernel

private theorem entryInteriorTable {f rs} (reg : Row314ConditionalInterior.Registered f rs) :
    (rs.all fun r => decide
      (Avoids r.gate.form.constant r.gate.form.slope 4718592 4278610)) = true := by
  cases reg <;> decide +kernel

private theorem entryInterior {y z : ℕ} (step : Row314ConditionalInterior.Transition y z) :
    z % 4718592 ≠ 4278610 := by
  obtain ⟨_,f,rs,reg,r,mem,t,_,eq⟩ := step
  rw [eq]
  exact avoids_at (of_decide_eq_true (List.all_eq_true.mp (entryInteriorTable reg) r mem)) t

-- u is the first supplier parameter, k is its stride.  The factorisation
-- with coprime residual slopes ensures that no target indices are skipped.
private def entryU (g : Form) (r : Row) := (target r.a - g.constant)/g.slope
private def entryK (g : Form) (r : Row) := 4718592/(g.slope/r.b)

private def entryGood (f g : Form) (r : Row) : Prop :=
  r.a < r.b ∧ 0 < g.slope ∧ 0 < g.slope/r.b ∧
  (g.slope/r.b)*r.b = g.slope ∧ (g.slope/r.b)*entryK g r = 4718592 ∧
  Nat.Coprime r.b (entryK g r) ∧ target r.a = value g (entryU g r) ∧
  value f (entryU g r) = r.c ∧ f.slope*entryK g r = r.d

private instance entryDecide (f g : Form) (r : Row) : Decidable (entryGood f g r) := by
  unfold entryGood
  infer_instance

private theorem entryDiff {g : Form} {m b k i j t u : ℕ}
    (pos : 0 < m) (first : m*b = g.slope) (second : m*k = 4718592)
    (cop : Nat.Coprime b k) (left : target i = value g t) (right : target j = value g u) :
    b ∣ i-j := by
  apply cop.dvd_of_dvd_mul_left
  refine ⟨t-u,?_⟩
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [← Nat.mul_assoc m k,← Nat.mul_assoc m b,second,first,Nat.mul_sub,Nat.mul_sub]
  unfold target value at left right
  omega

private theorem entryRecover {f g : Form} {r : Row} {x t : ℕ}
    (ok : entryGood f g r) (eq : target x = value g t) :
    ∃ v : ℕ, x = r.a+r.b*v ∧ value f t = r.c+r.d*v := by
  obtain ⟨small,pg,pos,first,second,cop,base,initial,inc⟩ := ok
  have le : r.a ≤ x := by
    by_contra! bad
    have large := Nat.le_of_dvd (by omega : 0 < r.a-x)
      (entryDiff pos first second cop base eq)
    omega
  obtain ⟨v,hv⟩ := entryDiff pos first second cop eq base
  have splitX : x = r.a+r.b*v := by omega
  have step : 4718592*r.b = g.slope*entryK g r := by
    calc
      _ = ((g.slope/r.b)*entryK g r)*r.b := by rw [second]
      _ = ((g.slope/r.b)*r.b)*entryK g r := by ac_rfl
      _ = _ := by rw [first]
  have same : value g t = value g (entryU g r + entryK g r*v) := by
    calc
      _ = target x := eq.symm
      _ = target r.a + (4718592*r.b)*v := by rw [splitX]; unfold target; ring
      _ = value g (entryU g r) + (g.slope*entryK g r)*v := by rw [base,step]
      _ = _ := by unfold value; ring
  unfold value at same
  have splitT : t = entryU g r + entryK g r*v :=
    Nat.eq_of_mul_eq_mul_left pg (Nat.add_left_cancel same)
  refine ⟨v,splitX,?_⟩
  rw [splitT,← initial,← inc]
  unfold value
  ring

private def entryCheck (f g : Form) : Bool :=
  if Avoids g.constant g.slope 4718592 4278610 then true
  else rows.any fun r => decide (entryGood f g r)

private theorem entryBooks {f : Form} {gs : List Gate} (reg : Row314CarrySix.Book f gs) :
    (gs.all fun g => entryCheck f g.form) = true := by
  cases reg <;> decide +kernel

private theorem entryCarry {x y : ℕ} (hit : Row314CarrySix.Edge y (target x)) :
    ∃ r ∈ rows, ∃ v : ℕ, x = r.a+r.b*v ∧ y = r.c+r.d*v := by
  obtain ⟨f,gs,reg,g,mem,t,hy,eq⟩ := hit
  have ok := List.all_eq_true.mp (entryBooks reg) g mem
  by_cases off : Avoids g.form.constant g.form.slope 4718592 4278610
  · have phase := entryPhase x
    rw [eq] at phase
    exact (avoids_at off t phase).elim
  · rw [entryCheck,if_neg off] at ok
    obtain ⟨r,hr,cert⟩ := List.any_eq_true.mp ok
    rw [hy]
    exact ⟨r,hr,entryRecover (of_decide_eq_true cert) eq⟩

theorem entrance {x : ℕ} (h : Shield (target x)) :
    ∃ y, CheapSix y ∧ ∃ r ∈ rows, ∃ v : ℕ, x = r.a+r.b*v ∧ y = r.c+r.d*v := by
  generalize eq : target x = z at h
  have phase : z % 4718592 = 4278610 := by rw [← eq]; exact entryPhase x
  cases h with
  | seed _ seed =>
    rcases seed with direct | ⟨y,cheap,edge⟩
    · exact (entryDirect direct phase).elim
    · rw [← eq] at edge
      exact ⟨y,cheap,entryCarry edge⟩
  | next _ step => exact (entryInterior step phase).elim

#print axioms entrance
end CollatzConjecture.Thin43Shield

namespace CollatzConjecture.Thin43Shield
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 60000
set_option maxHeartbeats 200000000

-- Bitset rejection is sound because every row has a constant residue.
private def lane (z : ℕ) : Bool := Nat.testBit 3265467951099181233361443354575872 (z/512)

private theorem slots : (rows.all fun r => decide
    (r.d % 65536 = 0 ∧ lane (r.c % 65536) = true)) = true := by
  decide +kernel

private def matchesPair (r : Row) (f : Form) : Prop :=
  r.a = 27360861 ∧ r.b = 43046721 ∧ r.c = 2186400178 ∧ r.d = 3439853568 ∧
  ((f.constant = 247562621362 ∧ f.slope = 231928233984) ∨
   (f.constant = 64462377394 ∧ f.slope = 38654705664))

private instance matchesDec (r : Row) (f : Form) : Decidable (matchesPair r f) := by
  unfold matchesPair
  infer_instance

private def supplierCheck (f : Form) : Bool :=
  if f.slope % 65536 = 0 ∧ lane (f.constant % 65536) = false then true
  else rows.all fun r => decide
    (Avoids f.constant f.slope r.d (r.c % r.d) ∨ matchesPair r f)

private theorem flat {s : ℕ} (h : s % 65536 = 0) (a t : ℕ) :
    (a+s*t) % 65536 = a % 65536 := by
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h
  rw [hk,Nat.mul_assoc,Nat.add_mul_mod_self_left]

private theorem supplier {r : Row} {v : ℕ} {f : Form}
    (mem : r ∈ rows) (ok : supplierCheck f = true)
    (t : ℕ) (eq : r.c+r.d*v = value f t) : matchesPair r f := by
  unfold supplierCheck at ok
  split at ok
  · rename_i h
    obtain ⟨stay,bits⟩ := of_decide_eq_true (List.all_eq_true.mp slots r mem)
    have same := congrArg (fun z => z % 65536) eq
    change (r.c+r.d*v) % 65536 = (f.constant+f.slope*t) % 65536 at same
    rw [flat stay,flat h.1] at same
    rw [same,h.2] at bits
    contradiction
  · rcases of_decide_eq_true (List.all_eq_true.mp ok r mem) with miss | good
    · exfalso
      apply avoids_at miss t
      change value f t % r.d = r.c % r.d
      rw [← eq,Nat.add_mul_mod_self_left]
    · exact good

private theorem donorCheck {rs : List Row314FootOne.Ticket}
    (reg : Row314TwoFamilyIndependentOne.Used rs) :
    (rs.all fun k => supplierCheck k.gate.form) = true := by
  cases reg <;> decide +kernel

private theorem gateCheck {f : Form} {gs : List Gate} (reg : Row314CarrySix.Book f gs) :
    (gs.all fun g => supplierCheck g.form) = true := by
  cases reg <;> decide +kernel

private theorem imageCheck {y v : ℕ} {r : Row} (mem : r ∈ rows)
    (eq : r.c+r.d*v = y) (hit : Row314TwoFamilyLower.SixImages y) :
    ∃ f t, matchesPair r f ∧ r.c+r.d*v = value f t := by
  cases hit with
  | ray0 t _ => exact ⟨⟨123919282,63700992⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray1 t _ => exact ⟨⟨146867122,75497472⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray2 t _ => exact ⟨⟨363106738,339738624⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray3 t _ => exact ⟨⟨610846642,362797056⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray4 t _ => exact ⟨⟨1601921458,1207959552⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray5 t _ => exact ⟨⟨2316852658,1811939328⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray6 t _ => exact ⟨⟨3604323250,2717908992⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray7 t _ => exact ⟨⟨3672876466,2717908992⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray8 t _ => exact ⟨⟨4593941938,3623878656⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray9 t _ => exact ⟨⟨6107508658,3057647616⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray10 t _ => exact ⟨⟨6436764082,4831838208⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray11 t _ => exact ⟨⟨7422300082,5804752896⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray12 t _ => exact ⟨⟨10042519474,6879707136⟩,t,supplier mem (by decide +kernel) t eq,eq⟩
  | ray13 t _ => exact ⟨⟨14119604146,9663676416⟩,t,supplier mem (by decide +kernel) t eq,eq⟩

private theorem recover {r : Row} {v : ℕ} (mem : r ∈ rows) (hit : CheapSix (r.c+r.d*v)) :
    ∃ f t, matchesPair r f ∧ r.c+r.d*v = value f t := by
  rcases hit with ⟨_,rs,reg,k,hk,t,eq⟩ | ⟨_,_,f,gs,reg,g,hg,t,_,eq⟩ | direct
  · exact ⟨k.gate.form,t,supplier mem (List.all_eq_true.mp (donorCheck reg) k hk) t eq,eq⟩
  · exact ⟨g.form,t,supplier mem (List.all_eq_true.mp (gateCheck reg) g hg) t eq,eq⟩
  · exact imageCheck mem rfl direct

private theorem shared {b d j k i l : ℕ} (cop : Nat.Coprime d b)
    (h : b*j+d*l = b*k+d*i) : d ∣ j-k := by
  apply cop.dvd_of_dvd_mul_left
  exact ⟨i-l,by rw [Nat.mul_sub,Nat.mul_sub]; omega⟩

private theorem parameter {b d j k i l : ℕ} (cop : Nat.Coprime d b)
    (sm : k < d) (h : b*j+d*l = b*k+d*i) : ∃ n, j = k+d*n := by
  by_cases le : k ≤ j
  · obtain ⟨n,hn⟩ := shared cop h
    exact ⟨n,by omega⟩
  · have bound := Nat.le_of_dvd (by omega : 0 < k-j) (shared cop h.symm)
    omega

/-- Only two progressions survive both stages of the supplier test. -/
theorem necessary {x : ℕ} (hit : Shield (target x)) :
    x % 705277476864 = 473283011535 ∨ x % 352638738432 = 300235193115 := by
  obtain ⟨y,cheap,r,mem,v,hx,hy⟩ := entrance hit
  rw [hy] at cheap
  obtain ⟨f,t,⟨ha,hb,hc,hd,pair⟩,eq⟩ := recover mem cheap
  rw [ha,hb] at hx
  unfold value at eq
  rw [hc,hd] at eq
  rcases pair with ⟨h,s⟩ | ⟨h,s⟩
  · rw [h,s] at eq
    have step : 243*v+16384*162 = 243*10994+16384*t := by omega
    obtain ⟨n,hn⟩ := parameter (by decide +kernel) (by decide) step
    left
    rw [hx,hn,show 27360861+43046721*(10994+16384*n) =
      473283011535+705277476864*n by ring,Nat.add_mul_mod_self_left] <;> decide +kernel
  · rw [h,s] at eq
    have step : 729*v+8192*619 = 729*6974+8192*t := by omega
    obtain ⟨n,hn⟩ := parameter (by decide +kernel) (by decide) step
    right
    rw [hx,hn,show 27360861+43046721*(6974+8192*n) =
      300235193115+352638738432*n by ring,Nat.add_mul_mod_self_left] <;> decide +kernel

#print axioms necessary
end CollatzConjecture.Thin43Shield

namespace CollatzConjecture.Thin43Shield
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentOne (SixDonor)
open Row314IndependentOwnOne (replace729_49 replace2187_1460)
open Row314FootRank (b729_629)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- The same physical parameter u supplies the legacy seed and the new edge. -/
private theorem via629 {x u : ℕ}
    (endpoint : target x = 369564657490 + 198359290368*u)
    (funded : SixDonor (6258610 + 3359232*u)) :
    Shield (target x) := by
  have legacy : Row314RebookCompSix.LegacyH1 (target x) := by
    refine ⟨?_,b729_629,.of729_629,?_,b729_629[25]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    · unfold target
      omega
    · decide +kernel
    · change target x % 198359290368 = 369564657490 % 198359290368
      rw [endpoint,Nat.add_mul_mod_self_left]
  have old : Row314RebookedFootprints.Shield (target x) := .seed (Or.inl legacy)
  have edge : Row314CarrySix.Edge (6258610 + 3359232*u) (target x) := by
    exact ⟨⟨6258610,3359232⟩,b729_629,.b729_629,b729_629[25]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),u,rfl,endpoint⟩
  exact Row314CarrySixShield.Shield.seed old
    (Or.inr ⟨6258610 + 3359232*u,Or.inl funded,edge⟩)

/-- Ticket 2 of the 729/49 book, with parameter 162 + 243 n. -/
theorem shield_first (n : ℕ) :
    Shield (target (473283011535 + 705277476864*n)) := by
  apply via629 (u := 11258505 + 16777216*n)
  · unfold target
    ring
  refine ⟨?_,replace729_49,.breplace729_49,replace729_49[2]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),162 + 243*n,?_⟩
  · omega
  · change 6258610 + 3359232*(11258505 + 16777216*n) =
      247562621362 + 231928233984*(162 + 243*n)
    ring

/-- Ticket 12 of the 2187/1460 book, with parameter 619 + 729 n. -/
theorem shield_second (n : ℕ) :
    Shield (target (300235193115 + 352638738432*n)) := by
  apply via629 (u := 7142025 + 8388608*n)
  · unfold target
    ring
  refine ⟨?_,replace2187_1460,.breplace2187_1460,replace2187_1460[12]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),619 + 729*n,?_⟩
  · omega
  · change 6258610 + 3359232*(7142025 + 8388608*n) =
      64462377394 + 38654705664*(619 + 729*n)
    ring

theorem shield_of_class {x : ℕ}
    (hit : x % 705277476864 = 473283011535 ∨ x % 352638738432 = 300235193115) :
    Shield (target x) := by
  rcases hit with h | h
  · have decomp := Nat.mod_add_div x 705277476864
    rw [h] at decomp
    rw [← decomp]
    exact shield_first (x/705277476864)
  · have decomp := Nat.mod_add_div x 352638738432
    rw [h] at decomp
    rw [← decomp]
    exact shield_second (x/352638738432)

#print axioms shield_first
#print axioms shield_second
#print axioms shield_of_class

/-- Exact classification for the entire z ≡ 1857 mod 2048 prefix. -/
theorem shield_iff (x : ℕ) :
    Shield (target x) ↔
      x % 705277476864 = 473283011535 ∨ x % 352638738432 = 300235193115 :=
  ⟨necessary,shield_of_class⟩

theorem low_bits {x : ℕ} (hit : Shield (target x)) : x % 4 = 3 := by
  rcases necessary hit with h | h
  · have eq := Nat.mod_add_div x 705277476864
    rw [h] at eq
    omega
  · have eq := Nat.mod_add_div x 352638738432
    rw [h] at eq
    omega

/-- The assignment index x=623094553+2^32*t always ends in 01. -/
theorem thin_no_shield (t : ℕ) :
    ¬ Shield (2940128977307986 + 20266198323167232*t) := by
  rw [show 2940128977307986 + 20266198323167232*t =
    target (623094553+4294967296*t) by unfold target; ring]
  intro hit
  have bad := low_bits hit
  omega

#print axioms thin_no_shield
#print axioms shield_iff
end CollatzConjecture.Thin43Shield
