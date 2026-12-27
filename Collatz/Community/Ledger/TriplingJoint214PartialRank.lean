import Collatz.Community.Ledger.TriplingProfile214Root
import Collatz.Community.Ledger.TriplingJoint224225Seven

/-! Conditional joint reduction at the original parent. The gate checker and the
6,042-row certificate are due to Anton's team. Christian Kudeba independently
audited that certificate at its original rank. Here the actual two words select
rows whose gates avoid the two additional Seven marks. -/

namespace CollatzConjecture.TriplingJoint214PartialRank
open TriplingProfile214 TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private child from Collatz.Community.Ledger.TriplingProfile214Core

set_option maxHeartbeats 1800000

structure Row where
  tier : ℕ
  a : ℕ
  s : ℕ
  left : ℕ
  right : ℕ

def atRow : Cert → ℕ → ℕ → ℕ → Row
  | .leaf l w v, a, s, _ => ⟨l,a,s,w,v⟩
  | .two x y, a, s, k => if k/s%2=0 then atRow x a (2*s) k else atRow y (a+s) (2*s) k
  | .three x y z, a, s, k => if k/s%3=0 then atRow x a (3*s) k
      else if k/s%3=1 then atRow y (a+s) (3*s) k else atRow z (a+2*s) (3*s) k

theorem atRow_spec : ∀ (c : Cert) (a s k : ℕ), 0<s → k%s=a →
    0<(atRow c a s k).s ∧ k%(atRow c a s k).s=(atRow c a s k).a ∧
    (atRow c a s k).tier = tierAt c s k
  | .leaf .., _, _, _, hs, hk => ⟨hs,hk,rfl⟩
  | .two x y, a, s, k, hs, hk => by
    have hc := child (p:=2) hk
    simp only [atRow,tierAt]
    split_ifs with h
    · exact atRow_spec x a (2*s) k (by omega) (by rw [hc,h]; simp)
    · have h1 : k/s%2=1 := by omega
      exact atRow_spec y (a+s) (2*s) k (by omega) (by rw [hc,h1]; ring)
  | .three x y z, a, s, k, hs, hk => by
    have hc := child (p:=3) hk
    simp only [atRow,tierAt]
    split_ifs with h j
    · exact atRow_spec x a (3*s) k (by omega) (by rw [hc,h]; simp)
    · exact atRow_spec y (a+s) (3*s) k (by omega) (by rw [hc,j]; ring)
    · have h2 : k/s%3=2 := by omega
      exact atRow_spec z (a+2*s) (3*s) k (by omega) (by rw [hc,h2]; ring)

def row (k : ℕ) : Row := atRow root 0 1 k

def six (n : ℕ) : Bool := n%144==46 || n%576==568 || n%144==91 ||
  n%288==118 || n%288==82 || n%576==460

private theorem mod_free (n : ℕ) : TriplingJoint224225Seven.Free (n%576) ↔ TriplingJoint224225Seven.Free n := by
  have hd : TriplingJoint224225Seven.marks.all (fun c => decide (c.1 ∣ 576)) = true := by decide +kernel
  have hm (c) (hc : c∈TriplingJoint224225Seven.marks) : (n%576)%c.1=n%c.1 :=
    Nat.mod_mod_of_dvd _ (of_decide_eq_true (List.all_eq_true.mp hd c hc))
  constructor
  · intro h c hc; rw [← hm c hc]; exact h c hc
  · intro h c hc; rw [hm c hc]; exact h c hc

private theorem mod_six (n : ℕ) : six (n%576)=six n := by
  simp [six,Nat.mod_mod_of_dvd n (by decide : 144∣576),Nat.mod_mod_of_dvd n (by decide : 288∣576)]

theorem free_iff_six_or_F {n : ℕ} (hn : n%9=1) : TriplingJoint224225Seven.Free n ↔ six n=true ∨ n%144=10 := by
  have chk : ∀ i : Fin 576, i.val%9=1 → (TriplingJoint224225Seven.Free i.val ↔ six i.val=true ∨ i.val%144=10) := by decide +kernel
  have hh := chk ⟨n%576,Nat.mod_lt _ (by decide)⟩ (by simpa [Nat.mod_mod_of_dvd n (by decide : 9∣576)] using hn)
  simpa [mod_free,mod_six,Nat.mod_mod_of_dvd n (by decide : 144∣576)] using hh

theorem six_not_F {n : ℕ} (h : six n=true) : n%144≠10 := by
  have chk : ∀ i : Fin 576, six i.val=true → i.val%144≠10 := by decide +kernel
  have hh := chk ⟨n%576,Nat.mod_lt _ (by decide)⟩ (by simpa [mod_six] using h)
  simpa [Nat.mod_mod_of_dvd n (by decide : 144∣576)] using hh

private theorem allowed_six {n : ℕ} (h : inU n=true) (h1 : n%288≠244) (h2 : n%288≠28) : six n=true := by
  simp only [inU,Bool.or_eq_true,beq_iff_eq] at h
  simp only [six,Bool.or_eq_true,beq_iff_eq]
  tauto

def tight (q : Row) (g : Form) : Bool :=
  gateOK root q.tier (10+144*(q.a+q.s)) (144*q.s) g &&
    TriplingIntervalChargedExcept.avoids g 288 244 && TriplingIntervalChargedExcept.avoids g 288 28

def eligible (q : Row) : Bool :=
  decide (0<q.tier ∧ q.tier≤7) &&
  match follow (tight q) (5+72*(q.a+q.s),72*q.s) (unpack 64 (look q.left)),
        follow (tight q) (101+1458*(q.a+q.s),1458*q.s) (unpack 64 (look q.right)) with
  | some x, some y => decide (x=y)
  | _,_ => false

def baseOK (q : Row) : Bool := toOne 400 (5+72*q.a) && toOne 400 (101+1458*q.a)

def rank (n : ℕ) : ℕ :=
  if TriplingJoint224225Seven.Free n then
    if n%144=10 ∧ eligible (row (n/144))=true then K^(row (n/144)).tier*n else n
  else K^7*TriplingJoint224225Seven.rank n

private theorem kp : 0<K := by decide
private theorem k1 : 1≤K := by decide

private theorem bounds {q : Row} (h : eligible q=true) : 0<q.tier ∧ q.tier≤7 :=
  by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1

private theorem F_free {n : ℕ} (hf : n%144=10) : TriplingJoint224225Seven.Free n := by
  have hn : n%9=1 := by omega
  exact (free_iff_six_or_F hn).mpr (Or.inr hf)

theorem raw_six {n : ℕ} (adm : n%9=1) (h : six n=true) : rank n=n := by
  rw [rank,if_pos ((free_iff_six_or_F adm).mpr (Or.inl h)),if_neg (by simp [six_not_F h])]

theorem raw_open_F {n : ℕ} (hf : n%144=10) (h : eligible (row (n/144))=false) : rank n=n := by
  simp [rank,F_free hf,h]

theorem price_closed_F {n : ℕ} (hf : n%144=10) (h : eligible (row (n/144))=true) :
    rank n=K^(row (n/144)).tier*n := by simp [rank,F_free hf,hf,h]

theorem ceiling (n : ℕ) : rank n ≤ K^7*TriplingJoint224225Seven.rank n := by
  by_cases f : TriplingJoint224225Seven.Free n
  · have old : TriplingJoint224225Seven.rank n=n := TriplingChargedClassRank.rank_free f
    rw [rank,if_pos f,old]
    split_ifs with h
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right k1 (bounds h.2).2)
    · exact Nat.le_mul_of_pos_left _ (pow_pos kp _)
  · simp [rank,f]

theorem floor (n : ℕ) : TriplingJoint224225Seven.rank n ≤ rank n := by
  by_cases f : TriplingJoint224225Seven.Free n
  · have old : TriplingJoint224225Seven.rank n=n := TriplingChargedClassRank.rank_free f
    rw [rank,if_pos f,old]
    split_ifs
    · exact Nat.le_mul_of_pos_left _ (pow_pos kp _)
    · exact le_rfl
  · simp only [rank,if_neg f]; exact Nat.le_mul_of_pos_left _ (pow_pos kp _)

theorem below_charged {P : ℕ → Prop} {b : ℕ} (f : ¬TriplingJoint224225Seven.Free b)
    (h : TriplingAgreementBelowWith rank P b) : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P b := by
  intro c pc ac lt; apply h c pc ac
  have rb : rank b=K^7*TriplingJoint224225Seven.rank b := by simp [rank,f]
  rw [rb]; exact (ceiling c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (pow_pos kp _))

theorem below_six {P : ℕ → Prop} {b : ℕ} (ab : b%9=1) (fb : six b=true)
    (h : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P b) : TriplingAgreementBelowWith rank P b := by
  intro c pc ac lt; apply h c pc ac
  rw [raw_six ab fb] at lt
  have old : TriplingJoint224225Seven.rank b=b := TriplingChargedClassRank.rank_free ((free_iff_six_or_F ab).mpr (Or.inl fb))
  rw [old]
  exact (floor c).trans_lt lt

private theorem target_price {c B l : ℕ} (hc : c%144=10) (hb : B%144=10)
    (eb : eligible (row (B/144))=true) (tl : (row (B/144)).tier=l)
    (bd : c<K*B) (ord : (row (c/144)).tier<l ∨ ((row (c/144)).tier≤l ∧ c<B)) : rank c<rank B := by
  rw [price_closed_F hb eb,tl]
  have lp : 0<l := by rw [← tl]; exact (bounds eb).1
  by_cases ec : eligible (row (c/144))=true
  · rw [price_closed_F hc ec]
    rcases ord with ord | ⟨ord,cb⟩
    · have pw := Nat.pow_le_pow_right k1 (Nat.succ_le_of_lt ord)
      rw [pow_succ] at pw
      have hb' := Nat.mul_lt_mul_of_pos_left bd (pow_pos kp (row (c/144)).tier)
      exact hb'.trans_le (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ pw)
    · exact (Nat.mul_lt_mul_of_pos_left cb (pow_pos kp _)).trans_le
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right k1 ord))
  · rw [raw_open_F hc (Bool.eq_false_iff.mpr ec)]
    exact bd.trans_le (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right k1 (show 1≤l by omega)))

private theorem tight_sound {P : ℕ → Prop} (q : Row) (t B : ℕ) (hB : B=10+144*(q.a+q.s)+144*q.s*t)
    (rq : row (B/144)=q) (e : eligible q=true) (below : TriplingAgreementBelowWith rank P B)
    (x : Form) (pos : 0<value x t) (adm : value x t%9=1) (ok : tight q x=true) : Q P (value x t) := by
  have form : B=10+144*(q.a+q.s+q.s*t) := by rw [hB]; ring
  have hF : B%144=10 := by rw [form]; omega
  have eB : eligible (row (B/144))=true := by rw [rq]; exact e
  simp only [tight,Bool.and_eq_true] at ok
  obtain ⟨⟨ok,avoid1⟩,avoid2⟩ := ok
  have no1 := TriplingIntervalChargedExcept.avoids_sound avoid1 t
  have no2 := TriplingIntervalChargedExcept.avoids_sound avoid2 t
  obtain ⟨a,s⟩ := x
  simp only [gateOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨res,ka⟩,ks⟩,f⟩ := ok
  change 0<a+s*t at pos
  change (a+s*t)%9=1 at adm
  apply below (a+s*t) pos adm
  have bd : a+s*t<K*B := by
    have scaled := Nat.mul_le_mul_right t ks
    rw [hB]; nlinarith
  by_cases hg : (a+s*t)%144=10
  · apply target_price hg hF eB (congrArg Row.tier rq) bd
    have rs := (atRow_spec root 0 1 ((a+s*t)/144) (by decide) (Nat.mod_one _)).2.2
    rw [show (row ((a+s*t)/144)).tier=tierAt root 1 ((a+s*t)/144) from rs]
    unfold fOK at f
    cases hj : firstF a s with
    | none => exact absurd hg (firstF_none hj t)
    | some j =>
      rw [hj] at f
      have hjm : (a+s*j)%144=10 := by have h := List.find?_some hj; simpa using h
      have le := maxTier_sound root 0 1 ((a+s*j)/144) (s/Nat.gcd s 144) ((a+s*t)/144)
        (Nat.mod_one _) (coset hjm hg)
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at f
      rcases f with f | ⟨⟨f1,f2⟩,f3⟩
      · exact Or.inl (le.trans_lt f)
      · refine Or.inr ⟨le.trans f1,?_⟩
        have mult := Nat.mul_le_mul_right t f3
        omega
  · have inU' : inU (a+s*t)=true := by simpa [inUF,hg] using resOK_sound res t
    rw [raw_six adm (allowed_six inU' no1 no2),price_closed_F hF eB,rq]
    exact bd.trans_le (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right k1 (show 1≤q.tier from (bounds e).1)))

/-- The uncharged part of the 214 row is conditional only on Below at its own B. -/
theorem tail_agreement {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {k : ℕ}
    (e : eligible (row k)=true) (active : (row k).a<k)
    (below : TriplingAgreementBelowWith rank P (10+144*k)) : Q P (10+144*k) := by
  let q := row k
  have e' : eligible q=true := e
  obtain ⟨hs,hk,_⟩ := atRow_spec root 0 1 k (by decide) (Nat.mod_one _)
  change 0<q.s at hs
  change k%q.s=q.a at hk
  have ek : k=q.a+q.s*(k/q.s) := by have hh := Nat.div_add_mod k q.s; rw [hk] at hh; omega
  let t := k/q.s-1
  have qpos : 0<k/q.s := by
    rcases Nat.eq_zero_or_pos (k/q.s) with zero | pos
    · rw [zero,Nat.mul_zero,Nat.add_zero] at ek
      have act : q.a<k := active
      exact False.elim ((Nat.ne_of_lt act) ek.symm)
    · exact pos
  have kt : k=q.a+q.s+q.s*t := by
    have h : k/q.s=t+1 := by simp only [t]; omega
    calc k = q.a+q.s*(k/q.s) := ek
         _ = _ := by rw [h]; ring
  have rb : row ((10+144*k)/144)=q := by rw [show (10+144*k)/144=k by omega]
  have hb : 10+144*k=10+144*(q.a+q.s)+144*q.s*t := by rw [kt]; ring
  have paid := tight_sound (P:=P) q t (10+144*k) hb rb e' below
  simp only [eligible,Bool.and_eq_true] at e'
  have w := e'.2
  rw [target_iff hp]
  split at w
  · rename_i x y hx hy
    have xy : x=y := of_decide_eq_true w
    have lx := walk_label hp paid _ _ _ hx
    have ly := walk_label hp paid _ _ _ hy
    have lu : value (5+72*(q.a+q.s),72*q.s) t=5+72*k := by simp only [value]; rw [kt]; ring
    have lv : value (101+1458*(q.a+q.s),1458*q.s) t=101+1458*k := by simp only [value]; rw [kt]; ring
    rw [lu] at lx; rw [lv,← xy] at ly; exact lx.trans ly.symm
  · simp at w

theorem base_agreement {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {k : ℕ}
    (h : k=(row k).a) (b : baseOK (row k)=true) : Q P (10+144*k) := by
  rw [target_iff hp]
  simp only [baseOK,Bool.and_eq_true] at b
  have x := (toOne_sound hp _ _ b.1).trans (toOne_sound hp _ _ b.2).symm
  rw [← h] at x
  exact x

def outstanding (k : ℕ) : Prop :=
  (k=(row k).a ∧ baseOK (row k)=false) ∨ ((row k).a<k ∧ eligible (row k)=false)

/-- The surviving callbacks use the same outer Below and the actual revised rank. -/
def Remaining (P : ℕ → Prop) : Prop :=
  (∀ b, 0<b → b%9=1 → six b=true → TriplingAgreementBelowWith rank P b → Q P b) ∧
  (∀ k, outstanding k → TriplingAgreementBelowWith rank P (10+144*k) → Q P (10+144*k))

theorem charged_step {P : ℕ → Prop} (cert : TriplingJoint224225Seven.Certified) (hp : ∀ n,P n↔P (shortcutStep n))
    {b : ℕ} (pb : 0<b) (f : ¬TriplingJoint224225Seven.Free b) (below : TriplingAgreementBelowWith rank P b) : Q P b := by
  obtain ⟨tree,ok⟩ := cert
  exact TriplingLowClockRank.charged hp pb (TriplingChargedClassRank.rank_charged f).ge
    (fun _ pos fee => TriplingChargedClassRank.interval_of ok hp (TriplingChargedClassRank.prices TriplingJoint224225Seven.marks)
      (below_charged f below) pos fee)

theorem agreement {P : ℕ → Prop} (cert : TriplingJoint224225Seven.Certified) (hp : ∀ n,P n↔P (shortcutStep n))
    (rem : Remaining P) {b : ℕ} (pb : 0<b) (adm : b%9=1) : Q P b := by
  refine TriplingLowClockRank.agreement_of_rank_step (V:=rank) ?_ pb adm
  intro B pB aB below
  by_cases f : TriplingJoint224225Seven.Free B
  · rcases (free_iff_six_or_F aB).mp f with h6 | hF
    · exact rem.1 _ pB aB h6 below
    · let k := B/144
      have hk : B=10+144*k := by have hh := Nat.div_add_mod B 144; simp only [k]; omega
      rw [hk] at below ⊢
      have ha : (row k).a≤k := by
        have eq : k%(row k).s=(row k).a := (atRow_spec root 0 1 k (by decide) (Nat.mod_one _)).2.1
        rw [← eq]; exact Nat.mod_le _ _
      rcases eq_or_lt_of_le ha with h | h
      · by_cases b : baseOK (row k)=true
        · exact base_agreement hp h.symm b
        · exact rem.2 k (Or.inl ⟨h.symm,Bool.eq_false_iff.mpr b⟩) below
      · by_cases e : eligible (row k)=true
        · exact tail_agreement hp e h below
        · exact rem.2 k (Or.inr ⟨h,Bool.eq_false_iff.mpr e⟩) below
  · exact charged_step cert hp pB f below

theorem collatz (cert : TriplingJoint224225Seven.Certified) (rem : Remaining ReachesOne) {n : ℕ} (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]; exact (shortcutReachesOne_step_iff x).symm
  exact collatz_of_shallow_weighted_tripling (fun b hb ab _ _ => agreement cert hp rem hb ab) n pos

#print axioms free_iff_six_or_F
#print axioms tail_agreement
#print axioms base_agreement
#print axioms below_six
#print axioms charged_step
#print axioms agreement
#print axioms collatz
end CollatzConjecture.TriplingJoint214PartialRank
