import Collatz.Community.Ledger.ThreeRiseCertificate

/-! Direct first-three-rise bound for every positive integral run triple
starting below 2^80. The complete finite computation is imported from
ThreeRiseCertificate; this file proves its coverage and soundness.
No published table or unproved computational premise is assumed. -/
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
namespace CollatzConjecture.ThreeRiseArithmetic
theorem peel_eq {a f t : Nat} (haf : a ≤ f) (ht : t%2=1) :
    peel f (2^a*t)=(a,t) := by
  induction a generalizing f with
  | zero =>
    cases f <;> simp [peel,ht]
  | succ a ih =>
    obtain ⟨g,rfl⟩ : ∃g, f=g+1 := ⟨f-1,by omega⟩
    have htpos : 0< t := by omega
    have hp : 0<2^a*t := by positivity
    have hn : 2^(a+1)*t ≠ 0 := by positivity
    have hm : (2^(a+1)*t)%2=0 := by
      rw [pow_succ',Nat.mul_assoc]
      omega
    have hd : (2^(a+1)*t)/2=2^a*t := by
      rw [pow_succ',Nat.mul_assoc]
      omega
    simp only [peel,hn,hm,zero_ne_one,or_self,ite_false,hd]
    rw [ih (by omega)]
structure Run (a e x y : Nat) : Prop where
  apos : 1≤ a
  epos : 1≤ e
  yodd : Odd y
  quotient : ∃t, x+1=2^a*t ∧ 3^a*t=2^e*y+1
theorem run_quotient {a e x y : Nat} (r : Run a e x y) :
    ∃t, 0< t ∧ t%2=1 ∧ x+1=2^a*t ∧ 3^a*t=2^e*y+1 := by
  obtain ⟨t,hx,hy⟩ := r.quotient
  have ht : 0< t := by
    by_contra! h
    have : t=0 := by omega
    simp [this] at hy
  have hmod := congrArg (fun n : Nat => n%2) hy
  have he : (2^e)%2=0 := by
    obtain ⟨j,hj⟩ : ∃j,e=j+1 := ⟨e-1,by have:=r.epos;omega⟩
    rw [hj,pow_succ]
    omega
  have ho : t%2=1 := by
    simpa [Nat.mul_mod,Nat.add_mod,Nat.pow_mod,he] using hmod
  exact ⟨t,ht,ho,hx,hy⟩
theorem run_source_bound {a e x y H : Nat} (r : Run a e x y)
    (hx : x+1≤2^H) : a ≤ H := by
  obtain ⟨t,ht,_,hxt,_⟩ := run_quotient r
  have hl : 2^a ≤2^H := by nlinarith [show 0<2^a by positivity]
  by_contra! h
  have hh : (2 : Nat)^H <2^a := by gcongr;omega
  omega

theorem run_output_bound {a e x y H : Nat} (r : Run a e x y)
    (hx : x+1≤2^H) : y+1≤3^H := by
  obtain ⟨t,ht,_,hxt,hyt⟩ := run_quotient r
  have ha := run_source_bound r hx
  have hp : 0<(2:Nat)^a := by positivity
  have htmax : t ≤2^(H-a) := by
    have hh : 2^H=2^a*2^(H-a) := by rw [←pow_add];congr 1;omega
    rw [hxt,hh] at hx
    exact Nat.le_of_mul_le_mul_left hx hp
  have hypos : 0< y := by obtain ⟨j,hj⟩ := r.yodd;omega
  have htwo : 1≤(2:Nat)^e := one_le_pow₀ (by norm_num)
  calc
    y+1 ≤ 2^e*y+1 := by nlinarith
    _ = 3^a*t := hyt.symm
    _ ≤ 3^a*2^(H-a) := Nat.mul_le_mul_left _ htmax
    _ ≤ 3^a*3^(H-a) := by gcongr;norm_num
    _ = 3^H := by rw [←pow_add];congr 1;omega
theorem inverse_bits :
    (List.range' 1 230).all (fun b =>
      decide ((3*((2^(b+(if b%2=0 then 1 else 0))+1)/3))%2^b=1))=true := by
  decide +kernel
theorem inverse_bits_spec {b : Nat} (hb : 1≤ b) (hu : b ≤230) :
    Nat.ModEq (2^b) (3*((2^(b+(if b%2=0 then 1 else 0))+1)/3)) 1 := by
  have h := inverse_bits
  rw [List.all_eq_true] at h
  have hmem : b∈List.range' 1 230 := by simp [List.mem_range'_1];omega
  have hh := of_decide_eq_true (h b hmem)
  change _%_=1%_
  have hp : 1 < (2:Nat)^b := by
    have hx : 1≤(2:Nat)^b := one_le_pow₀ (by norm_num)
    have hb1 : 2≤(2:Nat)^b := by simpa using (pow_le_pow_right₀ (by norm_num : (1:Nat)≤2) hb)
    omega
  simpa [Nat.mod_eq_of_lt hp] using hh
theorem residue_correct {a e : Nat} (ha : 1≤ a) (hau : a ≤80)
    (he : 1≤ e) (heu : e ≤159) :
    Nat.ModEq (2^(e+max 1 (71-a))) (3^a*residue a e)
      (2^(e+max 1 (71-a))+1-2^e) := by
  let b := e+max 1 (71-a)
  let m := 2^b
  let v := (2^(b+(if b%2=0 then 1 else 0))+1)/3
  have hb : 1≤ b := by dsimp [b];omega
  have hbu : b ≤230 := by dsimp [b];omega
  have hbase : Nat.ModEq m (3*v) 1 := inverse_bits_spec hb hbu
  have hr : Nat.ModEq m (residue a e) ((m+1-2^e)*v^a) := by
    change (((m+1-2^e)*Nat.powMod v a m)%m)%m=_
    simp [Nat.powMod_def,Nat.mul_mod]
  have hp := (hbase.pow a).mul_left (m+1-2^e)
  have hp' : Nat.ModEq m (3^a*((m+1-2^e)*v^a)) (m+1-2^e) := by
    simpa only [mul_pow,one_pow,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using hp
  exact (hr.mul_left (3^a)).trans hp'
theorem residue_for_run {a e x y a2 e2 z : Nat}
    (r : Run a e x y) (r2 : Run a2 e2 y z)
    (ha : a ≤80) (he : e ≤159) (hs : 71≤ a+a2) :
    ∃t, 0< t ∧ t%2=1 ∧ x+1=2^a*t ∧ 3^a*t=2^e*y+1 ∧
      t % 2^(e+max 1 (71-a))=residue a e := by
  obtain ⟨t,ht,htodd,hx,hy⟩ := run_quotient r
  obtain ⟨u,hu,huodd,hy2,hz⟩ := run_quotient r2
  let h := max 1 (71-a)
  let m := 2^(e+h)
  let c := m+1-2^e
  have hh : h ≤ a2 := by dsimp [h]; have :=r2.apos;omega
  have hd : 2^h ∣ y+1 := dvd_trans (pow_dvd_pow 2 hh) ⟨u,hy2⟩
  obtain ⟨v,hv⟩ := hd
  have heq : 3^a*t+2^e=m*v+1 := by
    dsimp [m]
    rw [pow_add]
    calc
      3^a*t+2^e=2^e*(y+1)+1 := by nlinarith [hy]
      _=2^e*(2^h*v)+1 := by rw [hv]
      _=2^e*2^h*v+1 := by ring
  have hce : c+2^e=m+1 := by
    have hl : (2:Nat)^e ≤ m := by dsimp[m];gcongr;omega
    dsimp [c];omega
  have hmpos : 0< m := by dsimp[m];positivity
  have htmod : Nat.ModEq m (3^a*t+2^e) 1 := by
    rw [heq];simp [Nat.ModEq]
  have hcmod : Nat.ModEq m (c+2^e) 1 := by
    rw [hce];simp [Nat.ModEq]
  have htc := Nat.ModEq.add_right_cancel' (2^e) (htmod.trans hcmod.symm)
  have hrc : Nat.ModEq m (3^a*residue a e) c := residue_correct r.apos ha r.epos he
  have hcop : m.gcd (3^a)=1 := by
    exact (by decide : Nat.Coprime 2 3).pow (e+h) a
  have htr := Nat.ModEq.cancel_left_of_coprime hcop (htc.trans hrc.symm)
  have hrlt : residue a e < m := by
    unfold residue
    exact Nat.mod_lt _ hmpos
  have htres : t%m=residue a e := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hrlt] using htr
  exact ⟨t,ht,htodd,hx,hy,htres⟩
theorem certified_start {a e t : Nat} (ha : 1≤ a) (hau : a ≤80)
    (he : 1≤ e) (heu : e ≤159) (ht : t ≤2^(80-a))
    (hr : t%2^(e+max 1 (71-a))=residue a e) : checkStart a e t=true := by
  have h := finite_certificate
  simp only [checkBand,List.all_eq_true] at h
  have ham : a∈List.range' 1 80 := by simp [List.mem_range'_1];omega
  have hem : e∈List.range' 1 159 := by simp [List.mem_range'_1];omega
  have hp := h a ham e hem
  let m := 2^(e+max 1 (71-a))
  let r := residue a e
  have hmpos : 0< m := by dsimp[m];positivity
  change t % m = r at hr
  have hdecomp : r+m*(t/m)=t := by
    have hd := Nat.mod_add_div t m
    rw [hr] at hd
    exact hd
  have hrlim : r ≤2^(80-a) := by omega
  have hj : t/m ∈ List.range ((2^(80-a)-r)/m+1) := by
    simp only[List.mem_range]
    have hh : t/m ≤(2^(80-a)-r)/m := by
      apply (Nat.le_div_iff_mul_le hmpos).mpr
      rw [Nat.mul_comm]
      omega
    omega
  change (if r >2^(80-a) then true else
    (List.range ((2^(80-a)-r)/m+1)).all (fun j => checkStart a e (r+j*m)))=true at hp
  rw [ite_eq_right (by omega),List.all_eq_true] at hp
  have hh := hp (t/m) hj
  have hc : r+(t/m)*m=t := by simpa only [Nat.mul_comm] using hdecomp
  simpa only [hc] using hh


theorem rise_scaled_bound {a x t H : Nat} (ha : a ≤ H)
    (hx : x+1 ≤ 2^H) (heq : x+1=2^a*t) : 3^a*t ≤ 3^H := by
  have hp : 0 < (2:Nat)^a := by positivity
  have hh : 2^H=2^a*2^(H-a) := by rw [←pow_add];congr 1;omega
  have ht : t ≤ 2^(H-a) := by
    rw [heq,hh] at hx
    exact Nat.le_of_mul_le_mul_left hx hp
  calc
    3^a*t ≤ 3^a*2^(H-a) := Nat.mul_le_mul_left _ ht
    _ ≤ 3^a*3^(H-a) := by gcongr;norm_num
    _ = 3^H := by rw [←pow_add];congr 1;omega
theorem run_fall_bound {a e x y H Q : Nat} (r : Run a e x y)
    (hx : x+1 ≤ 2^H) (hnum : 3^H < 2^Q) : e < Q := by
  obtain ⟨t,ht,hto,hxt,hyt⟩ := run_quotient r
  have ha := run_source_bound r hx
  have hpa := rise_scaled_bound ha hx hxt
  have hypos : 0 < y := by obtain ⟨j,hj⟩ := r.yodd;omega
  have hle : (2:Nat)^e ≤ 2^e*y := by nlinarith [show 0<(2:Nat)^e by positivity]
  have hpow : 2^e < 2^Q := by omega
  by_contra! he
  have hge : (2:Nat)^Q ≤ 2^e := by gcongr
  omega
theorem run_growth {a e x y : Nat} (r : Run a e x y) :
    2^a*(y+1) ≤ 3^a*(x+1) := by
  obtain ⟨t,ht,hto,hxt,hyt⟩ := run_quotient r
  have hpow : 1 ≤ (2:Nat)^e := one_le_pow₀ (by norm_num)
  rw [hxt]
  calc
    2^a*(y+1) ≤ 2^a*(2^e*y+1) := by gcongr;nlinarith
    _ = 3^a*(2^a*t) := by rw [←hyt];ring
theorem three_rise_bound {a b c e f g x y z u : Nat}
    (r1 : Run a e x y) (r2 : Run b f y z) (r3 : Run c g z u)
    (hx : x < 2^80) : a+b+c ≤ 190 := by
  have hx' : x+1 ≤ 2^80 := by omega
  have ha := run_source_bound r1 hx'
  have hy : y+1 ≤ 2^160 := (run_output_bound r1 hx').trans (by norm_num)
  have hb := run_source_bound r2 hy
  have hz : z+1 ≤ 2^320 := (run_output_bound r2 hy).trans (by norm_num)
  have hc := run_source_bound r3 hz
  by_cases hs : a+b ≤ 70
  · have h1 := run_growth r1
    have h2 := run_growth r2
    obtain ⟨t,ht,hto,hzt,_⟩ := run_quotient r3
    have h3 : 2^c ≤ z+1 := by nlinarith [show 0 < (2:Nat)^c by positivity]
    have hmain : 2^(a+b+c) ≤ 3^(a+b)*(x+1) := by
      calc
        2^(a+b+c)=2^a*(2^b*2^c) := by simp only [pow_add];ring
        _ ≤ 2^a*(2^b*(z+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
        _ ≤ 2^a*(3^b*(y+1)) := Nat.mul_le_mul_left _ h2
        _ = 3^b*(2^a*(y+1)) := by ring
        _ ≤ 3^b*(3^a*(x+1)) := Nat.mul_le_mul_left _ h1
        _ = 3^(a+b)*(x+1) := by rw [pow_add];ring
    have hsmall : 2^(a+b+c) < 2^191 := by
      apply lt_of_le_of_lt hmain
      calc
        3^(a+b)*(x+1) ≤ 3^70*2^80 := by gcongr
        _ < 2^191 := by norm_num
    by_contra! hbad
    have hge : (2:Nat)^191 ≤ 2^(a+b+c) := by gcongr;omega
    omega
  · have hs' : 71 ≤ a+b := by omega
    have he : e ≤ 159 := by
      have hh := run_fall_bound r1 hx' (Q:=160) (by norm_num)
      omega
    obtain ⟨t,ht,hto,hxt,hyt,htres⟩ := residue_for_run r1 r2 ha he hs'
    obtain ⟨v,hv,hvo,hyv,hzv⟩ := run_quotient r2
    obtain ⟨w,hw,hwo,hzw,huw⟩ := run_quotient r3
    have htf : t ≤ 2^(80-a) := by
      have hp : 0 < (2:Nat)^a := by positivity
      have hh : 2^80=2^a*2^(80-a) := by rw [←pow_add];congr 1;omega
      rw [hxt,hh] at hx'
      exact Nat.le_of_mul_le_mul_left hx' hp
    have hf : f ≤ 512 := by
      have hh := run_fall_bound r2 hy (Q:=320) (by norm_num)
      omega
    have hzodd : z%2=1 := by obtain ⟨j,hj⟩ := r2.yodd;omega
    have hn1 : (3^a*t-1)/2^e=y := by
      rw [hyt]
      simp [Nat.mul_comm]
    have hn2 : 3^b*v-1=2^f*z := by omega
    have hcert := certified_start r1.apos ha r1.epos he htf htres
    unfold checkStart at hcert
    rw [hn1] at hcert
    dsimp only at hcert
    rw [hyv,peel_eq (by omega : b ≤ 512) hvo] at hcert
    dsimp only at hcert
    rw [hn2,peel_eq hf hzodd] at hcert
    dsimp only at hcert
    rw [hzw,peel_eq (by omega : c ≤ 512) hwo] at hcert
    exact of_decide_eq_true hcert
end CollatzConjecture.ThreeRiseArithmetic
