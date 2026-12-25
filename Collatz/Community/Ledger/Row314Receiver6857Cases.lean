import Collatz.Community.Ledger.Row314Receiver6857Core
import Collatz.Community.Ledger.Row314Receiver6857Second
import Collatz.Community.Ledger.Row314Receiver6857Fee0
import Collatz.Community.Ledger.Row314Receiver6857Fee1
import Collatz.Community.Ledger.Row314Receiver6857Fee2

namespace CollatzConjecture.Row314Receiver6857
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314ShieldOriginalLookup (cheapSix)
open Row314UnshieldedThree (cheap_miss)
set_option maxRecDepth 80000
private theorem aligned0 (t j : ℕ) (hit : value (⟨492454744210,297538935552⟩ : Form) t=buyer j) :
    value (⟨150115762,90699264⟩ : Form) t=value (⟨182637034930,185752092672⟩ : Form) (t/2048) := by
  change 492454744210+297538935552*t=3949714+4718592*j at hit
  have real : (492454744210:ℤ)+297538935552*(t:ℤ)=3949714+4718592*(j:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-2012=2048*(747*(j:ℤ)+(-47103370)*(t:ℤ)+(-77959855)) := by linarith only [real]
  change 150115762+90699264*t=182637034930+185752092672*(t/2048)
  omega

private theorem aligned1 (t j : ℕ) (hit : value (⟨21625767442,16529940864⟩ : Form) t=buyer j) :
    value (⟨13184434,10077696⟩ : Form) t=value (⟨27736926130,41278242816⟩ : Form) (t/4096) := by
  change 21625767442+16529940864*t=3949714+4718592*j at hit
  have real : (21625767442:ℤ)+16529940864*(t:ℤ)=3949714+4718592*(j:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-2751=4096*(2627*(j:ℤ)+(-9202778)*(t:ℤ)+(-12037599)) := by linarith only [real]
  change 13184434+10077696*t=27736926130+41278242816*(t/4096)
  omega

private theorem aligned2 (t j : ℕ) (hit : value (⟨15176431954,8264970432⟩ : Form) t=buyer j) :
    value (⟨2056114,1119744⟩ : Form) t=value (⟨1810442674,9172942848⟩ : Form) (t/8192) := by
  change 15176431954+8264970432*t=3949714+4718592*j at hit
  have real : (15176431954:ℤ)+8264970432*(t:ℤ)=3949714+4718592*(j:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-1615=8192*(2627*(j:ℤ)+(-4601389)*(t:ℤ)+(-8447035)) := by linarith only [real]
  change 2056114+1119744*t=1810442674+9172942848*(t/8192)
  omega

private theorem aligned4 (t j : ℕ) (hit : value (⟨6230707858,5509980288⟩ : Form) t=buyer j) :
    value (⟨34187698,30233088⟩ : Form) t=value (⟨57477054898,123834728448⟩ : Form) (t/4096) ∧ j=2219982+4782969*(t/4096) := by
  change 6230707858+5509980288*t=3949714+4718592*j at hit
  have real : (6230707858:ℤ)+5509980288*(t:ℤ)=3949714+4718592*(j:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-1900=4096*(3785*(j:ℤ)+(-4419809)*(t:ℤ)+(-4994770)) := by linarith only [real]
  constructor
  · change 34187698+30233088*t=57477054898+123834728448*(t/4096)
    omega
  · omega

private theorem earlier0 (j t : ℕ) (hit : value source j=value (⟨304976642482,173946175488⟩ : Form) t) : j%1024=665 := by
  change 57477054898+123834728448*j=304976642482+173946175488*t at hit
  have real : (57477054898:ℤ)+123834728448*(j:ℤ)=304976642482+173946175488*(t:ℤ) := by exact_mod_cast hit
  have residue : (j:ℤ)-665=1024*(361*(t:ℤ)+(-257)*(j:ℤ)+(513)) := by linarith only [real]
  omega

private theorem earlier1 (j t : ℕ) (hit : value source j=value (⟨551513637298,309237645312⟩ : Form) t) : j%16384=13279 := by
  change 57477054898+123834728448*j=551513637298+309237645312*t at hit
  have real : (57477054898:ℤ)+123834728448*(j:ℤ)=551513637298+309237645312*(t:ℤ) := by exact_mod_cast hit
  have residue : (j:ℤ)-13279=16384*(2657*(t:ℤ)+(-1064)*(j:ℤ)+(4244)) := by linarith only [real]
  omega

theorem shield_cases (j : ℕ) (guard : Row314TwoFamilyIndependentFootprints.Shield (buyer j)) :
    (∃k,buyer j=10036977616018+7522959753216*k) ∨
       j%4897760256=3182894367 ∨ j%78364164096=63515265333 := by
  have hit := (Row314ShieldOriginalLookup.check_iff _).mpr guard
  obtain start|one := Bool.or_eq_true_iff.mp hit
  · obtain dir|edge := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp start).2
    · exact (no_direct j dir).elim
    · obtain ⟨_,low,f,gs,book,g,gm,t,rfl,eqn⟩ := (Row314ShieldOriginalLookup.incoming_iff _ _).mp edge
      have got := carry_contacts book gm t j eqn.symm
      generalize q : g.form=gg at got eqn
      simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at got
      rcases got with p|p|p|p|p
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
        rw [aligned0 t j eqn.symm] at low
        exact (cheap_miss _ miss0 _ low).elim
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
        rw [aligned1 t j eqn.symm] at low
        exact (cheap_miss _ miss1 _ low).elim
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
        rw [aligned2 t j eqn.symm] at low
        exact (cheap_miss _ miss2 _ low).elim
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
        exact Or.inl ⟨t,eqn⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
        obtain ⟨eq,position⟩ := aligned4 t j eqn.symm
        rw [eq] at low
        obtain ⟨h,member,n,earliest⟩ := cheap_source _ low
        simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl
        · have code := earlier0 _ n earliest.symm
          exact Or.inr (Or.inl (by omega))
        · have code := earlier1 _ n earliest.symm
          exact Or.inr (Or.inr (by omega))
  · exact (no_transition j _ ((Row314TransitionDecision.check_iff _ _).mp (Bool.and_eq_true_iff.mp one).1)).elim
#print axioms shield_cases

end CollatzConjecture.Row314Receiver6857
