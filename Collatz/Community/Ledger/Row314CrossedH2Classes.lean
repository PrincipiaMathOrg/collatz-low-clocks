import Collatz.Community.Ledger.Row314CrossedH2ClassesCerts

namespace CollatzConjecture.Row314CrossedH2Kept
set_option maxRecDepth 70000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 4096

/-- Crossed caller cell 15 is Kept at the Middle rank only on its listed classes. -/
theorem not_kept_off_15 (q : ℕ) (off : ¬ (q % 33059881728 = 13506085517 % 33059881728 ∨ q % 892616806656 = 223429532045 % 892616806656 ∨ q % 892616806656 = 322609177229 % 892616806656 ∨ q % 892616806656 = 818507403149 % 892616806656 ∨ q % 967458816 = 699858423 % 967458816)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨15, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨15, by decide⟩ q = 27154738 + 37748736 * q := rfl
  rw [hB]
  have hfive : ¬ Row314MiddleOwnOne.FiveDonor (27154738 + 37748736 * q) := by
    intro five
    unfold Row314MiddleOwnOne.FiveDonor at five
    obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
    exact not_usedC (by decide) used rmem eq
  have himages : ¬ Row314RaisedFiveLower.MiddleImages (27154738 + 37748736 * q) := by
    intro images
    have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 27154738 + 37748736 * q := by
      intro x hx; cases hx <;> omega
    exact gen _ images rfl
  have hlegacy : ¬ Row314MiddleLegacy.Legacy (27154738 + 37748736 * q) := by
    intro legacy
    unfold Row314MiddleLegacy.Legacy at legacy
    obtain ⟨t, eq, -⟩ := legacy
    simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  intro kept
  have hpar : 27154738 + 37748736 * q = Row314TariffBottom.parent (94287 + 131072 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 94287 + 131072 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, foot⟩ | ⟨t, eq, low⟩
    · exact not_lowC (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]; omega
      rw [hsrc] at low
      exact not_lowC (by decide) low
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, foot⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pinC (a := 27154738) (s := 37748736)
        (classes := [(1594323, 336928), (59049, 9675), (129140163, 75508565), (3486784401, 2599853315), (3486784401, 275330381), (3486784401, 1825012337)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 27154738) (bs := 37748736) (mod := 1594323) (r := 336928)
            (fc := 4710322) (fs := 3359232) (gc := 82411817266) (gs := 58773123072)
            (t0 := 215) (T := 1024) (B0 := 726945202) (S := 3439853568)
            (c := 293) (m := 729) (z0 := 216) (zu := 1024)
            (w := q / 1594323) (allclasses := [(1594323, 336928), (59049, 9675), (129140163, 75508565), (3486784401, 2599853315), (3486784401, 275330381), (3486784401, 1825012337)]) (balls := [(1594323, 336928, 4710322, 3359232, 82411817266, 58773123072), (59049, 9675, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75508565, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2599853315, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 275330381, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1825012337, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of7
              (Row314SixWithoutFive.Part7.ray729_293 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_false_pinC (b := 27154738) (bs := 37748736) (mod := 59049) (r := 9675)
            (fc := 6018994) (fs := 3359232) (gc := 3900307762) (gs := 2176782336)
            (t0 := 166) (T := 1024) (B0 := 563651506) (S := 3439853568)
            (c := 577) (m := 729) (z0 := 167) (zu := 1024)
            (w := q / 59049) (allclasses := [(1594323, 336928), (59049, 9675), (129140163, 75508565), (3486784401, 2599853315), (3486784401, 275330381), (3486784401, 1825012337)]) (balls := [(1594323, 336928, 4710322, 3359232, 82411817266, 58773123072), (59049, 9675, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75508565, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2599853315, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 275330381, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1825012337, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (M := 967458816) (R := 699858423) (mwp := 16384) (rwp := 11852)
            (by decide) rfl rfl
            (fun h => off (Or.inr (Or.inr (Or.inr (Or.inr (h))))))
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of10
              (Row314SixWithoutFive.Part10.ray729_577 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_false_pinC (b := 27154738) (bs := 37748736) (mod := 129140163) (r := 75508565)
            (fc := 19561906) (fs := 10077696) (gc := 2310221974834) (gs := 1190155742208)
            (t0 := 2393) (T := 4096) (B0 := 24135488434) (S := 41278242816)
            (c := 2058) (m := 2187) (z0 := 2394) (zu := 4096)
            (w := q / 129140163) (allclasses := [(1594323, 336928), (59049, 9675), (129140163, 75508565), (3486784401, 2599853315), (3486784401, 275330381), (3486784401, 1825012337)]) (balls := [(1594323, 336928, 4710322, 3359232, 82411817266, 58773123072), (59049, 9675, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75508565, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2599853315, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 275330381, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1825012337, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (M := 33059881728) (R := 13506085517) (mwp := 256) (rwp := 104)
            (by decide) rfl rfl
            (fun h => off (Or.inl (h)))
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of18
              (Row314SixWithoutFive.Part18.ray2187_2058 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_false_pinC (b := 27154738) (bs := 37748736) (mod := 3486784401) (r := 2599853315)
            (fc := 572259250) (fs := 272097792) (gc := 67582672906546) (gs := 32134205039616)
            (t0 := 3052) (T := 4096) (B0 := 831014720434) (S := 1114512556032)
            (c := 6090) (m := 59049) (z0 := 3054) (zu := 4096)
            (w := q / 3486784401) (allclasses := [(1594323, 336928), (59049, 9675), (129140163, 75508565), (3486784401, 2599853315), (3486784401, 275330381), (3486784401, 1825012337)]) (balls := [(1594323, 336928, 4710322, 3359232, 82411817266, 58773123072), (59049, 9675, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75508565, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2599853315, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 275330381, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1825012337, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (M := 892616806656) (R := 818507403149) (mwp := 256) (rwp := 234)
            (by decide) rfl rfl
            (fun h => off (Or.inr (Or.inr (Or.inr (Or.inl (h))))))
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of31
              (Row314SixWithoutFive.Part31.ray59049_6090 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_false_pinC (b := 27154738) (bs := 37748736) (mod := 3486784401) (r := 275330381)
            (fc := 662958514) (fs := 272097792) (gc := 78294074586418) (gs := 32134205039616)
            (t0 := 321) (T := 4096) (B0 := 88006349746) (S := 1114512556032)
            (c := 25773) (m := 59049) (z0 := 323) (zu := 4096)
            (w := q / 3486784401) (allclasses := [(1594323, 336928), (59049, 9675), (129140163, 75508565), (3486784401, 2599853315), (3486784401, 275330381), (3486784401, 1825012337)]) (balls := [(1594323, 336928, 4710322, 3359232, 82411817266, 58773123072), (59049, 9675, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75508565, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2599853315, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 275330381, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1825012337, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (M := 892616806656) (R := 223429532045) (mwp := 256) (rwp := 64)
            (by decide) rfl rfl
            (fun h => off (Or.inr (Or.inl (h))))
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of33
              (Row314SixWithoutFive.Part33.ray59049_25773 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_false_pinC (b := 27154738) (bs := 37748736) (mod := 3486784401) (r := 1825012337)
            (fc := 783890866) (fs := 272097792) (gc := 92575943492914) (gs := 32134205039616)
            (t0 := 2141) (T := 4096) (B0 := 583345263538) (S := 1114512556032)
            (c := 52017) (m := 59049) (z0 := 2143) (zu := 4096)
            (w := q / 3486784401) (allclasses := [(1594323, 336928), (59049, 9675), (129140163, 75508565), (3486784401, 2599853315), (3486784401, 275330381), (3486784401, 1825012337)]) (balls := [(1594323, 336928, 4710322, 3359232, 82411817266, 58773123072), (59049, 9675, 6018994, 3359232, 3900307762, 2176782336), (129140163, 75508565, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 2599853315, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 275330381, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1825012337, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (M := 892616806656) (R := 322609177229) (mwp := 256) (rwp := 92)
            (by decide) rfl rfl
            (fun h => off (Or.inr (Or.inr (Or.inl (h)))))
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of34
              (Row314SixWithoutFive.Part34.ray59049_52017 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 18 is Kept at the Middle rank only on its listed classes. -/
theorem not_kept_off_18 (q : ℕ) (off : ¬ (q % 1594323 = 11657 % 1594323 ∨ q % 43046721 = 23408300 % 43046721 ∨ q % 129140163 = 36223310 % 129140163 ∨ q % 129140163 = 100724060 % 129140163 ∨ q % 1162261467 = 270514046 % 1162261467)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨18, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨18, by decide⟩ q = 99802137394 + 154618822656 * q := rfl
  rw [hB]
  have hfive : ¬ Row314MiddleOwnOne.FiveDonor (99802137394 + 154618822656 * q) := by
    intro five
    unfold Row314MiddleOwnOne.FiveDonor at five
    obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
    exact not_usedC (by decide) used rmem eq
  have himages : ¬ Row314RaisedFiveLower.MiddleImages (99802137394 + 154618822656 * q) := by
    intro images
    have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 99802137394 + 154618822656 * q := by
      intro x hx; cases hx <;> omega
    exact gen _ images rfl
  have hlegacy : ¬ Row314MiddleLegacy.Legacy (99802137394 + 154618822656 * q) := by
    intro legacy
    unfold Row314MiddleLegacy.Legacy at legacy
    obtain ⟨t, eq, -⟩ := legacy
    simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  intro kept
  have hpar : 99802137394 + 154618822656 * q = Row314TariffBottom.parent (346535199 + 536870912 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 346535199 + 536870912 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, foot⟩ | ⟨t, eq, low⟩
    · exact not_lowC (by decide) low
    · have hsrc : Row314StratifiedPrice.parent (226 + 512 * t) = 177426022034 + 274877906944 * q := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
      rw [hsrc] at foot
      obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 177426022034) (s := 274877906944)
        (classes := [(1594323, 11657), (43046721, 23408300), (129140163, 36223310), (129140163, 100724060), (1162261467, 270514046)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact off (Or.inl (hpin))
      · exact off (Or.inr (Or.inl (hpin)))
      · exact off (Or.inr (Or.inr (Or.inl (hpin))))
      · exact off (Or.inr (Or.inr (Or.inr (Or.inl (hpin)))))
      · exact off (Or.inr (Or.inr (Or.inr (Or.inr (hpin)))))
    · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]; omega
      rw [hsrc] at low
      exact not_lowC (by decide) low
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, foot⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pinC (a := 99802137394) (s := 154618822656)
        (classes := []) (by decide) foot
      exact absurd mem (by simp)
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 19 is Kept at the Middle rank only on its listed classes. -/
theorem not_kept_off_19 (q : ℕ) (off : ¬ (q % 43046721 = 1730890 % 43046721)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨19, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨19, by decide⟩ q = 15492202771762 + 39582418599936 * q := rfl
  rw [hB]
  have hfive : ¬ Row314MiddleOwnOne.FiveDonor (15492202771762 + 39582418599936 * q) := by
    intro five
    unfold Row314MiddleOwnOne.FiveDonor at five
    obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
    exact not_usedC (by decide) used rmem eq
  have himages : ¬ Row314RaisedFiveLower.MiddleImages (15492202771762 + 39582418599936 * q) := by
    intro images
    have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 15492202771762 + 39582418599936 * q := by
      intro x hx; cases hx <;> omega
    exact gen _ images rfl
  have hlegacy : ¬ Row314MiddleLegacy.Legacy (15492202771762 + 39582418599936 * q) := by
    intro legacy
    unfold Row314MiddleLegacy.Legacy at legacy
    obtain ⟨t, eq, keep⟩ := legacy
    have hqu : q = 1 + 27 * ((q - 1) / 27) := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) =
        261094501317682 + 5066549580791808 * ((q - 1) / 27) := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
    rw [hsrc] at keep
    rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep with floor | middle
    · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
      rcases floor with low | ⟨t', eq', -⟩ | ⟨t', eq', -⟩
      · exact not_lowC (by decide) low
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
    · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
      rcases middle with foot | ⟨t', eq', -⟩
      · obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 261094501317682) (s := 5066549580791808)
          (classes := [(1594323, 64107)]) (by decide) foot
        simp only [List.mem_singleton, Prod.mk.injEq] at mem
        obtain ⟨rfl, rfl⟩ := mem
        apply off
        exact by omega
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
  intro kept
  have hpar : 15492202771762 + 39582418599936 * q = Row314TariffBottom.parent (53792370735 + 137438953472 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 53792370735 + 137438953472 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, foot⟩ | ⟨t, eq, low⟩
    · exact not_lowC (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]; omega
      rw [hsrc] at low
      exact not_lowC (by decide) low
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, foot⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pinC (a := 15492202771762) (s := 39582418599936)
        (classes := [(129140163, 67769705), (3486784401, 3331880327), (3486784401, 1007357393), (3486784401, 1394777882)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 15492202771762) (bs := 39582418599936) (mod := 129140163) (r := 67769705)
            (fc := 19561906) (fs := 10077696) (gc := 2310221974834) (gs := 1190155742208)
            (t0 := 2253897326) (T := 4294967296) (B0 := 22714092086202802) (S := 43283374739030016)
            (c := 2058) (m := 2187) (z0 := 2253897327) (zu := 4294967296)
            (w := q / 129140163) (allclasses := [(129140163, 67769705), (3486784401, 3331880327), (3486784401, 1007357393), (3486784401, 1394777882)]) (balls := [(129140163, 67769705, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 3331880327, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1007357393, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1394777882, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of18
              (Row314SixWithoutFive.Part18.ray2187_2058 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 15492202771762) (bs := 39582418599936) (mod := 3486784401) (r := 3331880327)
            (fc := 572259250) (fs := 272097792) (gc := 67582672906546) (gs := 32134205039616)
            (t0 := 4104158843) (T := 4294967296) (B0 := 1116732559769833906) (S := 1168651117953810432)
            (c := 6090) (m := 59049) (z0 := 4104158845) (zu := 4294967296)
            (w := q / 3486784401) (allclasses := [(129140163, 67769705), (3486784401, 3331880327), (3486784401, 1007357393), (3486784401, 1394777882)]) (balls := [(129140163, 67769705, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 3331880327, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1007357393, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1394777882, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of31
              (Row314SixWithoutFive.Part31.ray59049_6090 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 15492202771762) (bs := 39582418599936) (mod := 3486784401) (r := 1007357393)
            (fc := 662958514) (fs := 272097792) (gc := 78294074586418) (gs := 32134205039616)
            (t0 := 1240847312) (T := 4294967296) (B0 := 337631814467293618) (S := 1168651117953810432)
            (c := 25773) (m := 59049) (z0 := 1240847314) (zu := 4294967296)
            (w := q / 3486784401) (allclasses := [(129140163, 67769705), (3486784401, 3331880327), (3486784401, 1007357393), (3486784401, 1394777882)]) (balls := [(129140163, 67769705, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 3331880327, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1007357393, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1394777882, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of33
              (Row314SixWithoutFive.Part33.ray59049_25773 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 15492202771762) (bs := 39582418599936) (mod := 3486784401) (r := 1394777882)
            (fc := 783890866) (fs := 272097792) (gc := 92575943492914) (gs := 32134205039616)
            (t0 := 1718065900) (T := 4294967296) (B0 := 467481938684383666) (S := 1168651117953810432)
            (c := 52017) (m := 59049) (z0 := 1718065902) (zu := 4294967296)
            (w := q / 3486784401) (allclasses := [(129140163, 67769705), (3486784401, 3331880327), (3486784401, 1007357393), (3486784401, 1394777882)]) (balls := [(129140163, 67769705, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 3331880327, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1007357393, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1394777882, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of34
              (Row314SixWithoutFive.Part34.ray59049_52017 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
    · have hqu : q = 1 + 27 * ((q - 1) / 27) := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) =
          261094501317682 + 5066549580791808 * ((q - 1) / 27) := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
      rw [hsrc] at foot
      obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 261094501317682) (s := 5066549580791808)
        (classes := [(1594323, 64107)]) (by decide) foot
      simp only [List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      apply off
      exact by omega

/-- Crossed caller cell 20 is Kept at the Middle rank only on its listed classes. -/
theorem not_kept_off_20 (q : ℕ) (off : ¬ (q % 1594323 = 613428 % 1594323 ∨ q % 43046721 = 37528350 % 43046721 ∨ q % 129140163 = 8681838 % 129140163 ∨ q % 129140163 = 36111579 % 129140163 ∨ q % 1162261467 = 486313134 % 1162261467)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨20, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨20, by decide⟩ q = 69595762341682 + 158329674399744 * q := rfl
  rw [hB]
  have hfive : ¬ Row314MiddleOwnOne.FiveDonor (69595762341682 + 158329674399744 * q) := by
    intro five
    unfold Row314MiddleOwnOne.FiveDonor at five
    obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
    exact not_usedC (by decide) used rmem eq
  have himages : ¬ Row314RaisedFiveLower.MiddleImages (69595762341682 + 158329674399744 * q) := by
    intro images
    have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 69595762341682 + 158329674399744 * q := by
      intro x hx; cases hx <;> omega
    exact gen _ images rfl
  have hlegacy : ¬ Row314MiddleLegacy.Legacy (69595762341682 + 158329674399744 * q) := by
    intro legacy
    unfold Row314MiddleLegacy.Legacy at legacy
    obtain ⟨t, eq, -⟩ := legacy
    simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  intro kept
  have hpar : 69595762341682 + 158329674399744 * q = Row314TariffBottom.parent (241651952575 + 549755813888 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 241651952575 + 549755813888 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, foot⟩ | ⟨t, eq, low⟩
    · exact not_lowC (by decide) low
    · have hsrc : Row314StratifiedPrice.parent (226 + 512 * t) = 123725799718546 + 281474976710656 * q := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
      rw [hsrc] at foot
      obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 123725799718546) (s := 281474976710656)
        (classes := [(1594323, 613428), (43046721, 37528350), (129140163, 8681838), (129140163, 36111579), (1162261467, 486313134)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact off (Or.inl (hpin))
      · exact off (Or.inr (Or.inl (hpin)))
      · exact off (Or.inr (Or.inr (Or.inl (hpin))))
      · exact off (Or.inr (Or.inr (Or.inr (Or.inl (hpin)))))
      · exact off (Or.inr (Or.inr (Or.inr (Or.inr (hpin)))))
    · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]; omega
      rw [hsrc] at low
      exact not_lowC (by decide) low
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, foot⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pinC (a := 69595762341682) (s := 158329674399744)
        (classes := [(1594323, 374709)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 69595762341682) (bs := 158329674399744) (mod := 1594323) (r := 374709)
            (fc := 53154226) (fs := 30233088) (gc := 51665909554) (gs := 29386561536)
            (t0 := 2018869184) (T := 8589934592) (B0 := 61036649753514418) (S := 259700248434180096)
            (c := 4974) (m := 6561) (z0 := 2018869185) (zu := 8589934592)
            (w := q / 1594323) (allclasses := [(1594323, 374709)]) (balls := [(1594323, 374709, 53154226, 30233088, 51665909554, 29386561536)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of24
              (Row314SixWithoutFive.Part24.ray6561_4974 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 22 is Kept at the Middle rank only on its listed classes. -/
theorem not_kept_off_22 (q : ℕ) (off : ¬ (q % 43046721 = 39339958 % 43046721)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨22, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨22, by decide⟩ q = 16754793778 + 77309411328 * q := rfl
  rw [hB]
  have hfive : ¬ Row314MiddleOwnOne.FiveDonor (16754793778 + 77309411328 * q) := by
    intro five
    unfold Row314MiddleOwnOne.FiveDonor at five
    obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
    exact not_usedC (by decide) used rmem eq
  have himages : ¬ Row314RaisedFiveLower.MiddleImages (16754793778 + 77309411328 * q) := by
    intro images
    have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 16754793778 + 77309411328 * q := by
      intro x hx; cases hx <;> omega
    exact gen _ images rfl
  have hlegacy : ¬ Row314MiddleLegacy.Legacy (16754793778 + 77309411328 * q) := by
    intro legacy
    unfold Row314MiddleLegacy.Legacy at legacy
    obtain ⟨t, eq, keep⟩ := legacy
    have hqu : q = 13 + 27 * ((q - 13) / 27) := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) =
        4843980520498 + 9895604649984 * ((q - 13) / 27) := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
    rw [hsrc] at keep
    rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep with floor | middle
    · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
      rcases floor with low | ⟨t', eq', -⟩ | ⟨t', eq', -⟩
      · exact not_lowC (by decide) low
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
    · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
      rcases middle with foot | ⟨t', eq', -⟩
      · obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 4843980520498) (s := 9895604649984)
          (classes := [(1594323, 1457035)]) (by decide) foot
        simp only [List.mem_singleton, Prod.mk.injEq] at mem
        obtain ⟨rfl, rfl⟩ := mem
        apply off
        exact by omega
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
  intro kept
  have hpar : 16754793778 + 77309411328 * q = Row314TariffBottom.parent (58176367 + 268435456 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 58176367 + 268435456 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, foot⟩ | ⟨t, eq, low⟩
    · exact not_lowC (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]; omega
      rw [hsrc] at low
      exact not_lowC (by decide) low
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, foot⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pinC (a := 16754793778) (s := 77309411328)
        (classes := [(129140163, 16490532), (43046721, 995950), (129140163, 112598560), (177147, 78649), (3486784401, 2750223036), (3486784401, 1587961569), (3486784401, 1200541080)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 16754793778) (bs := 77309411328) (mod := 129140163) (r := 16490532)
            (fc := 19561906) (fs := 10077696) (gc := 2310221974834) (gs := 1190155742208)
            (t0 := 1071180) (T := 8388608) (B0 := 10795045963186) (S := 84537841287168)
            (c := 2058) (m := 2187) (z0 := 1071181) (zu := 8388608)
            (w := q / 129140163) (allclasses := [(129140163, 16490532), (43046721, 995950), (129140163, 112598560), (177147, 78649), (3486784401, 2750223036), (3486784401, 1587961569), (3486784401, 1200541080)]) (balls := [(129140163, 16490532, 19561906, 10077696, 2310221974834, 1190155742208), (43046721, 995950, 41500594, 30233088, 4356566318386, 3173748645888), (129140163, 112598560, 143397298, 90699264, 15053274717490, 9521245937664), (177147, 78649, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2750223036, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1587961569, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1200541080, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of18
              (Row314SixWithoutFive.Part18.ray2187_2058 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 16754793778) (bs := 77309411328) (mod := 43046721) (r := 995950)
            (fc := 41500594) (fs := 30233088) (gc := 4356566318386) (gs := 3173748645888)
            (t0 := 24259) (T := 1048576) (B0 := 733465982386) (S := 31701690482688)
            (c := 2445) (m := 6561) (z0 := 24260) (zu := 1048576)
            (w := q / 43046721) (allclasses := [(129140163, 16490532), (43046721, 995950), (129140163, 112598560), (177147, 78649), (3486784401, 2750223036), (3486784401, 1587961569), (3486784401, 1200541080)]) (balls := [(129140163, 16490532, 19561906, 10077696, 2310221974834, 1190155742208), (43046721, 995950, 41500594, 30233088, 4356566318386, 3173748645888), (129140163, 112598560, 143397298, 90699264, 15053274717490, 9521245937664), (177147, 78649, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2750223036, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1587961569, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1200541080, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of21
              (Row314SixWithoutFive.Part21.ray6561_2445 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 16754793778) (bs := 77309411328) (mod := 129140163) (r := 112598560)
            (fc := 143397298) (fs := 90699264) (gc := 15053274717490) (gs := 9521245937664)
            (t0 := 914262) (T := 1048576) (B0 := 82923033900466) (S := 95105071448064)
            (c := 11436) (m := 19683) (z0 := 914263) (zu := 1048576)
            (w := q / 129140163) (allclasses := [(129140163, 16490532), (43046721, 995950), (129140163, 112598560), (177147, 78649), (3486784401, 2750223036), (3486784401, 1587961569), (3486784401, 1200541080)]) (balls := [(129140163, 16490532, 19561906, 10077696, 2310221974834, 1190155742208), (43046721, 995950, 41500594, 30233088, 4356566318386, 3173748645888), (129140163, 112598560, 143397298, 90699264, 15053274717490, 9521245937664), (177147, 78649, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2750223036, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1587961569, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1200541080, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of29
              (Row314SixWithoutFive.Part29.ray19683_11436 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 16754793778) (bs := 77309411328) (mod := 177147) (r := 78649)
            (fc := 5129650) (fs := 3359232) (gc := 9972038962) (gs := 6530347008)
            (t0 := 931086) (T := 2097152) (B0 := 3127739015602) (S := 7044820107264)
            (c := 384) (m := 729) (z0 := 931087) (zu := 2097152)
            (w := q / 177147) (allclasses := [(129140163, 16490532), (43046721, 995950), (129140163, 112598560), (177147, 78649), (3486784401, 2750223036), (3486784401, 1587961569), (3486784401, 1200541080)]) (balls := [(129140163, 16490532, 19561906, 10077696, 2310221974834, 1190155742208), (43046721, 995950, 41500594, 30233088, 4356566318386, 3173748645888), (129140163, 112598560, 143397298, 90699264, 15053274717490, 9521245937664), (177147, 78649, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2750223036, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1587961569, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1200541080, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of8
              (Row314SixWithoutFive.Part8.ray729_384 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 16754793778) (bs := 77309411328) (mod := 3486784401) (r := 2750223036)
            (fc := 572259250) (fs := 272097792) (gc := 67582672906546) (gs := 32134205039616)
            (t0 := 6616565) (T := 8388608) (B0 := 1800353299383730) (S := 2282521714753536)
            (c := 6090) (m := 59049) (z0 := 6616567) (zu := 8388608)
            (w := q / 3486784401) (allclasses := [(129140163, 16490532), (43046721, 995950), (129140163, 112598560), (177147, 78649), (3486784401, 2750223036), (3486784401, 1587961569), (3486784401, 1200541080)]) (balls := [(129140163, 16490532, 19561906, 10077696, 2310221974834, 1190155742208), (43046721, 995950, 41500594, 30233088, 4356566318386, 3173748645888), (129140163, 112598560, 143397298, 90699264, 15053274717490, 9521245937664), (177147, 78649, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2750223036, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1587961569, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1200541080, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of31
              (Row314SixWithoutFive.Part31.ray59049_6090 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 16754793778) (bs := 77309411328) (mod := 3486784401) (r := 1587961569)
            (fc := 662958514) (fs := 272097792) (gc := 78294074586418) (gs := 32134205039616)
            (t0 := 3820362) (T := 8388608) (B0 := 1039512727799218) (S := 2282521714753536)
            (c := 25773) (m := 59049) (z0 := 3820364) (zu := 8388608)
            (w := q / 3486784401) (allclasses := [(129140163, 16490532), (43046721, 995950), (129140163, 112598560), (177147, 78649), (3486784401, 2750223036), (3486784401, 1587961569), (3486784401, 1200541080)]) (balls := [(129140163, 16490532, 19561906, 10077696, 2310221974834, 1190155742208), (43046721, 995950, 41500594, 30233088, 4356566318386, 3173748645888), (129140163, 112598560, 143397298, 90699264, 15053274717490, 9521245937664), (177147, 78649, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2750223036, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1587961569, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1200541080, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of33
              (Row314SixWithoutFive.Part33.ray59049_25773 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 16754793778) (bs := 77309411328) (mod := 3486784401) (r := 1200541080)
            (fc := 783890866) (fs := 272097792) (gc := 92575943492914) (gs := 32134205039616)
            (t0 := 2888294) (T := 8388608) (B0 := 785899203937714) (S := 2282521714753536)
            (c := 52017) (m := 59049) (z0 := 2888296) (zu := 8388608)
            (w := q / 3486784401) (allclasses := [(129140163, 16490532), (43046721, 995950), (129140163, 112598560), (177147, 78649), (3486784401, 2750223036), (3486784401, 1587961569), (3486784401, 1200541080)]) (balls := [(129140163, 16490532, 19561906, 10077696, 2310221974834, 1190155742208), (43046721, 995950, 41500594, 30233088, 4356566318386, 3173748645888), (129140163, 112598560, 143397298, 90699264, 15053274717490, 9521245937664), (177147, 78649, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2750223036, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1587961569, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 1200541080, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of34
              (Row314SixWithoutFive.Part34.ray59049_52017 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
    · have hqu : q = 13 + 27 * ((q - 13) / 27) := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) =
          4843980520498 + 9895604649984 * ((q - 13) / 27) := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
      rw [hsrc] at foot
      obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 4843980520498) (s := 9895604649984)
        (classes := [(1594323, 1457035)]) (by decide) foot
      simp only [List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      apply off
      exact by omega

/-- Crossed caller cell 26 is Kept at the Middle rank only on its listed classes. -/
theorem not_kept_off_26 (q : ℕ) (off : ¬ (q % 43046721 = 11772124 % 43046721)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨26, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨26, by decide⟩ q = 3787610604850 + 4947802324992 * q := rfl
  rw [hB]
  have hfive : ¬ Row314MiddleOwnOne.FiveDonor (3787610604850 + 4947802324992 * q) := by
    intro five
    unfold Row314MiddleOwnOne.FiveDonor at five
    obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
    exact not_usedC (by decide) used rmem eq
  have himages : ¬ Row314RaisedFiveLower.MiddleImages (3787610604850 + 4947802324992 * q) := by
    intro images
    have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 3787610604850 + 4947802324992 * q := by
      intro x hx; cases hx <;> omega
    exact gen _ images rfl
  have hlegacy : ¬ Row314MiddleLegacy.Legacy (3787610604850 + 4947802324992 * q) := by
    intro legacy
    unfold Row314MiddleLegacy.Legacy at legacy
    obtain ⟨t, eq, keep⟩ := legacy
    have hqu : q = 16 + 27 * ((q - 16) / 27) := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) =
        393256048852018 + 633318697598976 * ((q - 16) / 27) := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
    rw [hsrc] at keep
    rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep with floor | middle
    · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
      rcases floor with low | ⟨t', eq', -⟩ | ⟨t', eq', -⟩
      · exact not_lowC (by decide) low
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
    · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
      rcases middle with foot | ⟨t', eq', -⟩
      · obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 393256048852018) (s := 633318697598976)
          (classes := [(1594323, 436004)]) (by decide) foot
        simp only [List.mem_singleton, Prod.mk.injEq] at mem
        obtain ⟨rfl, rfl⟩ := mem
        apply off
        exact by omega
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
  intro kept
  have hpar : 3787610604850 + 4947802324992 * q = Row314TariffBottom.parent (13151425711 + 17179869184 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 13151425711 + 17179869184 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, foot⟩ | ⟨t, eq, low⟩
    · exact not_lowC (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]; omega
      rw [hsrc] at low
      exact not_lowC (by decide) low
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, foot⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pinC (a := 3787610604850) (s := 4947802324992)
        (classes := [(129140163, 66568713), (3486784401, 609701415), (3486784401, 2934224349), (3486784401, 2546803860)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 3787610604850) (bs := 4947802324992) (mod := 129140163) (r := 66568713)
            (fc := 19561906) (fs := 10077696) (gc := 2310221974834) (gs := 1190155742208)
            (t0 := 276744314) (T := 536870912) (B0 := 2788945085782450) (S := 5410421842378752)
            (c := 2058) (m := 2187) (z0 := 276744315) (zu := 536870912)
            (w := q / 129140163) (allclasses := [(129140163, 66568713), (3486784401, 609701415), (3486784401, 2934224349), (3486784401, 2546803860)]) (balls := [(129140163, 66568713, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 609701415, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 2934224349, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 2546803860, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of18
              (Row314SixWithoutFive.Part18.ray2187_2058 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 3787610604850) (bs := 4947802324992) (mod := 3486784401) (r := 609701415)
            (fc := 572259250) (fs := 272097792) (gc := 67582672906546) (gs := 32134205039616)
            (t0 := 93877599) (T := 536870912) (B0 := 25543887978420658) (S := 146081389744226304)
            (c := 6090) (m := 59049) (z0 := 93877601) (zu := 536870912)
            (w := q / 3486784401) (allclasses := [(129140163, 66568713), (3486784401, 609701415), (3486784401, 2934224349), (3486784401, 2546803860)]) (balls := [(129140163, 66568713, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 609701415, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 2934224349, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 2546803860, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of31
              (Row314SixWithoutFive.Part31.ray59049_6090 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 3787610604850) (bs := 4947802324992) (mod := 3486784401) (r := 2934224349)
            (fc := 662958514) (fs := 272097792) (gc := 78294074586418) (gs := 32134205039616)
            (t0 := 451791540) (T := 536870912) (B0 := 122931481141238194) (S := 146081389744226304)
            (c := 25773) (m := 59049) (z0 := 451791542) (zu := 536870912)
            (w := q / 3486784401) (allclasses := [(129140163, 66568713), (3486784401, 609701415), (3486784401, 2934224349), (3486784401, 2546803860)]) (balls := [(129140163, 66568713, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 609701415, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 2934224349, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 2546803860, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of33
              (Row314SixWithoutFive.Part33.ray59049_25773 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 3787610604850) (bs := 4947802324992) (mod := 3486784401) (r := 2546803860)
            (fc := 783890866) (fs := 272097792) (gc := 92575943492914) (gs := 32134205039616)
            (t0 := 392139216) (T := 536870912) (B0 := 106700215614101938) (S := 146081389744226304)
            (c := 52017) (m := 59049) (z0 := 392139218) (zu := 536870912)
            (w := q / 3486784401) (allclasses := [(129140163, 66568713), (3486784401, 609701415), (3486784401, 2934224349), (3486784401, 2546803860)]) (balls := [(129140163, 66568713, 19561906, 10077696, 2310221974834, 1190155742208), (3486784401, 609701415, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 2934224349, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 2546803860, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of34
              (Row314SixWithoutFive.Part34.ray59049_52017 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
    · have hqu : q = 16 + 27 * ((q - 16) / 27) := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) =
          393256048852018 + 633318697598976 * ((q - 16) / 27) := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
      rw [hsrc] at foot
      obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 393256048852018) (s := 633318697598976)
        (classes := [(1594323, 436004)]) (by decide) foot
      simp only [List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      apply off
      exact by omega

/-- Crossed caller cell 27 is Kept at the Middle rank only on its listed classes. -/
theorem not_kept_off_27 (q : ℕ) (off : ¬ (q % 43046721 = 21652921 % 43046721 ∨ q % 129140163 = 70574576 % 129140163 ∨ q % 3486784401 = 213000764 % 3486784401 ∨ q % 3486784401 = 987841742 % 3486784401 ∨ q % 3486784401 = 2150103209 % 3486784401)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨27, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨27, by decide⟩ q = 5110131764530 + 9895604649984 * q := rfl
  rw [hB]
  have hfive : ¬ Row314MiddleOwnOne.FiveDonor (5110131764530 + 9895604649984 * q) := by
    intro five
    unfold Row314MiddleOwnOne.FiveDonor at five
    obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
    exact not_usedC (by decide) used rmem eq
  have himages : ¬ Row314RaisedFiveLower.MiddleImages (5110131764530 + 9895604649984 * q) := by
    intro images
    have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 5110131764530 + 9895604649984 * q := by
      intro x hx; cases hx <;> omega
    exact gen _ images rfl
  have hlegacy : ¬ Row314MiddleLegacy.Legacy (5110131764530 + 9895604649984 * q) := by
    intro legacy
    unfold Row314MiddleLegacy.Legacy at legacy
    obtain ⟨t, eq, keep⟩ := legacy
    have hqu : q = 1 + 27 * ((q - 1) / 27) := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) =
        71138305965106 + 1266637395197952 * ((q - 1) / 27) := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
    rw [hsrc] at keep
    rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep with floor | middle
    · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
      rcases floor with low | ⟨t', eq', -⟩ | ⟨t', eq', -⟩
      · exact not_lowC (by decide) low
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
    · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
      rcases middle with foot | ⟨t', eq', -⟩
      · obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 71138305965106) (s := 1266637395197952)
          (classes := [(1594323, 801960)]) (by decide) foot
        simp only [List.mem_singleton, Prod.mk.injEq] at mem
        obtain ⟨rfl, rfl⟩ := mem
        apply off
        exact Or.inl (by omega)
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
  intro kept
  have hpar : 5110131764530 + 9895604649984 * q = Row314TariffBottom.parent (17743513071 + 34359738368 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 17743513071 + 34359738368 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, foot⟩ | ⟨t, eq, low⟩
    · exact not_lowC (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]; omega
      rw [hsrc] at low
      exact not_lowC (by decide) low
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, foot⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pinC (a := 5110131764530) (s := 9895604649984)
        (classes := [(129140163, 70574576), (177147, 53953), (3486784401, 987841742), (3486784401, 2150103209), (3486784401, 213000764)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact off (Or.inr (Or.inl (hqr)))
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 5110131764530) (bs := 9895604649984) (mod := 177147) (r := 53953)
            (fc := 5129650) (fs := 3359232) (gc := 9972038962) (gs := 6530347008)
            (t0 := 81757165) (T := 268435456) (B0 := 274641290026930) (S := 901736973729792)
            (c := 384) (m := 729) (z0 := 81757166) (zu := 268435456)
            (w := q / 177147) (allclasses := [(129140163, 70574576), (177147, 53953), (3486784401, 987841742), (3486784401, 2150103209), (3486784401, 213000764)]) (balls := [(177147, 53953, 5129650, 3359232, 9972038962, 6530347008)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of8
              (Row314SixWithoutFive.Part8.ray729_384 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · exact off (Or.inr (Or.inr (Or.inr (Or.inl (hqr)))))
      · exact off (Or.inr (Or.inr (Or.inr (Or.inr (hqr)))))
      · exact off (Or.inr (Or.inr (Or.inl (hqr))))
    · have hqu : q = 1 + 27 * ((q - 1) / 27) := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) =
          71138305965106 + 1266637395197952 * ((q - 1) / 27) := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
      rw [hsrc] at foot
      obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 71138305965106) (s := 1266637395197952)
        (classes := [(1594323, 801960)]) (by decide) foot
      simp only [List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      apply off
      exact Or.inl (by omega)

/-- Crossed caller cell 28 is Kept at the Middle rank only on its listed classes. -/
theorem not_kept_off_28 (q : ℕ) (off : ¬ (q % 1594323 = 1303838 % 1594323 ∨ q % 43046721 = 16143731 % 43046721 ∨ q % 129140163 = 44544149 % 129140163 ∨ q % 129140163 = 99403631 % 129140163 ∨ q % 1162261467 = 354105926 % 1162261467)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨28, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨28, by decide⟩ q = 11752863077170 + 79164837199872 * q := rfl
  rw [hB]
  have hfive : ¬ Row314MiddleOwnOne.FiveDonor (11752863077170 + 79164837199872 * q) := by
    intro five
    unfold Row314MiddleOwnOne.FiveDonor at five
    obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
    exact not_usedC (by decide) used rmem eq
  have himages : ¬ Row314RaisedFiveLower.MiddleImages (11752863077170 + 79164837199872 * q) := by
    intro images
    have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 11752863077170 + 79164837199872 * q := by
      intro x hx; cases hx <;> omega
    exact gen _ images rfl
  have hlegacy : ¬ Row314MiddleLegacy.Legacy (11752863077170 + 79164837199872 * q) := by
    intro legacy
    unfold Row314MiddleLegacy.Legacy at legacy
    obtain ⟨t, eq, -⟩ := legacy
    simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  intro kept
  have hpar : 11752863077170 + 79164837199872 * q = Row314TariffBottom.parent (40808552351 + 274877906944 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 40808552351 + 274877906944 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, foot⟩ | ⟨t, eq, low⟩
    · exact not_lowC (by decide) low
    · have hsrc : Row314StratifiedPrice.parent (226 + 512 * t) = 20893978803858 + 140737488355328 * q := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
      rw [hsrc] at foot
      obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 20893978803858) (s := 140737488355328)
        (classes := [(1594323, 1303838), (43046721, 16143731), (129140163, 44544149), (129140163, 99403631), (1162261467, 354105926)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact off (Or.inl (hpin))
      · exact off (Or.inr (Or.inl (hpin)))
      · exact off (Or.inr (Or.inr (Or.inl (hpin))))
      · exact off (Or.inr (Or.inr (Or.inr (Or.inl (hpin)))))
      · exact off (Or.inr (Or.inr (Or.inr (Or.inr (hpin)))))
    · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]; omega
      rw [hsrc] at low
      exact not_lowC (by decide) low
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, foot⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pinC (a := 11752863077170) (s := 79164837199872)
        (classes := [(59049, 30616)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 11752863077170) (bs := 79164837199872) (mod := 59049) (r := 30616)
            (fc := 2028466) (fs := 1119744) (gc := 15773340466) (gs := 8707129344)
            (t0 := 278360674) (T := 536870912) (B0 := 311692696575922) (S := 601157982486528)
            (c := 197) (m := 243) (z0 := 278360675) (zu := 536870912)
            (w := q / 59049) (allclasses := [(59049, 30616)]) (balls := [(59049, 30616, 2028466, 1119744, 15773340466, 8707129344)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of2
              (Row314SixWithoutFive.Part2.ray243_197 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 29 is Kept at the Middle rank only on its listed classes. -/
theorem not_kept_off_29 (q : ℕ) (off : ¬ (q % 43046721 = 34821528 % 43046721)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨29, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨29, by decide⟩ q = 4672295750962 + 19791209299968 * q := rfl
  rw [hB]
  have hfive : ¬ Row314MiddleOwnOne.FiveDonor (4672295750962 + 19791209299968 * q) := by
    intro five
    unfold Row314MiddleOwnOne.FiveDonor at five
    obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
    exact not_usedC (by decide) used rmem eq
  have himages : ¬ Row314RaisedFiveLower.MiddleImages (4672295750962 + 19791209299968 * q) := by
    intro images
    have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 4672295750962 + 19791209299968 * q := by
      intro x hx; cases hx <;> omega
    exact gen _ images rfl
  have hlegacy : ¬ Row314MiddleLegacy.Legacy (4672295750962 + 19791209299968 * q) := by
    intro legacy
    unfold Row314MiddleLegacy.Legacy at legacy
    obtain ⟨t, eq, keep⟩ := legacy
    have hqu : q = 6 + 27 * ((q - 6) / 27) := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) =
        585100096240690 + 2533274790395904 * ((q - 6) / 27) := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
    rw [hsrc] at keep
    rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep with floor | middle
    · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
      rcases floor with low | ⟨t', eq', -⟩ | ⟨t', eq', -⟩
      · exact not_lowC (by decide) low
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
    · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
      rcases middle with foot | ⟨t', eq', -⟩
      · obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 585100096240690) (s := 2533274790395904)
          (classes := [(1594323, 1289686)]) (by decide) foot
        simp only [List.mem_singleton, Prod.mk.injEq] at mem
        obtain ⟨rfl, rfl⟩ := mem
        apply off
        exact by omega
      · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq'; omega
  intro kept
  have hpar : 4672295750962 + 19791209299968 * q = Row314TariffBottom.parent (16223249135 + 68719476736 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 16223249135 + 68719476736 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, foot⟩ | ⟨t, eq, low⟩
    · exact not_lowC (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]; omega
      rw [hsrc] at low
      exact not_lowC (by decide) low
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, foot⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pinC (a := 4672295750962) (s := 19791209299968)
        (classes := [(129140163, 123852437), (177147, 107199), (3486784401, 2519588465), (3486784401, 1357326998), (3486784401, 2132167976)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 4672295750962) (bs := 19791209299968) (mod := 129140163) (r := 123852437)
            (fc := 19561906) (fs := 10077696) (gc := 2310221974834) (gs := 1190155742208)
            (t0 := 2059553568) (T := 2147483648) (B0 := 20755554773581234) (S := 21641687369515008)
            (c := 2058) (m := 2187) (z0 := 2059553569) (zu := 2147483648)
            (w := q / 129140163) (allclasses := [(129140163, 123852437), (177147, 107199), (3486784401, 2519588465), (3486784401, 1357326998), (3486784401, 2132167976)]) (balls := [(129140163, 123852437, 19561906, 10077696, 2310221974834, 1190155742208), (177147, 107199, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2519588465, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1357326998, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 2132167976, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of18
              (Row314SixWithoutFive.Part18.ray2187_2058 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 4672295750962) (bs := 19791209299968) (mod := 177147) (r := 107199)
            (fc := 5129650) (fs := 3359232) (gc := 9972038962) (gs := 6530347008)
            (t0 := 324883579) (T := 536870912) (B0 := 1091359319980978) (S := 1803473947459584)
            (c := 384) (m := 729) (z0 := 324883580) (zu := 536870912)
            (w := q / 177147) (allclasses := [(129140163, 123852437), (177147, 107199), (3486784401, 2519588465), (3486784401, 1357326998), (3486784401, 2132167976)]) (balls := [(129140163, 123852437, 19561906, 10077696, 2310221974834, 1190155742208), (177147, 107199, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2519588465, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1357326998, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 2132167976, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of8
              (Row314SixWithoutFive.Part8.ray729_384 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 4672295750962) (bs := 19791209299968) (mod := 3486784401) (r := 2519588465)
            (fc := 572259250) (fs := 272097792) (gc := 67582672906546) (gs := 32134205039616)
            (t0 := 1551795121) (T := 2147483648) (B0 := 422240026632732082) (S := 584325558976905216)
            (c := 6090) (m := 59049) (z0 := 1551795123) (zu := 2147483648)
            (w := q / 3486784401) (allclasses := [(129140163, 123852437), (177147, 107199), (3486784401, 2519588465), (3486784401, 1357326998), (3486784401, 2132167976)]) (balls := [(129140163, 123852437, 19561906, 10077696, 2310221974834, 1190155742208), (177147, 107199, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2519588465, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1357326998, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 2132167976, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of31
              (Row314SixWithoutFive.Part31.ray59049_6090 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 4672295750962) (bs := 19791209299968) (mod := 3486784401) (r := 1357326998)
            (fc := 662958514) (fs := 272097792) (gc := 78294074586418) (gs := 32134205039616)
            (t0 := 835967238) (T := 2147483648) (B0 := 227464840307097010) (S := 584325558976905216)
            (c := 25773) (m := 59049) (z0 := 835967240) (zu := 2147483648)
            (w := q / 3486784401) (allclasses := [(129140163, 123852437), (177147, 107199), (3486784401, 2519588465), (3486784401, 1357326998), (3486784401, 2132167976)]) (balls := [(129140163, 123852437, 19561906, 10077696, 2310221974834, 1190155742208), (177147, 107199, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2519588465, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1357326998, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 2132167976, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of33
              (Row314SixWithoutFive.Part33.ray59049_25773 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 4672295750962) (bs := 19791209299968) (mod := 3486784401) (r := 2132167976)
            (fc := 783890866) (fs := 272097792) (gc := 92575943492914) (gs := 32134205039616)
            (t0 := 1313185826) (T := 2147483648) (B0 := 357314964524187058) (S := 584325558976905216)
            (c := 52017) (m := 59049) (z0 := 1313185828) (zu := 2147483648)
            (w := q / 3486784401) (allclasses := [(129140163, 123852437), (177147, 107199), (3486784401, 2519588465), (3486784401, 1357326998), (3486784401, 2132167976)]) (balls := [(129140163, 123852437, 19561906, 10077696, 2310221974834, 1190155742208), (177147, 107199, 5129650, 3359232, 9972038962, 6530347008), (3486784401, 2519588465, 572259250, 272097792, 67582672906546, 32134205039616), (3486784401, 1357326998, 662958514, 272097792, 78294074586418, 32134205039616), (3486784401, 2132167976, 783890866, 272097792, 92575943492914, 32134205039616)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of34
              (Row314SixWithoutFive.Part34.ray59049_52017 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
    · have hqu : q = 6 + 27 * ((q - 6) / 27) := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
      have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) =
          585100096240690 + 2533274790395904 * ((q - 6) / 27) := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
      rw [hsrc] at foot
      obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 585100096240690) (s := 2533274790395904)
        (classes := [(1594323, 1289686)]) (by decide) foot
      simp only [List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      apply off
      exact by omega

/-- Crossed caller cell 31 is Kept at the Middle rank only on its listed classes. -/
theorem not_kept_off_31 (q : ℕ) (off : ¬ (q % 1594323 = 1337211 % 1594323 ∨ q % 43046721 = 30774267 % 43046721 ∨ q % 129140163 = 51152652 % 129140163 ∨ q % 129140163 = 128837448 % 129140163 ∨ q % 1162261467 = 797369382 % 1162261467)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨31, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨31, by decide⟩ q = 3657224613682 + 9895604649984 * q := rfl
  rw [hB]
  have hfive : ¬ Row314MiddleOwnOne.FiveDonor (3657224613682 + 9895604649984 * q) := by
    intro five
    unfold Row314MiddleOwnOne.FiveDonor at five
    obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
    exact not_usedC (by decide) used rmem eq
  have himages : ¬ Row314RaisedFiveLower.MiddleImages (3657224613682 + 9895604649984 * q) := by
    intro images
    have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 3657224613682 + 9895604649984 * q := by
      intro x hx; cases hx <;> omega
    exact gen _ images rfl
  have hlegacy : ¬ Row314MiddleLegacy.Legacy (3657224613682 + 9895604649984 * q) := by
    intro legacy
    unfold Row314MiddleLegacy.Legacy at legacy
    obtain ⟨t, eq, -⟩ := legacy
    simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  intro kept
  have hpar : 3657224613682 + 9895604649984 * q = Row314TariffBottom.parent (12698696575 + 34359738368 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 12698696575 + 34359738368 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, foot⟩ | ⟨t, eq, low⟩
    · exact not_lowC (by decide) low
    · have hsrc : Row314StratifiedPrice.parent (226 + 512 * t) = 6501732646546 + 17592186044416 * q := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
      rw [hsrc] at foot
      obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 6501732646546) (s := 17592186044416)
        (classes := [(1594323, 1337211), (43046721, 30774267), (129140163, 51152652), (129140163, 128837448), (1162261467, 797369382)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact off (Or.inl (hpin))
      · exact off (Or.inr (Or.inl (hpin)))
      · exact off (Or.inr (Or.inr (Or.inl (hpin))))
      · exact off (Or.inr (Or.inr (Or.inr (Or.inl (hpin)))))
      · exact off (Or.inr (Or.inr (Or.inr (Or.inr (hpin)))))
    · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]; omega
      rw [hsrc] at low
      exact not_lowC (by decide) low
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, foot⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pinC (a := 3657224613682) (s := 9895604649984)
        (classes := [(1594323, 706353)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 3657224613682) (bs := 9895604649984) (mod := 1594323) (r := 706353)
            (fc := 53154226) (fs := 30233088) (gc := 51665909554) (gs := 29386561536)
            (t0 := 237856805) (T := 536870912) (B0 := 7191145770118066) (S := 16231265527136256)
            (c := 4974) (m := 6561) (z0 := 237856806) (zu := 536870912)
            (w := q / 1594323) (allclasses := [(1594323, 706353)]) (balls := [(1594323, 706353, 53154226, 30233088, 51665909554, 29386561536)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of24
              (Row314SixWithoutFive.Part24.ray6561_4974 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 32 is Kept at the Middle rank only on its listed classes. -/
theorem not_kept_off_32 (q : ℕ) (off : ¬ (q % 129140163 = 48768888 % 129140163 ∨ q % 3486784401 = 1704207603 % 3486784401 ∨ q % 3486784401 = 2091628092 % 3486784401 ∨ q % 3486784401 = 2866469070 % 3486784401)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨32, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨32, by decide⟩ q = 117780056455474 + 158329674399744 * q := rfl
  rw [hB]
  have hfive : ¬ Row314MiddleOwnOne.FiveDonor (117780056455474 + 158329674399744 * q) := by
    intro five
    unfold Row314MiddleOwnOne.FiveDonor at five
    obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
    exact not_usedC (by decide) used rmem eq
  have himages : ¬ Row314RaisedFiveLower.MiddleImages (117780056455474 + 158329674399744 * q) := by
    intro images
    have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 117780056455474 + 158329674399744 * q := by
      intro x hx; cases hx <;> omega
    exact gen _ images rfl
  have hlegacy : ¬ Row314MiddleLegacy.Legacy (117780056455474 + 158329674399744 * q) := by
    intro legacy
    unfold Row314MiddleLegacy.Legacy at legacy
    obtain ⟨t, eq, -⟩ := legacy
    simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  intro kept
  have hpar : 117780056455474 + 158329674399744 * q = Row314TariffBottom.parent (408958529359 + 549755813888 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 408958529359 + 549755813888 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, foot⟩ | ⟨t, eq, low⟩
    · exact not_lowC (by decide) low
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
    · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]; omega
      rw [hsrc] at low
      exact not_lowC (by decide) low
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, foot⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pinC (a := 117780056455474) (s := 158329674399744)
        (classes := [(1594323, 770624), (59049, 29404), (129140163, 48768888), (1594323, 132341), (3486784401, 1704207603), (3486784401, 2866469070), (3486784401, 2091628092)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 117780056455474) (bs := 158329674399744) (mod := 1594323) (r := 770624)
            (fc := 4710322) (fs := 3359232) (gc := 82411817266) (gs := 58773123072)
            (t0 := 2075995937) (T := 4294967296) (B0 := 6973751988150706) (S := 14427791579676672)
            (c := 293) (m := 729) (z0 := 2075995938) (zu := 4294967296)
            (w := q / 1594323) (allclasses := [(1594323, 770624), (59049, 29404), (129140163, 48768888), (1594323, 132341), (3486784401, 1704207603), (3486784401, 2866469070), (3486784401, 2091628092)]) (balls := [(1594323, 770624, 4710322, 3359232, 82411817266, 58773123072), (59049, 29404, 6018994, 3359232, 3900307762, 2176782336), (1594323, 132341, 40661938, 30233088, 2529497921842, 1880739938304)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of7
              (Row314SixWithoutFive.Part7.ray729_293 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 117780056455474) (bs := 158329674399744) (mod := 59049) (r := 29404)
            (fc := 6018994) (fs := 3359232) (gc := 3900307762) (gs := 2176782336)
            (t0 := 2138773108) (T := 4294967296) (B0 := 7184635071152050) (S := 14427791579676672)
            (c := 577) (m := 729) (z0 := 2138773109) (zu := 4294967296)
            (w := q / 59049) (allclasses := [(1594323, 770624), (59049, 29404), (129140163, 48768888), (1594323, 132341), (3486784401, 1704207603), (3486784401, 2866469070), (3486784401, 2091628092)]) (balls := [(1594323, 770624, 4710322, 3359232, 82411817266, 58773123072), (59049, 29404, 6018994, 3359232, 3900307762, 2176782336), (1594323, 132341, 40661938, 30233088, 2529497921842, 1880739938304)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of10
              (Row314SixWithoutFive.Part10.ray729_577 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · exact off (Or.inl (hqr))
      · rcases comp with six | five | images | legacy
        · exact six_falseC (b := 117780056455474) (bs := 158329674399744) (mod := 1594323) (r := 132341)
            (fc := 40661938) (fs := 30233088) (gc := 2529497921842) (gs := 1880739938304)
            (t0 := 11141159) (T := 134217728) (B0 := 336831681130930) (S := 4057816381784064)
            (c := 2263) (m := 6561) (z0 := 11141160) (zu := 134217728)
            (w := q / 1594323) (allclasses := [(1594323, 770624), (59049, 29404), (129140163, 48768888), (1594323, 132341), (3486784401, 1704207603), (3486784401, 2866469070), (3486784401, 2091628092)]) (balls := [(1594323, 770624, 4710322, 3359232, 82411817266, 58773123072), (59049, 29404, 6018994, 3359232, 3900307762, 2176782336), (1594323, 132341, 40661938, 30233088, 2529497921842, 1880739938304)])
            (by omega) (by decide) (by decide) (by decide) (by decide)
            rfl rfl rfl rfl rfl rfl (by decide) (by intro x hx; cases hx <;> omega)
            (fun z => Row314SixWithoutFive.Selected.of21
              (Row314SixWithoutFive.Part21.ray6561_2263 z)) six
        · exact hfive five
        · exact himages images
        · exact hlegacy legacy
      · exact off (Or.inr (Or.inl (hqr)))
      · exact off (Or.inr (Or.inr (Or.inr (hqr))))
      · exact off (Or.inr (Or.inr (Or.inl (hqr))))
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

/-- Crossed caller cell 34 is Kept at the Middle rank only on its listed classes. -/
theorem not_kept_off_34 (q : ℕ) (off : ¬ (q % 1594323 = 700621 % 1594323 ∨ q % 43046721 = 20814469 % 43046721 ∨ q % 129140163 = 101240827 % 129140163 ∨ q % 129140163 = 120662026 % 129140163 ∨ q % 1162261467 = 998065906 % 1162261467)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨34, by decide⟩ q) := by
  have hB : Original54Crossed.B ⟨34, by decide⟩ q = 35893207157554 + 39582418599936 * q := rfl
  rw [hB]
  have hfive : ¬ Row314MiddleOwnOne.FiveDonor (35893207157554 + 39582418599936 * q) := by
    intro five
    unfold Row314MiddleOwnOne.FiveDonor at five
    obtain ⟨-, rs, used, r, rmem, t, eq⟩ := five
    exact not_usedC (by decide) used rmem eq
  have himages : ¬ Row314RaisedFiveLower.MiddleImages (35893207157554 + 39582418599936 * q) := by
    intro images
    have gen : ∀ x, Row314RaisedFiveLower.MiddleImages x → x ≠ 35893207157554 + 39582418599936 * q := by
      intro x hx; cases hx <;> omega
    exact gen _ images rfl
  have hlegacy : ¬ Row314MiddleLegacy.Legacy (35893207157554 + 39582418599936 * q) := by
    intro legacy
    unfold Row314MiddleLegacy.Legacy at legacy
    obtain ⟨t, eq, -⟩ := legacy
    simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  intro kept
  have hpar : 35893207157554 + 39582418599936 * q = Row314TariffBottom.parent (124629191519 + 137438953472 * q) := by
    unfold Row314TariffBottom.parent; omega
  rw [hpar] at kept
  have reason := Row314MiddleFootprints.kept_reason (h := 124629191519 + 137438953472 * q)
    (by omega) (by omega) kept
  rw [← hpar] at reason
  rcases reason with floor | ⟨middle, comp⟩
  · unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image at floor
    rcases floor with low | ⟨t, eq, foot⟩ | ⟨t, eq, low⟩
    · exact not_lowC (by decide) low
    · have hsrc : Row314StratifiedPrice.parent (226 + 512 * t) = 63810146057874 + 70368744177664 * q := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, Row314TariffBottom.parent] at eq ⊢; omega
      rw [hsrc] at foot
      obtain ⟨m, r, mem, hpin⟩ := foot_pinC (a := 63810146057874) (s := 70368744177664)
        (classes := [(1594323, 700621), (43046721, 20814469), (129140163, 101240827), (129140163, 120662026), (1162261467, 998065906)]) (by decide) foot
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact off (Or.inl (hpin))
      · exact off (Or.inr (Or.inl (hpin)))
      · exact off (Or.inr (Or.inr (Or.inl (hpin))))
      · exact off (Or.inr (Or.inr (Or.inr (Or.inl (hpin)))))
      · exact off (Or.inr (Or.inr (Or.inr (Or.inr (hpin)))))
    · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
        simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent]; omega
      rw [hsrc] at low
      exact not_lowC (by decide) low
  · unfold Row314StratifiedPrice.Middle Row314StratifiedPrice.Image at middle
    rcases middle with foot | ⟨t, eq, foot⟩
    · obtain ⟨m, r, mem, hqr⟩ := foot_pinC (a := 35893207157554) (s := 39582418599936)
        (classes := []) (by decide) foot
      exact absurd mem (by simp)
    · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega

end CollatzConjecture.Row314CrossedH2Kept
