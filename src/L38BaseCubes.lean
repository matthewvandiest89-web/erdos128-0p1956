import L38BaseJoin

/- One integer distinguishes the 410 triangle-free classes of order eight. -/
namespace E128.L38Cubes
open E128.L29 E128.L30 E128.L28 E128.Eight E128.Seven E128.L36Base Finset
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def sum8 (f : Fin 8 → ℕ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
def A (m : ℕ) (i j : Fin 8) := (adjC m i j).toNat
def codeg (m : ℕ) (i j : Fin 8) := sum8 fun t => A m i t * A m j t
def walk (m : ℕ) (i : Fin 8) := sum8 fun j => (codeg m i j)^2
def cube (m : ℕ) := sum8 fun i => (walk m i)^3

theorem sum8_eq (f : Fin 8 → ℕ) : sum8 f = ∑ i, f i := by
  simp [sum8,Fin.sum_univ_succ,Nat.add_assoc] <;> rfl

theorem transport (σ : P8) {f g : Fin 8 → ℕ} (h : ∀ i, f i = g (σ i)) :
    sum8 f = sum8 g := by
  rw [sum8_eq,sum8_eq]
  exact (sum_congr rfl fun i _ => h i).trans (Equiv.sum_comp σ g)

theorem A_perm (m : ℕ) (σ : P8) (i j : Fin 8) :
    A (permN 8 m σ) i j = A m (σ i) (σ j) := by
  unfold A
  by_cases h : i = j
  · subst j
    simp [adjC_self]
  · rw [adjC_permN m σ h]

attribute [local irreducible] permN adjC A sum8
theorem codeg_perm (m : ℕ) (σ : P8) (i j : Fin 8) :
    codeg (permN 8 m σ) i j = codeg m (σ i) (σ j) := by
  unfold codeg
  exact transport σ fun t => congrArg₂ (· * ·) (A_perm m σ i t) (A_perm m σ j t)

theorem walk_perm (m : ℕ) (σ : P8) (i : Fin 8) :
    walk (permN 8 m σ) i = walk m (σ i) := by
  unfold walk
  apply transport σ
  intro j
  rw [codeg_perm]

theorem cube_perm (m : ℕ) (σ : P8) : cube (permN 8 m σ) = cube m := by
  unfold cube
  apply transport σ
  intro i
  rw [walk_perm]

inductive Lookup where
  | leaf
  | fork (left : Lookup) (key value : ℕ) (right : Lookup)

def Lookup.get : Lookup → ℕ → ℕ
  | .leaf, _ => 1
  | .fork l k m r, n => cond (Nat.beq n k) m (cond (Nat.blt n k) (l.get n) (r.get n))

def inverse8 : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 0 .leaf) 2 2097152 (.fork .leaf 4 4227072 .leaf)) 6 8455168 (.fork (.fork .leaf 8 16910400 .leaf) 80 6291456 .leaf)) 82 12615680 (.fork (.fork (.fork .leaf 84 25232384 .leaf) 160 25264128 .leaf) 162 50529280 (.fork (.fork .leaf 266 6324224 .leaf) 268 10552320 .leaf))) 270 19007552 (.fork (.fork (.fork (.fork .leaf 346 25265152 .leaf) 482 10584064 (.fork .leaf 484 21169152 .leaf)) 532 21137472 (.fork (.fork .leaf 562 50498560 .leaf) 698 12682240 .leaf)) 700 25331776 (.fork (.fork (.fork .leaf 810 14680064 .leaf) 812 29392896 .leaf) 814 58786816 (.fork (.fork .leaf 890 58818560 .leaf) 914 21138432 .leaf)))) 1076 58819584 (.fork (.fork (.fork (.fork (.fork .leaf 1080 71402496 .leaf) 1082 42108992 (.fork .leaf 1130 25365568 .leaf)) 1160 38145088 (.fork (.fork .leaf 1278 14712832 .leaf) 1280 27329536 .leaf)) 1296 12749824 (.fork (.fork (.fork .leaf 1298 25499712 .leaf) 1358 52626432 .leaf) 1512 42142784 (.fork (.fork .leaf 1530 27361280 .leaf) 1532 54723584 .leaf))) 1620 117669888 (.fork (.fork (.fork (.fork .leaf 1728 25498816 .leaf) 1746 29459456 (.fork .leaf 1806 14746624 .leaf)) 1808 23201856 (.fork (.fork .leaf 1962 54692864 .leaf) 2048 6389760 .leaf)) 2050 12780544 (.fork (.fork (.fork .leaf 2052 25561152 .leaf) 2058 23266304 .leaf) 2128 25267200 (.fork (.fork .leaf 2274 29526080 .leaf) 2310 44436480 .leaf))))) 2314 25562176 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 2400 19041280 .leaf) 2476 79791104 (.fork .leaf 2478 58886208 .leaf)) 2620 52658176 (.fork (.fork .leaf 2652 25397312 .leaf) 2692 29527040 .leaf)) 2770 159481856 (.fork (.fork (.fork .leaf 2772 184747008 .leaf) 2794 117670912 .leaf) 2858 58821632 (.fork (.fork .leaf 2908 58920000 .leaf) 3070 46303296 .leaf))) 3148 54756352 (.fork (.fork (.fork (.fork .leaf 3286 27596864 .leaf) 3322 46533696 (.fork .leaf 3364 27362304 .leaf)) 3616 117607424 (.fork (.fork .leaf 3914 88310784 .leaf) 3958 23234624 .leaf)) 4030 52595712 (.fork (.fork (.fork .leaf 4088 117672000 .leaf) 4096 25562304 .leaf) 4130 46566400 (.fork (.fork .leaf 4194 14778368 .leaf) 4196 29557760 .leaf)))) 4274 50564096 (.fork (.fork (.fork (.fork (.fork .leaf 4352 31457280 .leaf) 4354 62947328 (.fork .leaf 4412 92441600 .leaf)) 4432 125927424 (.fork (.fork .leaf 4508 58951744 .leaf) 4628 27462720 .leaf)) 4700 172362816 (.fork (.fork (.fork .leaf 4938 14877696 .leaf) 4940 27658304 .leaf) 4994 52659200 (.fork (.fork .leaf 5078 54725696 .leaf) 5190 25398272 .leaf))) 5340 109283392 (.fork (.fork (.fork (.fork .leaf 5406 29756480 .leaf) 5456 31490048 .leaf) 5458 60883968 (.fork (.fork .leaf 5514 29660352 .leaf) 5556 59086912 .leaf)) 5750 60915712 (.fork (.fork (.fork .leaf 5892 109480960 .leaf) 5966 63013888 .leaf) 6198 59053248 (.fork (.fork .leaf 6280 58952704 .leaf) 6420 54757440 .leaf)))))) 6448 23298048 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 6450 46597120 .leaf) 6662 31523840 (.fork .leaf 6730 27364352 .leaf)) 6888 119767040 (.fork (.fork .leaf 6956 56820736 .leaf) 7000 14779392 .leaf)) 7002 27428928 (.fork (.fork (.fork .leaf 7192 29590528 .leaf) 7324 27659328 .leaf) 7390 46566464 (.fork (.fork .leaf 7416 96568320 .leaf) 7444 59149312 .leaf))) 7632 63081472 (.fork (.fork (.fork (.fork .leaf 7806 193036288 .leaf) 7828 23235584 (.fork .leaf 7936 29788224 .leaf)) 7976 31590464 (.fork (.fork .leaf 7990 58922176 .leaf) 8080 29559872 .leaf)) 8174 79922176 (.fork (.fork (.fork .leaf 8176 59148352 .leaf) 8390 29789184 .leaf) 8472 60916736 (.fork (.fork .leaf 8606 59182144 .leaf) 8656 21207104 .leaf)))) 8730 63080512 (.fork (.fork (.fork (.fork (.fork .leaf 8902 121865216 .leaf) 8984 117672960 (.fork .leaf 9110 46337088 .leaf)) 9120 186844160 (.fork (.fork .leaf 9326 27595968 .leaf) 9710 52661248 .leaf)) 9870 59087872 (.fork (.fork (.fork .leaf 9944 23299072 .leaf) 10282 125996032 .leaf) 10386 92507136 (.fork (.fork .leaf 10560 29789248 .leaf) 10590 58952768 .leaf))) 10640 31555584 (.fork (.fork (.fork (.fork .leaf 10642 63112192 .leaf) 10690 27659456 (.fork .leaf 10772 27494464 .leaf)) 10836 89003200 (.fork (.fork .leaf 10862 44469248 .leaf) 11052 59149376 .leaf)) 11090 126060608 (.fork (.fork (.fork .leaf 11370 54761536 .leaf) 11838 46368832 .leaf) 12054 27629632 (.fork (.fork .leaf 12090 60918784 .leaf) 12144 46599232 .leaf))))) 12188 31654912 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 12482 48630784 .leaf) 12742 14846976 (.fork .leaf 12744 29694016 .leaf)) 12756 54892608 (.fork (.fork .leaf 13014 56852480 .leaf) 13198 92703808 .leaf)) 13608 23300160 (.fork (.fork (.fork .leaf 13758 63144960 .leaf) 13862 31852608 .leaf) 14102 251887616 (.fork (.fork .leaf 14140 54758464 .leaf) 14520 31556608 .leaf))) 14562 48694272 (.fork (.fork (.fork (.fork .leaf 14616 63310912 .leaf) 15006 184781824 (.fork .leaf 15110 59087936 .leaf)) 15438 56790016 (.fork (.fork .leaf 15586 96699392 .leaf) 15682 55249984 .leaf)) 15802 63343616 (.fork (.fork (.fork .leaf 15962 59086016 .leaf) 15974 27495424 .leaf) 16194 31623232 (.fork (.fork .leaf 16250 65011712 .leaf) 16252 130056192 .leaf)))) 16556 126061568 (.fork (.fork (.fork (.fork (.fork .leaf 16802 29726784 .leaf) 16848 14909440 (.fork .leaf 16850 29819904 .leaf)) 16928 59640832 (.fork (.fork .leaf 17260 63342656 .leaf) 17500 29789376 .leaf)) 17608 63114304 (.fork (.fork (.fork .leaf 17614 56853504 .leaf) 17756 59184264 .leaf) 17846 109546496 (.fork (.fork .leaf 18400 59149504 .leaf) 18580 251825152 .leaf))) 18596 65044480 (.fork (.fork (.fork (.fork .leaf 18848 31853568 .leaf) 18854 126258176 .leaf) 18938 128024576 (.fork (.fork .leaf 19206 29592640 .leaf) 19314 44407808 .leaf)) 19712 107446272 (.fork (.fork (.fork .leaf 19926 23304256 .leaf) 20396 63146048 .leaf) 20466 63343680 (.fork (.fork .leaf 20654 172395584 .leaf) 20926 46369856 .leaf))))))) 21098 65078272 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 21100 29725888 .leaf) 21208 54991936 (.fork .leaf 21222 59214848 .leaf)) 21948 130122752 (.fork (.fork .leaf 22114 14910464 .leaf) 22116 27691072 .leaf)) 22434 260145152 (.fork (.fork (.fork .leaf 23130 113738752 .leaf) 23178 31624192 .leaf) 23230 27692032 (.fork (.fork .leaf 23268 31853632 .leaf) 23482 29822016 .leaf))) 23552 251888640 (.fork (.fork (.fork (.fork .leaf 23950 61049856 .leaf) 24080 58954944 (.fork .leaf 25076 46505024 .leaf)) 25148 63740928 (.fork (.fork .leaf 25266 31791168 .leaf) 25418 52665344 .leaf)) 25898 92769280 (.fork (.fork (.fork .leaf 26244 27663552 .leaf) 26578 48663552 .leaf) 26800 126322752 (.fork (.fork .leaf 27000 27630592 .leaf) 27368 126291008 .leaf)))) 27608 23301120 (.fork (.fork (.fork (.fork (.fork .leaf 27652 31657024 .leaf) 27938 65110016 (.fork .leaf 28112 31686656 .leaf)) 28114 63374336 (.fork (.fork .leaf 28724 29595712 .leaf) 29774 63281216 .leaf)) 29838 63147072 (.fork (.fork (.fork .leaf 30078 46861376 .leaf) 30294 29824192 .leaf) 30350 31917056 (.fork (.fork .leaf 30444 123961344 .leaf) 30644 61737984 .leaf))) 30944 65209344 (.fork (.fork (.fork (.fork .leaf 31126 44506248 .leaf) 31212 126258240 (.fork .leaf 31240 29727808 .leaf)) 32686 54762560 (.fork (.fork .leaf 32862 46632000 .leaf) 33342 40213504 .leaf)) 33408 31558656 (.fork (.fork (.fork .leaf 33558 65111040 .leaf) 33888 126749696 .leaf) 34522 130253824 (.fork (.fork .leaf 34750 126323712 .leaf) 34752 31687680 .leaf))))) 35378 251889728 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 35496 27692096 .leaf) 35574 59153600 (.fork .leaf 35812 46603328 .leaf)) 35976 61246464 (.fork (.fork .leaf 37146 31885376 .leaf) 38024 61185024 .leaf)) 38074 31790272 (.fork (.fork (.fork .leaf 38866 63376448 .leaf) 39142 56855552 .leaf) 39610 48726016 (.fork (.fork .leaf 40266 59088064 .leaf) 41662 31688768 .leaf))) 41848 63407104 (.fork (.fork (.fork (.fork .leaf 42410 65408000 .leaf) 42512 27630656 (.fork .leaf 42626 63150144 .leaf)) 43850 29793472 (.fork (.fork .leaf 43920 31853760 .leaf) 44348 63638592 .leaf)) 44408 96961536 (.fork (.fork (.fork .leaf 44624 63867904 .leaf) 45424 63282240 .leaf) 46048 14912512 (.fork (.fork .leaf 46050 29825088 .leaf) 46632 31886336 .leaf)))) 47166 65178624 (.fork (.fork (.fork (.fork (.fork .leaf 47524 59217088 .leaf) 47654 48727040 (.fork .leaf 47894 251890688 .leaf)) 47952 132120576 (.fork (.fork .leaf 48444 126782464 .leaf) 49724 93293568 .leaf)) 49904 31757504 (.fork (.fork (.fork .leaf 50392 52927488 .leaf) 51086 126323776 .leaf) 51916 31919168 (.fork (.fork .leaf 52298 23305216 .leaf) 52470 132153344 .leaf))) 52764 63408192 (.fork (.fork (.fork (.fork .leaf 53414 29826112 .leaf) 53618 65241088 .leaf) 54046 31823936 (.fork (.fork .leaf 54872 59186376 .leaf) 55098 126258368 .leaf)) 57584 65471488 (.fork (.fork (.fork .leaf 58290 65113088 .leaf) 58548 29596736 .leaf) 59894 61312000 (.fork (.fork .leaf 59922 55024704 .leaf) 60844 46373952 .leaf)))))) 61018 29799616 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 62358 65242112 .leaf) 63360 31689728 (.fork .leaf 63410 31886400 .leaf)) 64610 58956992 (.fork (.fork .leaf 64624 56859648 .leaf) 65368 115834880 .leaf)) 66258 31922240 (.fork (.fork (.fork .leaf 68644 63409216 .leaf) 68832 132218880 .leaf) 69886 48602112 (.fork (.fork .leaf 71152 31692864 .leaf) 71942 130515968 .leaf))) 72110 65932288 (.fork (.fork (.fork (.fork .leaf 72488 31921344 .leaf) 74088 29797824 (.fork .leaf 74180 63380544 .leaf)) 74232 63151168 (.fork (.fork .leaf 77466 61709312 .leaf) 80052 65440768 .leaf)) 80082 46636096 (.fork (.fork (.fork .leaf 81026 48729088 .leaf) 81920 31948800 .leaf) 81922 63898624 (.fork (.fork .leaf 82856 31689792 .leaf) 85156 31857856 .leaf)))) 87144 63412288 (.fork (.fork (.fork (.fork (.fork .leaf 92232 126848000 .leaf) 93450 31949824 (.fork .leaf 95034 61770752 .leaf)) 96662 31886528 (.fork (.fork .leaf 97890 65244160 .leaf) 98686 59219136 .leaf)) 100146 31824896 (.fork (.fork (.fork .leaf 102602 31823040 .leaf) 102656 126323904 .leaf) 105376 31950912 (.fork (.fork .leaf 107730 132349952 .leaf) 108782 63900736 .leaf))) 108898 31923264 (.fork (.fork (.fork (.fork .leaf 112976 127798272 .leaf) 118098 14916608 .leaf) 118100 29833280 (.fork (.fork .leaf 118712 57121792 .leaf) 119826 65838080 .leaf)) 120050 266338304 (.fork (.fork (.fork .leaf 121466 65503232 .leaf) 125180 31824960 .leaf) 127028 65995776 (.fork (.fork .leaf 131740 63413312 .leaf) 133880 31929536 .leaf))))) 135564 65504256 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 138384 31951872 .leaf) 144590 31693824 (.fork .leaf 145782 65379328 .leaf)) 145810 57515008 (.fork (.fork .leaf 148448 31930432 .leaf) 151570 31955008 .leaf)) 159486 65965056 (.fork (.fork (.fork .leaf 161420 99581952 .leaf) 161760 63904832 .leaf) 165272 31951936 (.fork (.fork .leaf 171586 48733184 .leaf) 172962 131040256 .leaf))) 173624 31890624 (.fork (.fork (.fork (.fork .leaf 173686 31693888 .leaf) 179624 63420480 (.fork .leaf 180144 57392128 .leaf)) 188826 65506304 (.fork (.fork .leaf 192290 65248256 .leaf) 197136 132612096 .leaf)) 199552 31896768 (.fork (.fork (.fork .leaf 201760 31961280 .leaf) 220450 59227328 .leaf) 226514 31954112 (.fork (.fork .leaf 248874 65903616 .leaf) 250994 31955968 .leaf)))) 264470 31894976 (.fork (.fork (.fork (.fork (.fork .leaf 266520 31963200 .leaf) 272384 31952064 (.fork .leaf 279610 48741376 .leaf)) 288742 31956032 (.fork (.fork .leaf 290000 66027520 .leaf) 300732 63421504 .leaf)) 312954 66028544 (.fork (.fork (.fork .leaf 316946 65510400 .leaf) 363064 31962304 .leaf) 394656 66030592 (.fork (.fork .leaf 398502 133136384 .leaf) 432274 31956160 .leaf))) 461486 65780736 (.fork (.fork (.fork (.fork .leaf 518400 31964160 .leaf) 572486 31964224 .leaf) 575066 66034688 (.fork (.fork .leaf 609114 65518592 .leaf) 619164 31960512 .leaf)) 769232 31964352 (.fork (.fork (.fork .leaf 829440 134184960 .leaf) 949584 66042880 .leaf) 1204470 31964608 (.fork (.fork .leaf 1721250 66059264 .leaf) 2097152 31965120 .leaf))))))))

def owner8 (m : ℕ) := inverse8.get (cube m)
def found (m : ℕ) : Bool := Nat.beq (owner8 m) m

theorem c00 : r00.all found = true := by decide +kernel
theorem c01 : r01.all found = true := by decide +kernel
theorem c02 : r02.all found = true := by decide +kernel
theorem c03 : r03.all found = true := by decide +kernel
theorem c04 : r04.all found = true := by decide +kernel
theorem c05 : r05.all found = true := by decide +kernel
theorem c06 : r06.all found = true := by decide +kernel
theorem c07 : r07.all found = true := by decide +kernel
theorem c08 : r08.all found = true := by decide +kernel
theorem c09 : r09.all found = true := by decide +kernel
theorem c10 : r10.all found = true := by decide +kernel
theorem c11 : r11.all found = true := by decide +kernel
theorem c12 : r12.all found = true := by decide +kernel
theorem c13 : r13.all found = true := by decide +kernel
theorem c14 : r14.all found = true := by decide +kernel
theorem c15 : r15.all found = true := by decide +kernel
theorem c16 : r16.all found = true := by decide +kernel
theorem c17 : r17.all found = true := by decide +kernel
theorem c18 : r18.all found = true := by decide +kernel
theorem c19 : r19.all found = true := by decide +kernel
theorem c20 : r20.all found = true := by decide +kernel
theorem c21 : r21.all found = true := by decide +kernel
theorem c22 : r22.all found = true := by decide +kernel
theorem c23 : r23.all found = true := by decide +kernel
theorem c24 : r24.all found = true := by decide +kernel
theorem c25 : r25.all found = true := by decide +kernel
theorem c26 : r26.all found = true := by decide +kernel
theorem c27 : r27.all found = true := by decide +kernel
theorem c28 : r28.all found = true := by decide +kernel
theorem c29 : r29.all found = true := by decide +kernel
theorem c30 : r30.all found = true := by decide +kernel
theorem c31 : r31.all found = true := by decide +kernel
theorem c32 : r32.all found = true := by decide +kernel
theorem c33 : r33.all found = true := by decide +kernel
theorem c34 : r34.all found = true := by decide +kernel
theorem c35 : r35.all found = true := by decide +kernel
theorem c36 : r36.all found = true := by decide +kernel
theorem c37 : r37.all found = true := by decide +kernel
theorem c38 : r38.all found = true := by decide +kernel
theorem c39 : r39.all found = true := by decide +kernel
theorem c40 : r40.all found = true := by decide +kernel

theorem every : checked.all found = true := by
  simp only [checked,List.all_append,Bool.and_self,c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40]

attribute [local irreducible] checked T8 genD cube inverse8
theorem owner_rep (m : ℕ) (hm : m ∈ T8.toList) : owner8 m = m := by
  rw [← cover] at hm
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp every m hm)

theorem locate {m : ℕ} (hm : m ∈ genD 8) :
    owner8 m ∈ T8.toList ∧ ∃ σ : P8, permN 8 (owner8 m) σ = m := by
  obtain ⟨r,hr,τ,hτ,he⟩ := covL8 m hm
  let e : P8 := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  have he' : permN 8 r e = m := he
  rw [← T8_eq] at hr
  have h : owner8 m = r := by
    have hc : cube m = cube r := by rw [← he',cube_perm]
    exact (congrArg inverse8.get hc).trans (owner_rep r hr)
  rw [h]
  exact ⟨hr,e,he'⟩

theorem identify {m r : ℕ} (hm : m ∈ genD 8) (hr : r ∈ T8.toList) :
    cube m = cube r ↔ ∃ σ : P8, permN 8 r σ = m := by
  constructor
  · intro h
    have e : owner8 m = r := (congrArg inverse8.get h).trans (owner_rep r hr)
    rw [← e]
    exact (locate hm).2
  · rintro ⟨σ,rfl⟩
    exact cube_perm r σ

#print axioms cube_perm
#print axioms owner_rep
#print axioms locate
#print axioms identify
end
end E128.L38Cubes
