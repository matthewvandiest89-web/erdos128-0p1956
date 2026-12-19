import L38BaseMask
import L38BaseScorePilot

namespace E128.L38Project
open E128.L29 E128.L30 E128.L28 E128.Eight E128.Seven
open E128.L36Base E128.L38Base E128.L38Join
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

/-- Each five-mask stores both orientations as two six-bit fields. -/
def col (s : Bool) (a : ℕ) :=
  ((([838005250211835487654113760539889626735707274926116941806712872842242042303709533007921327895753646299813611869475350388555480634325279812290620384827376393138595394036012910141021881599084001784120621570777095074705870440638709760, 838005250211835487654113784583608915441943968643481174773901916532560468023516102450764505066912578110454742889105937483206635625328816058888487476685326389443346638316694525324190505516561115555958121722794222836728317379095302273, 838005250211835487654113774707460161156741610400652122868236379571628938118332685054556801190120432012580583776347163519752003675678869421347788659610091791149089864113006168550717106750496888767802898745387970895939849325841227842, 838005250211835487654113792382631146008433142713064917507182007001207748241185093000070795992615264831228545396244108798024696440079182535503350352000790129047231204306782311954825203571903341203177758845067495187195990554127769795, 838005250211835487654113805119727753717523469974958611835489894359722201779896565041794235391240413914346819232142082116267726533661729672482330675216043335774304329384783308220490347544960637769796903978954147688508742768768082570, 838005250211835487654113813976908779385998604784044222794361691933171446910793206056787745028769028907084917127257985640252728784646461495487948595871222057355016406235321672044194133592123071393375574811932595757790254231864767243, 838005250211835487654113810273352996529047718081518906197604369784341675092634250562806475772132067121165967235865872584482353448598303018785940949318182870594803183249272387511846210749954480326278715768534292415386943167221498572, 838005250211835487654113815309405039884795747633859729540164396261687960675177658185369625211355191685829060646000889742151485937266219844913233853361957098445573699969580824403118143554051174084248345688145707805971067655839949645, 838005250211835487654113798751179449862978304084824183252208095988292538631843575114953910583135926951074125146340257152593147751736271883236422909111469483763516621795566660413106657694247568690328557163512919077820029880218706570, 838005250211835487654113816583114700655704780083718410733871958540276588661066872213586156730184871231953248658674648103761596878718000266346834763171495005845322596664869054932345061606547225795066681260959540699139810643801043723, 838005250211835487654113816583114700655704781240300833984231082710882511157147208052725754330828430930036001827663724879700613736302386313053648842961824507183820567246871207047715212465377947658455595322338280537387628971071144652, 838005250211835487654113816583114700655704781240300833984231082711807884124344619874799256108008208362018536782844618809720805259647224938835993776865012500485451571681403305877900845986271338472456353911760170740101606885638677325, 838005250211835487654113816583114700655704781240300833984231082711807884124344619874799256120102808305496089389661805386510565949703615597957368909751568053883150566063041010687738415117411722314862920150403417763849015329969236520, 838005250211835487654113816583114700655704781240300833984231082711807884124344619874799256120102808305496089389661805386663221262658778803810800575899562270597094901491346941436258064869750560055168390215267546703469524406277077673, 838005250211835487654113816583114700655704781240300833984231082711807884124344619874799256120102808305496089389661805386663221262658778803810800575899564131304376302111110451283240581995652379416128286699864757809519329390651869802, 838005250211835487654113816583114700655704781240300833984231082711807884124344619874799256120102808305496089389661805386663221262658778803810800575899564131304376302111110451283240581995652749907987130771907327246196955249952565995] : List ℕ).getD (a/64) 0) >>> (12*(a%64)+(if s then 6 else 0))) % 64

def ordCode (r : Fin 12) := ([325702574508064, 322297843091488, 291617711886432, 287042637598816, 185958395845824, 184788052974784, 325669287494720, 322264556078144, 291584424873088, 287009350585472, 185925108832480, 184754765961440] : List ℕ).getD r.val 0

def validCell (a : ℕ) : Prop :=
  (a%2 = 0 → col false a = index0 a ∧ (index0 a < 57 ↔ a ∈ support0)) ∧
  (a%2 = 1 → col false a = index1 a ∧ (index1 a < 34 ↔ a ∈ support1))

theorem support0_eq : support0 = (List.range 1024).filter (fun a => decide (index0 a < 57)) := by
  decide +kernel
theorem support1_eq : support1 = (List.range 1024).filter (fun a => decide (index1 a < 34)) := by
  decide +kernel

theorem col0_eq : ∀ a : Fin 1024, a.val%2 = 0 → col false a.val = index0 a.val := by decide +kernel
theorem col1_eq : ∀ a : Fin 1024, a.val%2 = 1 → col false a.val = index1 a.val := by decide +kernel

theorem allCells : ∀ a : Fin 1024, validCell a.val := by
  intro a
  unfold validCell
  constructor
  · intro h
    refine ⟨col0_eq a h,?_⟩
    rw [support0_eq,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨fun h => ⟨a.isLt,h⟩,fun h => h.2⟩
  · intro h
    refine ⟨col1_eq a h,?_⟩
    rw [support1_eq,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨fun h => ⟨a.isLt,h⟩,fun h => h.2⟩

theorem ordAddr : ∀ r, splitCode (ordCode r) = recipe (fun i => (order r i).val) := by
  decide +kernel

def pass (r : Fin 12) (m : ℕ) := decide (
  col false (project m (ordCode r)) = col (reversed r) m ∧
  project m (ordCode r) % 2 = m % 2)

theorem p0_0 : ∀ i : Fin 256, pass 0 (0 + i.val) = true := by decide +kernel
theorem p0_1 : ∀ i : Fin 256, pass 0 (256 + i.val) = true := by decide +kernel
theorem p0_2 : ∀ i : Fin 256, pass 0 (512 + i.val) = true := by decide +kernel
theorem p0_3 : ∀ i : Fin 256, pass 0 (768 + i.val) = true := by decide +kernel
theorem p1_0 : ∀ i : Fin 256, pass 1 (0 + i.val) = true := by decide +kernel
theorem p1_1 : ∀ i : Fin 256, pass 1 (256 + i.val) = true := by decide +kernel
theorem p1_2 : ∀ i : Fin 256, pass 1 (512 + i.val) = true := by decide +kernel
theorem p1_3 : ∀ i : Fin 256, pass 1 (768 + i.val) = true := by decide +kernel
theorem p2_0 : ∀ i : Fin 256, pass 2 (0 + i.val) = true := by decide +kernel
theorem p2_1 : ∀ i : Fin 256, pass 2 (256 + i.val) = true := by decide +kernel
theorem p2_2 : ∀ i : Fin 256, pass 2 (512 + i.val) = true := by decide +kernel
theorem p2_3 : ∀ i : Fin 256, pass 2 (768 + i.val) = true := by decide +kernel
theorem p3_0 : ∀ i : Fin 256, pass 3 (0 + i.val) = true := by decide +kernel
theorem p3_1 : ∀ i : Fin 256, pass 3 (256 + i.val) = true := by decide +kernel
theorem p3_2 : ∀ i : Fin 256, pass 3 (512 + i.val) = true := by decide +kernel
theorem p3_3 : ∀ i : Fin 256, pass 3 (768 + i.val) = true := by decide +kernel
theorem p4_0 : ∀ i : Fin 256, pass 4 (0 + i.val) = true := by decide +kernel
theorem p4_1 : ∀ i : Fin 256, pass 4 (256 + i.val) = true := by decide +kernel
theorem p4_2 : ∀ i : Fin 256, pass 4 (512 + i.val) = true := by decide +kernel
theorem p4_3 : ∀ i : Fin 256, pass 4 (768 + i.val) = true := by decide +kernel
theorem p5_0 : ∀ i : Fin 256, pass 5 (0 + i.val) = true := by decide +kernel
theorem p5_1 : ∀ i : Fin 256, pass 5 (256 + i.val) = true := by decide +kernel
theorem p5_2 : ∀ i : Fin 256, pass 5 (512 + i.val) = true := by decide +kernel
theorem p5_3 : ∀ i : Fin 256, pass 5 (768 + i.val) = true := by decide +kernel
theorem p6_0 : ∀ i : Fin 256, pass 6 (0 + i.val) = true := by decide +kernel
theorem p6_1 : ∀ i : Fin 256, pass 6 (256 + i.val) = true := by decide +kernel
theorem p6_2 : ∀ i : Fin 256, pass 6 (512 + i.val) = true := by decide +kernel
theorem p6_3 : ∀ i : Fin 256, pass 6 (768 + i.val) = true := by decide +kernel
theorem p7_0 : ∀ i : Fin 256, pass 7 (0 + i.val) = true := by decide +kernel
theorem p7_1 : ∀ i : Fin 256, pass 7 (256 + i.val) = true := by decide +kernel
theorem p7_2 : ∀ i : Fin 256, pass 7 (512 + i.val) = true := by decide +kernel
theorem p7_3 : ∀ i : Fin 256, pass 7 (768 + i.val) = true := by decide +kernel
theorem p8_0 : ∀ i : Fin 256, pass 8 (0 + i.val) = true := by decide +kernel
theorem p8_1 : ∀ i : Fin 256, pass 8 (256 + i.val) = true := by decide +kernel
theorem p8_2 : ∀ i : Fin 256, pass 8 (512 + i.val) = true := by decide +kernel
theorem p8_3 : ∀ i : Fin 256, pass 8 (768 + i.val) = true := by decide +kernel
theorem p9_0 : ∀ i : Fin 256, pass 9 (0 + i.val) = true := by decide +kernel
theorem p9_1 : ∀ i : Fin 256, pass 9 (256 + i.val) = true := by decide +kernel
theorem p9_2 : ∀ i : Fin 256, pass 9 (512 + i.val) = true := by decide +kernel
theorem p9_3 : ∀ i : Fin 256, pass 9 (768 + i.val) = true := by decide +kernel
theorem p10_0 : ∀ i : Fin 256, pass 10 (0 + i.val) = true := by decide +kernel
theorem p10_1 : ∀ i : Fin 256, pass 10 (256 + i.val) = true := by decide +kernel
theorem p10_2 : ∀ i : Fin 256, pass 10 (512 + i.val) = true := by decide +kernel
theorem p10_3 : ∀ i : Fin 256, pass 10 (768 + i.val) = true := by decide +kernel
theorem p11_0 : ∀ i : Fin 256, pass 11 (0 + i.val) = true := by decide +kernel
theorem p11_1 : ∀ i : Fin 256, pass 11 (256 + i.val) = true := by decide +kernel
theorem p11_2 : ∀ i : Fin 256, pass 11 (512 + i.val) = true := by decide +kernel
theorem p11_3 : ∀ i : Fin 256, pass 11 (768 + i.val) = true := by decide +kernel

theorem chunks (r : Fin 12) (b : Fin 4) (i : Fin 256) :
    pass r (256*b.val+i.val) = true := by
  fin_cases r <;> fin_cases b
  · exact p0_0 i
  · exact p0_1 i
  · exact p0_2 i
  · exact p0_3 i
  · exact p1_0 i
  · exact p1_1 i
  · exact p1_2 i
  · exact p1_3 i
  · exact p2_0 i
  · exact p2_1 i
  · exact p2_2 i
  · exact p2_3 i
  · exact p3_0 i
  · exact p3_1 i
  · exact p3_2 i
  · exact p3_3 i
  · exact p4_0 i
  · exact p4_1 i
  · exact p4_2 i
  · exact p4_3 i
  · exact p5_0 i
  · exact p5_1 i
  · exact p5_2 i
  · exact p5_3 i
  · exact p6_0 i
  · exact p6_1 i
  · exact p6_2 i
  · exact p6_3 i
  · exact p7_0 i
  · exact p7_1 i
  · exact p7_2 i
  · exact p7_3 i
  · exact p8_0 i
  · exact p8_1 i
  · exact p8_2 i
  · exact p8_3 i
  · exact p9_0 i
  · exact p9_1 i
  · exact p9_2 i
  · exact p9_3 i
  · exact p10_0 i
  · exact p10_1 i
  · exact p10_2 i
  · exact p10_3 i
  · exact p11_0 i
  · exact p11_1 i
  · exact p11_2 i
  · exact p11_3 i

theorem colTable : ∀ (r : Fin 12) (m : Fin 1024),
    col false (project m.val (ordCode r)) = col (reversed r) m.val ∧
    project m.val (ordCode r) % 2 = m.val % 2 := by
  intro r m
  have h := chunks r ⟨m.val/256,by omega⟩ ⟨m.val%256,by omega⟩
  change pass r (256*(m.val/256)+m.val%256) = true at h
  rw [Nat.div_add_mod] at h
  unfold pass at h
  exact of_decide_eq_true h

theorem col_move (r : Fin 12) {m : ℕ} (hm : m < 1024) :
    col false (permN 5 m (order r)) = col (reversed r) m ∧
    permN 5 m (order r) % 2 = m % 2 := by
  have he := project_eq m (ordCode r) (fun i => (order r i).val)
    (fun i j h => order_inj r i j (Fin.ext h)) (ordAddr r)
  have hc := colTable r ⟨m,hm⟩
  change col false (project m (ordCode r)) = col (reversed r) m ∧
    project m (ordCode r) % 2 = m % 2 at hc
  rw [he] at hc
  exact hc

def sideScore (x i j : ℕ) : ℤ :=
  if x = 0 then (if i < 57 ∧ j < 57 then atPair scores0 i j else 0)
  else (if i < 34 ∧ j < 34 then atPair scores1 i j else 0)
def rule (s : Bool) (a b : ℕ) : ℤ := sideScore (a%2) (col s a) (col s b)

theorem side_symm (x i j : ℕ) : sideScore x i j = sideScore x j i := by
  unfold sideScore atPair
  simp only [and_comm,max_comm,min_comm]

attribute [local irreducible] col sideScore scaled perm8
theorem moved_cell (m : ℕ) (p : Fin 280) (q : Fin 144) (s : Bool) :
    col false (arm (permN 8 m (perm8 (p,q))) s) = col (turn q) (original m p (moved q s)) ∧
    arm (permN 8 m (perm8 (p,q))) s % 2 = original m p (moved q s) % 2 := by
  rw [arm_relabel,← reverse_ok q s]
  exact col_move _ (sub_lt m _)

theorem rule_move (m : ℕ) (u : Choice8) :
    rule false (lMask (permN 8 m (perm8 u))) (rMask (permN 8 m (perm8 u))) = localScore rule m u := by
  rcases u with ⟨p,q⟩
  change _ = rule (turn q) (origL m p) (origR m p)
  unfold rule
  rw [← arm_left,← arm_right,(moved_cell m p q false).1,(moved_cell m p q true).1,
      (moved_cell m p q false).2,move_opposite]
  cases h : moved q false
  · simp only [Bool.not_false,orig_left,orig_right]
  · simp only [Bool.not_true,orig_left,orig_right]
    rw [orig_same,side_symm]

def RawBound : Prop := ∀ m : ℕ, (rule false (lMask m) (rMask m) : ℚ) ≤ scaled m

theorem need_of_raw (h : RawBound) (e : Totals rule) : Need table2 twoTerm := by
  refine need_of_local rule ?_ e
  intro m u
  rw [← rule_move]
  exact h _

#print axioms allCells
#print axioms col_move
#print axioms rule_move
#print axioms need_of_raw
end
end E128.L38Project
