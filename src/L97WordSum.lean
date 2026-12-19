import L97WordB00
import L97WordB01
import L97WordB02
import L97WordB03
import L97WordB04
import L97WordB05
import L97WordB06
import L97WordB07
import L97WordB08
import L97WordB09
import L97WordB10
import L97WordB11
import L97WordB12
import L97WordB13
import L97WordB14
import L97WordB15
import L97WordB16
import L81ChartWord

namespace E128.L97
open E128.L36Top (roots)
open E128.L46Odd (Totals7)
open E128.L81Chart (word limit104)
open E128.L78Top (base104 half104)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

def target (k : ℕ) : Totals7 :=
  if k = 94 then B00.t94 else
  if k = 222 then B00.t222 else
  if k = 236 then B00.t236 else
  if k = 1099 then B00.t1099 else
  if k = 1101 then B00.t1101 else
  if k = 1109 then B01.t1109 else
  if k = 1110 then B01.t1110 else
  if k = 1118 then B01.t1118 else
  if k = 1182 then B02.t1182 else
  if k = 1187 then B02.t1187 else
  if k = 1196 then B02.t1196 else
  if k = 1197 then B03.t1197 else
  if k = 1246 then B03.t1246 else
  if k = 1260 then B03.t1260 else
  if k = 3294 then B03.t3294 else
  if k = 3296 then B03.t3296 else
  if k = 3298 then B04.t3298 else
  if k = 3302 then B04.t3302 else
  if k = 3308 then B04.t3308 else
  if k = 3440 then B04.t3440 else
  if k = 3448 then B04.t3448 else
  if k = 3576 then B05.t3576 else
  if k = 7672 then B05.t7672 else
  if k = 33867 then B05.t33867 else
  if k = 33868 then B05.t33868 else
  if k = 33869 then B05.t33869 else
  if k = 33876 then B05.t33876 else
  if k = 33877 then B05.t33877 else
  if k = 33878 then B06.t33878 else
  if k = 33886 then B06.t33886 else
  if k = 33942 then B06.t33942 else
  if k = 33950 then B06.t33950 else
  if k = 33953 then B06.t33953 else
  if k = 33955 then B07.t33955 else
  if k = 33956 then B07.t33956 else
  if k = 33957 then B07.t33957 else
  if k = 33964 then B07.t33964 else
  if k = 33965 then B08.t33965 else
  if k = 34014 then B08.t34014 else
  if k = 34028 then B08.t34028 else
  if k = 34224 then B08.t34224 else
  if k = 34225 then B08.t34225 else
  if k = 34227 then B08.t34227 else
  if k = 35038 then B09.t35038 else
  if k = 35040 then B09.t35040 else
  if k = 35042 then B09.t35042 else
  if k = 35046 then B09.t35046 else
  if k = 35052 then B10.t35052 else
  if k = 35128 then B10.t35128 else
  if k = 35184 then B10.t35184 else
  if k = 35185 then B10.t35185 else
  if k = 35192 then B10.t35192 else
  if k = 35320 then B11.t35320 else
  if k = 36062 then B11.t36062 else
  if k = 36064 then B11.t36064 else
  if k = 36066 then B11.t36066 else
  if k = 36068 then B11.t36068 else
  if k = 36070 then B12.t36070 else
  if k = 36076 then B12.t36076 else
  if k = 36208 then B12.t36208 else
  if k = 36216 then B12.t36216 else
  if k = 36272 then B12.t36272 else
  if k = 36274 then B13.t36274 else
  if k = 36280 then B13.t36280 else
  if k = 36344 then B13.t36344 else
  if k = 39416 then B13.t39416 else
  if k = 40440 then B13.t40440 else
  if k = 101598 then B13.t101598 else
  if k = 101600 then B13.t101600 else
  if k = 101602 then B14.t101602 else
  if k = 101606 then B14.t101606 else
  if k = 101612 then B14.t101612 else
  if k = 101688 then B14.t101688 else
  if k = 101736 then B14.t101736 else
  if k = 101740 then B14.t101740 else
  if k = 101744 then B14.t101744 else
  if k = 101752 then B14.t101752 else
  if k = 101880 then B15.t101880 else
  if k = 102998 then B15.t102998 else
  if k = 103864 then B15.t103864 else
  if k = 103928 then B15.t103928 else
  if k = 103940 then B15.t103940 else
  if k = 103948 then B15.t103948 else
  if k = 104020 then B15.t104020 else
  if k = 104096 then B15.t104096 else
  if k = 104104 then B15.t104104 else
  if k = 104108 then B16.t104108 else
  if k = 105976 then B16.t105976 else
  if k = 106208 then B16.t106208 else
  if k = 237048 then B16.t237048 else
  if k = 237168 then B16.t237168 else
  (0,0)

private theorem checked : roots.all (fun k => decide ((target k).1 ≤ limit104)) = true := by
  decide +kernel

private theorem split_rows :
    roots.map target =
      (B00.rows ++ (B01.rows ++ (B02.rows ++ (B03.rows ++ (B04.rows ++ (B05.rows ++ (B06.rows ++ (B07.rows ++ (B08.rows ++ (B09.rows ++ (B10.rows ++ (B11.rows ++ (B12.rows ++ (B13.rows ++ (B14.rows ++ (B15.rows ++ B16.rows)))))))))))))))) := by
  rfl

private theorem sum_test :
    (base104-1)*((word : ℤ)-(B00.subtotal + (B01.subtotal + (B02.subtotal + (B03.subtotal + (B04.subtotal + (B05.subtotal + (B06.subtotal + (B07.subtotal + (B08.subtotal + (B09.subtotal + (B10.subtotal + (B11.subtotal + (B12.subtotal + (B13.subtotal + (B14.subtotal + (B15.subtotal + B16.subtotal)))))))))))))))).2) =
      (base104^1897-1)*half104 := by decide +kernel

attribute [local irreducible] target roots word
theorem bounded (k : ℕ) (hk : k ∈ roots) : (target k).1 ≤ limit104 :=
  of_decide_eq_true (List.all_eq_true.mp checked k hk)

theorem equation :
    (base104-1)*((word : ℤ)-(roots.map target).sum.2) =
      (base104^1897-1)*half104 := by
  rw [split_rows]
  simp only [List.sum_append,B00.complete,B01.complete,B02.complete,B03.complete,B04.complete,B05.complete,B06.complete,B07.complete,B08.complete,B09.complete,B10.complete,B11.complete,B12.complete,B13.complete,B14.complete,B15.complete,B16.complete]
  exact sum_test

#print axioms bounded
#print axioms equation
end
end E128.L97
