import L33Hist
import L33Top
import L33Five
import L30Table
import L33BaseMain
namespace E128.L33
open Finset E128.L30
universe u
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
attribute [local irreducible] table E128.L29.R9 E128.L29.OrbitCheck TopBound BaseBound FiveBound
  E128.L27B.GeneralBound E128.L28.symF E128.Eight.genD E128.L29.sq220b
  E128.L27.rows220b E128.L27.blk220b E128.L27.prods E128.L29.cutRows

def topDomain := (univ : Finset P).filter fun σ => σ 7 < σ 8
def fiveDomain := (univ : Finset P).filter fun σ => σ 5 < σ 6 ∧ σ 7 < σ 8
abbrev TopCert (x : Row) := Certificate topDomain
  (L33Top.signature x.mask) L33Top.value x.a
abbrev FiveCert (x : Row) := Certificate fiveDomain
  (fun σ => L33Five.key (E128.Eight.permN 9 x.mask σ)) L33Five.val x.c

theorem fromTop {x : Row} (c : TopCert x) : TopBound x :=
  (L33Top.top_iff x).mpr (sound c)

theorem fromFive {x : Row} (c : FiveCert x) : FiveBound x :=
  (L33Five.five_iff x).mpr (sound c)

theorem from_tables (a : ∀ x ∈ table, TopCert x) (b : ∀ x ∈ table, BaseBound x)
    (c : ∀ x ∈ table, FiveCert x) : E128.L27B.GeneralBound.{u} (1956/10000) :=
  gb_01956_of_table (fun x hx => fromTop (a x hx)) b (fun x hx => fromFive (c x hx))
theorem from_compressed (a : ∀ x ∈ table, TopCert x) (b : Bounds8)
    (c : ∀ x ∈ table, FiveCert x) : E128.L27B.GeneralBound.{u} (1956/10000) :=
  from_tables a (base_of_bounds8 b) c
#print axioms from_compressed
#check from_compressed
#print axioms from_tables
#check from_tables
end
end E128.L33
