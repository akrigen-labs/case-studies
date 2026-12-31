import Init
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Neon

def Fits (R x : Int) := 0 ≤ x ∧ x < R
instance (R x : Int) : Decidable (Fits R x) := by unfold Fits; infer_instance

variable {p a b : Int}

theorem residue (hp : 0 < p) (x : Int) : Fits p (x%p) :=
  ⟨Int.emod_nonneg x (Int.ne_of_gt hp), Int.emod_lt_of_pos x hp⟩

theorem mul_congr {c d : Int} (h : a%p = b%p) (g : c%p = d%p) :
    a*c%p = b*d%p := by
  rw [Int.mul_emod, Int.mul_emod b, h, g]

-- Constants are specialized so linear integer proofs also check every shift.
abbrev halfRadix : Int := 2147483648
abbrev R : Int := 4294967296
abbrev P : Int := 8380417
abbrev Pinv : Int := 58728449
def lane (x : Int) := -halfRadix ≤ x ∧ x < halfRadix
def low (x : Int) := (x + halfRadix) % R - halfRadix
def fixup (x : Int) := if x < 0 then x + P else x
def qrd (x : Int) := (x + halfRadix/2) / halfRadix
def scalarRound (x : Int) := (x + halfRadix/2 + halfRadix*halfRadix) / halfRadix - halfRadix

def Band (d x : Int) := -d ≤ x ∧ x ≤ d
variable {a b x y d e w u : Int}

theorem band_mul (hx : Band d x) (hy : Band e y) : Band (d*e) (x*y) := by
  have he : 0 ≤ e := by
    apply Int.le_of_not_gt
    intro h
    exact Int.not_le_of_gt (Int.lt_trans h (Int.neg_pos_of_neg h)) (Int.le_trans hy.1 hy.2)
  have pos (v : Int) (l : 0 ≤ v) (h : v ≤ d) : Band (d*e) (v*y) := by
    have p := Int.mul_le_mul_of_nonneg_right h he
    have m := Int.mul_le_mul_of_nonneg_left hy.1 l
    rw [Int.mul_neg] at m
    exact ⟨Int.le_trans (Int.neg_le_neg p) m,
      Int.le_trans (Int.mul_le_mul_of_nonneg_left hy.2 l) p⟩
  cases Int.le_total 0 x with
  | inl h => exact pos x h hx.2
  | inr h =>
    have r := Int.neg_le_neg hx.1
    rw [Int.neg_neg] at r
    have t := pos (-x) (Int.neg_nonneg_of_nonpos h) r
    rw [Int.neg_mul] at t
    have u := Int.neg_le_neg t.2
    rw [Int.neg_neg] at u
    exact ⟨u,Int.le_of_neg_le_neg t.1⟩

theorem band {n : Int} (hx : Fits n x) : Band (n-1) x :=
  ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.le_trans hx.1 (Int.le_sub_one_of_lt hx.2))) hx.1,
    Int.le_sub_one_of_lt hx.2⟩

theorem strict (h : Band (d-1) x) : -d < x ∧ x < d :=
  ⟨Int.lt_of_lt_of_le (Int.neg_lt_neg (Int.sub_lt_self _ (by decide))) h.1,
   Int.lt_of_le_of_lt h.2 (Int.sub_lt_self _ (by decide))⟩

theorem round_ok (ha : lane a) (hb : Band (halfRadix-1) b) :
    ¬ (a = -halfRadix ∧ b = -halfRadix) ∧ 0 ≤ a*b+halfRadix/2+halfRadix*halfRadix ∧ a*b+halfRadix/2+halfRadix*halfRadix < 2*halfRadix*halfRadix ∧
    lane (qrd (a*b)) ∧ scalarRound (a*b) = qrd (a*b) := by
  have h := band_mul (show Band halfRadix a from ⟨ha.1,Int.le_of_lt ha.2⟩) hb
  have l := Int.add_le_add_right h.1 (halfRadix/2)
  have r := Int.add_le_add_right h.2 (halfRadix/2)
  refine ⟨fun f => Int.ne_of_gt (strict hb).1 f.2,
    Int.le_trans (by decide) (Int.add_le_add_right l (halfRadix*halfRadix)),
    Int.lt_of_le_of_lt (Int.add_le_add_right r (halfRadix*halfRadix)) (by decide),
    ⟨(Int.le_ediv_iff_mul_le (by decide : 0 < halfRadix)).mpr (Int.le_trans (by decide) l),
     (Int.ediv_lt_iff_lt_mul (by decide : 0 < halfRadix)).mpr (Int.lt_of_le_of_lt r (by decide))⟩,?_⟩
  rw [scalarRound,Int.add_mul_ediv_right _ _ (by decide : halfRadix ≠ 0),Int.add_sub_cancel]
  rfl

theorem fix_ok (hx : -P ≤ x ∧ x < P) :
    lane x ∧ low x = x ∧ Fits P (fixup x) ∧ fixup x = x%P := by
  have a := Int.add_le_add_right hx.1 halfRadix
  have b := Int.add_le_add_right (Int.le_of_lt hx.2) halfRadix
  have eq : fixup x = x%P := by
    unfold fixup
    split
    · rename_i h
      have hi := Int.add_lt_add_right h P
      rw [Int.zero_add] at hi
      exact (Int.emod_eq_of_lt (Int.le_trans (by decide) (Int.add_le_add_right hx.1 P)) hi).symm.trans
        (Int.add_emod_right _ _)
    · exact (Int.emod_eq_of_lt (Int.le_of_not_gt ‹_›) hx.2).symm
  refine ⟨⟨Int.le_trans (by decide) hx.1,Int.lt_trans hx.2 (by decide)⟩,?_,
    eq.symm ▸ residue (by decide : 0 < P) x,eq⟩
  rw [low,Int.emod_eq_of_lt (Int.le_trans (by decide) a) (Int.lt_of_le_of_lt b (by decide : P+halfRadix < R)),
      Int.add_sub_cancel]

def center (w : Int) := if w > P/2 then w-P else w
def recip (w u : Int) := (u+1)/2 - (if w > P/2 then halfRadix else 0)

theorem two_div (t : Int) : t/P/2 = t/(P*2) := by
  have f (a : Int) : a ≤ t/P/2 ↔ a ≤ t/(P*2) := by
    rw [Int.le_ediv_iff_mul_le (by decide : (0:Int) < 2), Int.le_ediv_iff_mul_le (by decide : 0 < P),
        Int.le_ediv_iff_mul_le (by decide : 0 < P*2),Int.mul_assoc,Int.mul_comm P]
  exact Int.le_antisymm ((f _).mp (Int.le_refl _)) ((f _).mpr (Int.le_refl _))

theorem pair_ok (hw : Fits P w) (hu : u = w*R/P) :
    Band (halfRadix-1) (center w) ∧ Band (halfRadix-1) (recip w u) ∧
    Band P (R*center w-2*P*recip w u) := by
  have hv : (u+1)/2 = (w*R+P)/(2*P) := by
    rw [Int.mul_comm 2 P,← two_div,hu]
    rw [← Int.add_mul_ediv_right _ 1 (by decide : P ≠ 0),Int.one_mul]
  have z : 0 ≤ (u+1)/2 := by
    rw [hv]; exact Int.ediv_nonneg (Int.add_nonneg (Int.mul_nonneg hw.1 (by decide)) (by decide)) (by decide)
  have zh : (u+1)/2 < halfRadix := by
    rw [hv]; apply (Int.ediv_lt_iff_lt_mul (by decide : 0 < 2*P)).mpr
    exact Int.lt_of_le_of_lt (Int.add_le_add_right (Int.mul_le_mul_of_nonneg_right
      (band hw).2 (by decide : 0 ≤ R)) P) (by decide)
  have e : Band P (R*w-2*P*((u+1)/2)) := by
    rw [hv,Int.mul_comm R w]
    have h := residue (by decide : 0 < 2*P) (w*R+P)
    have eq : w*R-2*P*((w*R+P)/(2*P)) = (w*R+P)%(2*P)-P := by
      rw [Int.emod_def, Int.sub_sub, Int.add_comm (2*P*_),
        ← Int.sub_sub,Int.add_sub_cancel]
    rw [eq]
    exact ⟨Int.le_trans (by decide) (Int.sub_le_sub_right h.1 P),
      Int.le_trans (Int.sub_le_sub_right (Int.le_of_lt h.2) P) (by decide)⟩
  unfold center recip
  split
  · rename_i high
    have l : 1 ≤ (u+1)/2 := by
      rw [hv]; apply (Int.le_ediv_iff_mul_le (by decide : 0 < 2*P)).mpr
      exact Int.le_trans (by decide) (Int.add_le_add_right (Int.mul_le_mul_of_nonneg_right
        (Int.add_one_le_iff.mpr high) (by decide : 0 ≤ R)) P)
    refine ⟨⟨Int.le_trans (by decide) (Int.sub_le_sub_right hw.1 P),
      Int.le_trans (Int.sub_le_sub_right (Int.le_of_lt hw.2) P) (by decide)⟩,
      ⟨Int.le_trans (by decide) (Int.sub_le_sub_right l halfRadix),
      Int.le_trans (Int.sub_le_sub_right (Int.le_of_lt zh) halfRadix) (by decide)⟩,?_⟩
    rw [Int.mul_sub,Int.mul_sub,show R*P = 2*P*halfRadix by decide,
        Int.sub_sub,Int.add_comm (2*P*halfRadix),Int.sub_add_cancel]
    exact e
  · rw [Int.sub_zero]
    exact ⟨⟨Int.le_trans (by decide) hw.1, Int.le_trans (band hw).2 (by decide)⟩,band ⟨z,zh⟩,e⟩

def residual (x w u : Int) := x*center w - qrd (x*recip w u)*P

theorem half_error (t : Int) : Band halfRadix (2*(t-halfRadix*qrd t)) := by
  have m := residue (by decide : 0 < halfRadix) (t+halfRadix/2)
  have e : t-halfRadix*qrd t = (t+halfRadix/2)%halfRadix-halfRadix/2 := by
    rw [qrd,Int.emod_def,Int.sub_sub,Int.add_comm (halfRadix*_),
      ← Int.sub_sub, Int.add_sub_cancel]
  rw [e]
  exact ⟨Int.le_trans (by decide) (Int.mul_le_mul_of_nonneg_left
    (Int.sub_le_sub_right m.1 (halfRadix/2)) (by decide : (0:Int) ≤ 2)),
    Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (Int.sub_le_sub_right (Int.le_of_lt m.2) (halfRadix/2)) (by decide : (0:Int) ≤ 2)) (by decide)⟩

def signedLow (t : Int) :=
  let u := t%R
  if u < halfRadix then u else u-R

theorem low_ok (t : Int) : lane (signedLow t) ∧ signedLow t % R = t%R := by
  have r := residue (by decide : 0 < R) t
  unfold signedLow
  dsimp only
  split
  · exact ⟨⟨Int.le_trans (by decide) r.1,‹_›⟩,Int.emod_emod _ _⟩
  · exact ⟨⟨Int.le_trans (by decide) (Int.sub_le_sub_right (Int.le_of_not_gt (show ¬ t%R < halfRadix from ‹_›)) R),
        Int.lt_of_le_of_lt (Int.sub_le_sub_right (Int.le_of_lt r.2) R) (by decide)⟩,
       by rw [Int.sub_emod_right,Int.emod_emod]⟩

def factor (t : Int) := signedLow (t%R*Pinv)
def delta (t : Int) := qrd t - qrd (factor t * P)

theorem factor_ok (t : Int) : lane (factor t) ∧ R ∣ t-factor t*P := by
  have f := low_ok (t%R*Pinv)
  have h : factor t*P % R = t%R := by
    rw [factor,mul_congr f.2 (show P%R=P%R from rfl),Int.mul_assoc]
    have eq := mul_congr (p:=R) (a:=t%R) (b:=t) (Int.emod_emod _ _)
      (by decide : Pinv*P%R = 1%R)
    exact eq.trans (by rw [Int.mul_one])
  exact ⟨f.1,Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod,h,Int.sub_self,Int.zero_emod])⟩

theorem shift_ok {t m z : Int} (he : t - m*P = z*R) :
    qrd t - qrd (m*P) = z*2 := by
  have e := Int.sub_eq_iff_eq_add.mp he
  rw [e,Int.add_comm (z*R), qrd,qrd,Int.add_right_comm,show z*R = z*2*halfRadix by rw [Int.mul_assoc]; rfl,
    Int.add_mul_ediv_right _ _ (by decide : halfRadix ≠ 0),Int.add_comm,Int.add_sub_cancel]

theorem half_exact (z : Int) : (z*2).tdiv 2 = z := by
  have pos (n : Nat) : ((n:Int)*2).tdiv 2 = (n:Int) := by
    change ((n*2:Nat)/2:Nat) = (n:Int)
    rw [Nat.mul_div_cancel _ (by decide)]
  cases z with
  | ofNat n => exact pos n
  | negSucc n =>
    change (-((n+1:Nat):Int)*2).tdiv 2 = -((n+1:Nat):Int)
    rw [Int.neg_mul,Int.neg_tdiv,pos]

-- The low half of a product can be taken before MLS or MUL. Both
-- branches use the same two's-complement representative.
theorem wrap (x : Int) : low x = signedLow x := by
  have h := low_ok x
  have l := Int.add_le_add_right h.1.1 halfRadix
  have r := Int.add_lt_add_right h.1.2 halfRadix
  rw [low,Int.add_emod,← h.2,← Int.add_emod,
    Int.emod_eq_of_lt (Int.le_trans (by decide) l)
      (Int.lt_of_lt_of_le r (by decide : halfRadix+halfRadix ≤ R)),Int.add_sub_cancel]

theorem packed_low (x y : Int) :
    low (low x - y) = low (x-y) ∧ low (low x * Pinv) = factor x := by
  have h : low x % R = x%R := by rw [wrap]; exact (low_ok x).2
  have eq (a b : Int) (he : a%R=b%R) : low a = low b := by
    rw [low,low,Int.add_emod,he,← Int.add_emod]
  exact ⟨eq _ _ (by rw [Int.sub_emod,h,← Int.sub_emod]),
    (eq _ _ (mul_congr (h.trans (Int.emod_emod x R).symm)
      (show Pinv%R=Pinv%R from rfl))).trans (wrap _)⟩

theorem inverse_wide (t : Int) :
    -(2*halfRadix*halfRadix) ≤ t%R*Pinv ∧ t%R*Pinv < 2*halfRadix*halfRadix := by
  have h := band_mul (band (residue (by decide : 0<R) t))
    (show Band halfRadix Pinv from ⟨by decide,by decide⟩)
  exact ⟨Int.le_trans (by decide) h.1,Int.lt_of_le_of_lt h.2 (by decide)⟩

-- C99 truncates towards zero. The bias makes the dividend nonnegative.
theorem c_round (ha : lane a) (hb : Band (halfRadix-1) b) :
    (a*b+halfRadix/2+halfRadix*halfRadix).tdiv halfRadix - halfRadix = qrd (a*b) := by
  have pos (n : Int) (hn : 0 ≤ n) : n.tdiv halfRadix = n/halfRadix := by
    cases n with
    | ofNat n => rfl
    | negSucc n => exact False.elim (Int.not_le_of_gt (Int.negSucc_lt_zero n) hn)
  have z := round_ok ha hb
  rw [pos _ z.2.1]
  exact z.2.2.2.2

variable {l k x y a b w u e : Int}

-- Uniform error E on the reciprocal, sharpened for the weight one.
def shrink (d err : Int) := (d*err + P*halfRadix)/R
def oneErr : Int := 4193792
def bar (v : Int) := residual v 1 (R/P)

theorem bandWiden (hx : Band l x) (hl : l ≤ k) : Band k x :=
  ⟨Int.le_trans (Int.neg_le_neg hl) hx.1, Int.le_trans hx.2 hl⟩

theorem shrink_ok (hx : Band l x)
    (he : Band e (R*center w-2*P*recip w u)) :
    Band (shrink l e) (residual x w u) := by
  have left := band_mul hx he
  have right := band_mul (show Band P P from ⟨by decide,Int.le_refl _⟩)
    (half_error (x*recip w u))
  have eq : x*(R*center w-2*P*recip w u)+P*(2*(x*recip w u-halfRadix*qrd (x*recip w u))) =
      R*residual x w u := by
    rw [residual,Int.mul_sub,Int.mul_left_comm P 2,Int.mul_sub P,Int.mul_sub 2,
        Int.mul_sub R,Int.mul_left_comm x R,Int.mul_left_comm x (2*P),
        ← Int.mul_assoc 2 P, ← Int.mul_assoc 2 P, ← Int.mul_assoc (2*P) halfRadix,
        show 2*P*halfRadix = R*P by decide, Int.mul_assoc R P, Int.mul_comm P (qrd _),
        ← Int.add_sub_assoc, Int.sub_add_cancel]
  have i := Int.add_le_add left.1 right.1
  have j := Int.add_le_add left.2 right.2
  rw [eq,← Int.neg_add] at i
  rw [eq] at j
  have lower := Int.neg_le_neg i
  rw [Int.neg_neg,← Int.mul_neg,Int.mul_comm R] at lower
  rw [Int.mul_comm R] at j
  have ht := Int.neg_le_neg ((Int.le_ediv_iff_mul_le (by decide : 0 < R)).mpr lower)
  rw [Int.neg_neg] at ht
  exact ⟨ht,
    (Int.le_ediv_iff_mul_le (by decide : 0 < R)).mpr j⟩

theorem narrow (hl : l < halfRadix) : shrink l P < P := by
  apply (Int.ediv_lt_iff_lt_mul (by decide : 0 < R)).mpr
  exact Int.lt_of_le_of_lt (Int.add_le_add_right (Int.mul_le_mul_of_nonneg_right
    (Int.le_sub_one_of_lt hl) (by decide : 0 ≤ P)) (P*halfRadix)) (by decide)

theorem laneBand (hl : l < halfRadix) (hx : Band l x) : lane x :=
  ⟨Int.le_trans (Int.neg_le_neg (Int.le_of_lt hl)) hx.1, Int.lt_of_le_of_lt hx.2 hl⟩

-- Store to an unsigned slot and reload with signed interpretation.
theorem reload (hl : l < halfRadix) (hx : Band l x) :
    signedLow (x%R) = x := by
  have h := laneBand hl hx
  have a := Int.add_le_add_right h.1 halfRadix
  have b := Int.add_lt_add_right h.2 halfRadix
  rw [← wrap,low,Int.add_emod,Int.emod_emod,← Int.add_emod,
    Int.emod_eq_of_lt (Int.le_trans (by decide) a)
      (Int.lt_of_lt_of_le b (by decide : halfRadix+halfRadix ≤ R)),Int.add_sub_cancel]

theorem signed_tw (hl : l < halfRadix) (hx : Band l x)
    (hw : Fits P w) (hu : u = w*R/P) :
    let z := residual x w u
    Band (shrink l P) z ∧ Band (P-1) z ∧ low z = z ∧
    z%P = (x*w)%P ∧
    lane (qrd (x*recip w u)) ∧
    (x*recip w u + halfRadix/2 + halfRadix*halfRadix).tdiv halfRadix - halfRadix =
      qrd (x*recip w u) := by
  have h := pair_ok hw hu
  have r := shrink_ok hx h.2.2
  have g := bandWiden r (Int.le_sub_one_of_lt (narrow hl))
  have t := strict g
  have m := laneBand hl hx
  refine ⟨r,g,(fix_ok ⟨Int.le_of_lt t.1,t.2⟩).2.1,?_,
    (round_ok m h.2.1).2.2.2.1,c_round m h.2.1⟩
  rw [residual,Int.sub_mul_emod_self_right]
  exact mul_congr rfl (by unfold center; split; exact Int.sub_emod_right _ _; rfl)

theorem bar_ok (hl : l < halfRadix) (hx : Band l x) :
    Band (shrink l oneErr) (bar x) ∧ (bar x)%P = x%P := by
  have h := signed_tw hl hx (w:=1) (u:=R/P) (by decide) (by rw [Int.one_mul])
  have eq := h.2.2.2.1
  rw [Int.mul_one] at eq
  exact ⟨shrink_ok hx (by unfold Band; decide),eq⟩

-- Standard coefficient slots. A degree-two bin uses slots 2*i and 2*i+1.
abbrev N : Nat := 256
abbrev D : Nat := 1
abbrev K : Nat := 8
abbrev M : Nat := N/D
abbrev L : Nat := 4
abbrev Z : Nat := 1753
abbrev invM : Int := 8347681
abbrev invR : Int := 8265825
abbrev mont : Bool := true
abbrev positive : Bool := false
def scale := invM * (if mont then R else 1) % P
theorem parameters : M = 2^K ∧ N = D*M ∧ (D = 1 ∨ D = 2) ∧
    Z^M % P.toNat = P.toNat-1 ∧ (M:Int)*invM%P = 1 ∧ R*invR%P = 1 ∧
    P*Pinv%R = 1 ∧ 2*P < halfRadix ∧ L*32 = 128 ∧
    M%L = 0 ∧ N < 65536 := by decide +kernel

def brv : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i => i%2 * 2^k + brv k (i/2)
def root (i : Nat) : Int := (Z^i % P.toNat : Nat)
def gamma (i : Nat) := root (2*brv K i+1)
-- The g groups at one level consume zetas[g..2*g) in opposite orders.
def zeta (rev : Bool) (g j : Nat) :=
  let w := root (brv K (if rev then 2*g-1-j else g+j))
  if rev then (-w)%P else w%P

structure Cut where
  lhs : Bool
  rhs : Bool
  start : Int
  peak : Int
  norm : Bool

def forward : List Cut := [⟨false, false, 8380416, 12586976, false⟩, ⟨false, false, 12586976, 16801744, false⟩, ⟨false, false, 16801744, 21024736, false⟩, ⟨false, false, 21024736, 25255968, false⟩, ⟨false, false, 25255968, 29495456, false⟩, ⟨false, false, 29495456, 33743216, false⟩, ⟨false, false, 33743216, 37999264, false⟩, ⟨false, false, 37999264, 42263617, true⟩]
def inverse : List Cut := [⟨false, false, 8380416, 16760832, false⟩, ⟨false, false, 16760832, 33521664, false⟩, ⟨false, false, 33521664, 67043328, false⟩, ⟨false, false, 67043328, 134086656, false⟩, ⟨false, false, 134086656, 268173312, false⟩, ⟨false, false, 268173312, 536346624, false⟩, ⟨false, false, 536346624, 1072693248, false⟩, ⟨false, false, 1072693248, 2145386496, false⟩]
def mag (f : Bool) (d : Int) := if f then shrink d oneErr else d
def pre (f : Bool) (x : Int) := if f then bar x else x
def tw (x w : Int) := residual x w (w*R/P)
def rel (d x a : Int) := Band d x ∧ x%P = a%P

theorem prod_tw (hx : rel l x a) (hl : l < halfRadix) (hw : Fits P w) :
    rel (shrink l P) (tw x w) (a*w) := by
  have t := signed_tw hl hx.1 hw rfl
  refine ⟨t.1,?_⟩
  rw [tw,t.2.2.2.1]
  exact mul_congr hx.2 rfl

theorem folded (f : Bool) (hl : l < halfRadix) (hx : rel l x a) :
    rel (mag f l) (pre f x) a := by
  cases f
  · exact hx
  have h := bar_ok hl hx.1
  exact ⟨h.1,h.2.trans hx.2⟩

theorem pm (hx : rel l x a) (hy : rel k y b) :
    rel (l+k) (x+y) (a+b) ∧ rel (l+k) (x-y) (a-b) := by
  obtain ⟨⟨x1,x2⟩,x3⟩ := hx
  obtain ⟨⟨y1,y2⟩,y3⟩ := hy
  exact ⟨⟨⟨by rw [Int.neg_add]; exact Int.add_le_add x1 y1,Int.add_le_add x2 y2⟩,by rw [Int.add_emod,x3,y3,← Int.add_emod]⟩,
         ⟨⟨by rw [Int.neg_add,← Int.sub_eq_add_neg]; exact Int.sub_le_sub x1 y2,
            by rw [← Int.sub_neg]; exact Int.sub_le_sub x2 y1⟩,by rw [Int.sub_emod,x3,y3,← Int.sub_emod]⟩⟩

def safe (rev : Bool) (c : Cut) :=
  let i := mag c.lhs c.start
  let j := mag c.rhs c.start
  decide (c.start < halfRadix ∧ i < halfRadix ∧ j < halfRadix ∧
    c.peak = i + (if rev then j else shrink j P) ∧ c.peak < halfRadix ∧
    shrink c.peak P ≤ c.peak)

-- Machine CT/GS. The negative inverse zeta accounts for the order of subtraction.
def gate (rev : Bool) (c : Cut) (ww x y : Int) :=
  let u := pre c.lhs x
  let v := pre c.rhs y
  let t := if rev then v else tw v ww
  (u+t, if rev then tw (u-t) ww else u-t)
def specGate (rev : Bool) (ww a b : Int) :=
  if rev then (a+b, (a-b)*ww) else (a+b*ww, a-b*ww)

theorem butterfly (rev : Bool) (c : Cut) (hs : safe rev c = true)
    (hw : Fits P w) (hx : rel c.start x a) (hy : rel c.start y b) :
    let r := gate rev c w x y
    let s := specGate rev w a b
    c.peak < halfRadix ∧ rel c.peak r.1 s.1 ∧ rel c.peak r.2 s.2 := by
  unfold safe at hs
  simp only [decide_eq_true_eq] at hs
  obtain ⟨h,_,j,eq,small,sh⟩ := hs
  have u := folded c.lhs h hx
  have v := folded c.rhs h hy
  cases rev
  · exact ⟨small,by rw [eq]; exact (pm u (prod_tw v j hw)).1,
                 by rw [eq]; exact (pm u (prod_tw v j hw)).2⟩
  · have m := pm u v
    have d : rel c.peak _ _ := (show rel c.peak (pre c.lhs x-pre c.rhs y) (a-b) by
      rw [eq]; exact m.2)
    have z := prod_tw d small hw
    exact ⟨small,by rw [eq]; exact m.1,⟨bandWiden z.1 sh,z.2⟩⟩

def reduce (x : Int) := fixup (bar x)
theorem reduce_ok (hx : Band l x) (hl : l < halfRadix) :
    Fits P (reduce x) ∧ reduce x = x%P := by
  have u := bar_ok hl hx
  have h := signed_tw hl hx (w:=1) (u:=R/P) (by decide) (by rw [Int.one_mul])
  have k := strict h.2.1
  have r := fix_ok ⟨Int.le_of_lt k.1,k.2⟩
  exact ⟨r.2.2.1,r.2.2.2.trans u.2⟩

def finish (rev norm : Bool) (x : Int) :=
  let z := if rev then tw x scale else pre norm x
  if rev || positive then fixup z else z
def finalSpec (rev : Bool) (a : Int) := if rev then a*scale else a
def result (rev : Bool) (x a : Int) :=
  rel (P-1) x a ∧ (rev || positive → Fits P x)

theorem finish_ok (rev norm : Bool) (hl : l < halfRadix)
    (hn : rev = false → norm = false → l < P) (hx : rel l x a) :
    result rev (finish rev norm x) (finalSpec rev a) := by
  have h : rel (P-1) (if rev then tw x scale else pre norm x) (finalSpec rev a) := by
    cases rev
    · cases norm
      · exact ⟨bandWiden hx.1 (Int.le_sub_one_of_lt (hn rfl rfl)),hx.2⟩
      · have t := signed_tw hl hx.1 (w:=1) (u:=R/P) (by decide) (by rw [Int.one_mul])
        exact ⟨t.2.1,(bar_ok hl hx.1).2.trans hx.2⟩
    · have s := prod_tw hx hl (show Fits P scale from residue (by decide : 0 < P) _)
      exact ⟨bandWiden s.1 (Int.le_sub_one_of_lt (narrow hl)),s.2⟩
  unfold finish
  dsimp only
  by_cases cond : (rev || positive) = true
  · rw [ite_eq_left cond]
    have k := strict h.1
    have f := fix_ok ⟨Int.le_of_lt k.1,k.2⟩
    exact ⟨⟨band f.2.2.1,by rw [f.2.2.2,Int.emod_emod,h.2]⟩,fun _ => f.2.2.1⟩
  · rw [ite_eq_right cond]
    exact ⟨h,fun z => False.elim (cond z)⟩

-- Memory certificate for each layer. The owner of a slot is its butterfly number.
def owner (h i : Nat) := i/(2*h)*h + i%h
def addr (h t : Nat) := t/h*(2*h)+t%h
def shape (g h : Nat) : Bool :=
  decide (0 < g ∧ 0 < h ∧ 2*h*g = N ∧ 2*g ≤ M ∧ N/2%L = 0) &&
  (List.range (N/2)).all (fun t =>
    let u := addr h t
    decide (u+h < N ∧ owner h u = t ∧ owner h (u+h) = t ∧
      t/h < g ∧ g-1+t/h < M-1 ∧
      (L ≤ h → u = addr h (t/L*L)+t%L ∧ t/h = (t/L*L)/h))) &&
  (List.range N).all (fun i =>
    let t := owner h i
    decide (t < N/2 ∧ (i = addr h t ∨ i = addr h t+h)))

def groups (rev : Bool) (i : Nat) := if rev then M/2^(i+1) else 2^i
def stride (g : Nat) := N/(2*g)
-- Each level consumes 2^i zetas starting at index 2^i, or their reverse.
def ok (rev : Bool) (i : Nat) (d : Int) : List Cut → Bool
  | [] => decide (i = K ∧ d < halfRadix ∧ (rev = false → d < P))
  | c::cs =>
    let g := groups rev i
    let h := stride g
    safe rev c && decide (c.start = d ∧ i < K ∧
      h = (if rev then D*2^i else N/2^(i+1)) ∧
      c.norm = decide (rev = false ∧ i+1 = K ∧ P ≤ c.peak)) &&
      shape g h && ok rev (i+1) (if c.norm then P-1 else c.peak) cs

set_option maxRecDepth 4096
theorem schedule :
    ok false 0 (P-1) forward = true ∧ ok true 0 (P-1) inverse = true := by decide +kernel

theorem addresses {g h t : Nat} (v : shape g h = true) (ht : t < N/2) :
    addr h t+h < N ∧ owner h (addr h t) = t ∧ owner h (addr h t+h) = t ∧
    t/h < g ∧ g-1+t/h < M-1 ∧
    (L ≤ h → addr h t = addr h (t/L*L)+t%L ∧ t/h = (t/L*L)/h) := by
  simp only [shape,Bool.and_eq_true,List.all_eq_true] at v
  exact of_decide_eq_true (v.1.2 t (List.mem_range.mpr ht))

theorem coverage {g h i : Nat} (v : shape g h = true) (hi : i < N) :
    owner h i < N/2 ∧ (i = addr h (owner h i) ∨ i = addr h (owner h i)+h) := by
  simp only [shape,Bool.and_eq_true,List.all_eq_true] at v
  exact of_decide_eq_true (v.2 i (List.mem_range.mpr hi))

theorem noAlias {g h t u : Nat} (v : shape g h = true) (ht : t < N/2) (hu : u < N/2)
    (ne : t ≠ u) (i : Nat) (hi : i = addr h t ∨ i = addr h t+h) :
    i ≠ addr h u ∧ i ≠ addr h u+h := by
  have a := addresses v ht
  have b := addresses v hu
  have hit : owner h i = t := hi.elim (fun e => e.symm ▸ a.2.1) (fun e => e.symm ▸ a.2.2.1)
  exact ⟨fun e => ne (hit.symm.trans ((congrArg (owner h) e).trans b.2.1)),
         fun e => ne (hit.symm.trans ((congrArg (owner h) e).trans b.2.2.1))⟩

-- A slice of the flat table printed below. Its base is g-1.
def block (rev : Bool) (g : Nat) := (List.range g).map (zeta rev g)
def readAt : List Int → Nat → Option Int
  | [], _ => none
  | a::_, 0 => some a
  | _::rest, i+1 => readAt rest i
abbrev Poly := Nat → Int
abbrev Op := Int → Int → Int → Int × Int
def point (rev : Bool) (g : Nat) (op : Op) (x : Poly) (i : Nat) :=
  let h := stride g
  let t := owner h i
  let u := addr h t
  let z := op (zeta rev g (t/h)) (x u) (x (u+h))
  if i = u then z.1 else z.2

-- Update each disjoint register group after reading its two inputs.
def serial (rev : Bool) (g : Nat) (op : Op) (x : Poly) : Nat → Poly
  | 0 => x
  | b+1 =>
    let y := serial rev g op x b
    fun i => if owner (stride g) i / L = b then point rev g op y i else y i

theorem inPlace {g : Nat} (v : shape g (stride g) = true)
    (rev : Bool) (op : Op) (x : Poly) (b i : Nat) (hi : i < N) :
    serial rev g op x b i =
      if owner (stride g) i / L < b then point rev g op x i else x i := by
  induction b generalizing i with
  | zero => simp [serial]
  | succ b ih =>
    rw [serial]
    dsimp only
    split
    · rename_i e
      rw [ite_eq_left (Nat.lt_succ_of_le (Nat.le_of_eq e))]
      have a := addresses v (coverage v hi).1
      unfold point
      dsimp only
      rw [ih _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) a.1),ih _ a.1,
        a.2.1,a.2.2.1,e,ite_eq_right (Nat.lt_irrefl b),ite_eq_right (Nat.lt_irrefl b)]
    · rename_i e
      rw [ih i hi]
      by_cases h : owner (stride g) i / L < b+1
      · rw [ite_eq_left h,ite_eq_left (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) e)]
      · rw [ite_eq_right h,ite_eq_right (fun h1 => h (Nat.lt_succ_of_lt h1))]

def run (rev : Bool) (i : Nat) (x : Poly) : List Cut → Poly
  | [] => fun j => finish rev false (x j)
  | c::cs =>
    let z := serial rev (groups rev i) (gate rev c) x (N/2/L)
    run rev (i+1) (fun j => pre c.norm (z j)) cs

-- Independent CT / GS recurrence in the residue ring. Reduction can be delayed.
def fips (rev : Bool) (i : Nat) (a : Poly) : Nat → Poly
  | 0 => fun j => finalSpec rev (a j)
  | k+1 => fips rev (i+1) (point rev (groups rev i) (specGate rev) a) k

theorem sweep (rev : Bool) (cs : List Cut) (i : Nat) (d : Int)
    (hv : ok rev i d cs = true) (x a : Poly)
    (hx : ∀ j, j < N → rel d (x j) (a j)) :
    ∀ j, j < N → result rev (run rev i x cs j) (fips rev i a (K-i) j) := by
  induction cs generalizing i d x a with
  | nil =>
    simp only [ok,decide_eq_true_eq] at hv
    rw [hv.1,Nat.sub_self]
    exact fun j hj => finish_ok rev false hv.2.1 (fun h _ => hv.2.2 h) (hx j hj)
  | cons c cs ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hs,hd,hi,_,_⟩,v⟩,ht⟩ := hv
    rw [show K-i = (K-(i+1))+1 by rw [Nat.sub_succ]; exact (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hi)).symm,run,fips]
    apply ih (i+1) _ ht
    intro j hj
    have h := (coverage v hj).1
    have idx := addresses v h
    have e := butterfly rev c hs
      (show Fits P (zeta rev (groups rev i) (owner (stride (groups rev i)) j / stride (groups rev i))) by
        unfold zeta; dsimp only; split <;> exact residue (by decide) _)
      (hd.symm ▸ hx _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) idx.1))
      (hd.symm ▸ hx _ idx.1)
    have lt : owner (stride (groups rev i)) j / L < N/2/L := by
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < L)).mpr h
    have m : rel c.peak
        (serial rev (groups rev i) (gate rev c) x (N/2/L) j)
        (point rev (groups rev i) (specGate rev) a j) := by
      rw [inPlace v _ _ _ _ _ hj,ite_eq_left lt]
      unfold point
      dsimp only
      split
      · exact e.2.1
      · exact e.2.2
    cases hn : c.norm
    · exact m
    · have t := signed_tw e.1 m.1 (w:=1) (u:=R/P) (by decide) (by rw [Int.one_mul])
      exact ⟨t.2.1,(bar_ok e.1 m.1).2.trans m.2⟩

theorem ntt (x : Poly) (hx : ∀ j, j < N → Band (P-1) (x j)) :
    ∀ j, j < N → result false (run false 0 x forward j) (fips false 0 x K j) :=
  sweep false forward 0 _ schedule.1 x x (fun j h => ⟨hx j h,rfl⟩)

theorem inv_ntt (x : Poly) (hx : ∀ j, j < N → Band (P-1) (x j)) :
    ∀ j, j < N → result true (run true 0 x inverse j) (fips true 0 x K j) :=
  sweep true inverse 0 _ schedule.2 x x (fun j h => ⟨hx j h,rfl⟩)

-- Signed REDC for a single product or a two-term dot. The high half
-- is exact because m*P and t have identical low words.
def red (t : Int) := (t-factor t*P)/R
theorem red_ok {t : Int} (ht : Band (P*P+P*P) t) :
    lane (factor t) ∧ Band (halfRadix*halfRadix) (t-factor t*P) ∧
    t-factor t*P = red t*R ∧ rel (P-1) (red t) (t*invR) := by
  have m := factor_ok t
  have e : t-factor t*P = red t*R := (Int.ediv_mul_cancel m.2).symm
  have r := band_mul (show Band halfRadix (factor t) from ⟨m.1.1,Int.le_of_lt m.1.2⟩)
    (show Band P P from ⟨by decide,by decide⟩)
  have lo := Int.sub_le_sub ht.1 r.2
  have hi := Int.sub_le_sub ht.2 r.1
  refine ⟨m.1,⟨Int.le_trans (by decide) lo,Int.le_trans hi (by decide)⟩,e,⟨?_,?_⟩,?_⟩
  · have b : -P < red t := by
      apply Int.lt_of_mul_lt_mul_right (a:=R) _ (by decide)
      rw [← e]
      exact Int.lt_of_lt_of_le (by decide) lo
    rw [Int.neg_sub,Int.sub_eq_add_neg,Int.add_comm]
    exact b
  · apply Int.le_sub_one_of_lt
    apply Int.lt_of_mul_lt_mul_right (a:=R) _ (by decide)
    rw [← e]
    exact Int.lt_of_le_of_lt hi (by decide)
  · have eq : red t*R%P = t%P := by rw [← e,Int.sub_mul_emod_self_right]
    have h := mul_congr eq (show invR%P=invR%P from rfl)
    rw [Int.mul_assoc,mul_congr rfl (show R*invR%P=1%P by decide),Int.mul_one] at h
    exact h

-- Avoid the classical dependency of Int.mul_tdiv_cancel.
theorem radix_exact (z : Int) : (z*R).tdiv R = z := by
  have pos (n : Nat) : ((n:Int)*R).tdiv R = (n:Int) := by
    change ((n*R.toNat:Nat)/R.toNat:Nat) = (n:Int)
    rw [Nat.mul_div_cancel _ (by decide)]
  cases z with
  | ofNat n => exact pos n
  | negSucc n =>
    change (-((n+1:Nat):Int)*R).tdiv R = -((n+1:Nat):Int)
    rw [Int.neg_mul,Int.neg_tdiv,pos]

-- Portable truncation and the signed high half of the wide NEON result
-- coincide, even for negative dividends, since the low half vanishes.
theorem redHigh {t : Int} (ht : Band (P*P+P*P) t) :
    let a := t-factor t*P
    Band (halfRadix*halfRadix) t ∧ a%R = 0 ∧ a.tdiv R = red t ∧ low (a/R) = red t := by
  have e := red_ok ht
  have b := strict e.2.2.2.1
  have f := fix_ok ⟨Int.le_of_lt b.1,b.2⟩
  refine ⟨bandWiden ht (by decide),?_,?_,f.2.1⟩
  · exact Int.emod_eq_zero_of_dvd (factor_ok t).2
  · rw [e.2.2.1,radix_exact]

def mm (x y : Int) := delta (x*y)/2
theorem mm_ok (hx : Band P x) (hy : Band P y) :
    lane (qrd (x*y)) ∧ lane (qrd (factor (x*y)*P)) ∧
    (delta (x*y)).tdiv 2 = mm x y ∧ rel (P-1) (mm x y) (x*y*invR) := by
  have h := red_ok (bandWiden (band_mul hx hy) (by decide))
  have eq : delta (x*y) = red (x*y)*2 := shift_ok h.2.2.1
  have e : mm x y = red (x*y) := by rw [mm,eq,Int.mul_ediv_cancel _ (by decide)]
  have a : lane x := ⟨Int.le_trans (by decide) hx.1,Int.lt_of_le_of_lt hx.2 (by decide)⟩
  have b := bandWiden hy (by decide : P ≤ halfRadix-1)
  have c : Band (halfRadix-1) P := ⟨by decide,by decide⟩
  rw [e,eq,half_exact]
  exact ⟨(round_ok a b).2.2.2.1,(round_ok h.1 c).2.2.2.1,rfl,h.2.2.2⟩

def dot (x y u v : Int) := red (x*u+y*v)
theorem dot_ok (hx : Band P x) (hy : Band P y) (hu : Band P u) (hv : Band P w) :
    rel (P-1) (dot x y u w) ((x*u+y*w)*invR) := by
  have l := band_mul hx hu
  have r := band_mul hy hv
  exact (red_ok (t:=x*u+y*w) ⟨by rw [Int.neg_add]; exact Int.add_le_add l.1 r.1,
    Int.add_le_add l.2 r.2⟩).2.2.2

def exitBin (x : Int) := finish false false x
theorem exit_ok (h : rel (P-1) x a) : result false (exitBin x) a :=
  finish_ok false false (by decide) (fun _ _ => by decide) h

def base (ww x y u v : Int) :=
  (exitBin (dot x (tw y ww) u v),exitBin (dot x y v u))
def baseSpec (ww x y u v : Int) :=
  ((x*u + y*v*ww)*invR,(x*v+y*u)*invR)

theorem basemul (hx : Band P x) (hy : Band P y) (hu : Band P u) (hv : Band P w)
    (h : Fits P a) :
    let z := base a x y u w
    let s := baseSpec a x y u w
    result false z.1 s.1 ∧ result false z.2 s.2 := by
  have t := prod_tw (show rel P y y from ⟨hy,rfl⟩) (by decide) h
  have l := dot_ok hx (bandWiden t.1 (by decide : shrink P P ≤ P)) hu hv
  refine ⟨exit_ok ⟨l.1,l.2.trans (mul_congr ?_ rfl)⟩,exit_ok (dot_ok hx hy hv hu)⟩
  rw [Int.add_emod,mul_congr t.2 rfl,← Int.add_emod,Int.mul_right_comm y a]

def bin (a b : Poly) (i : Nat) :=
  if D = 1 then (exitBin (mm (a i) (b i)),0) else
  base (gamma i) (a (2*i)) (a (2*i+1)) (b (2*i)) (b (2*i+1))
def binSpec (a b : Poly) (i : Nat) :=
  if D = 1 then (a i*b i*invR,0) else
  baseSpec (gamma i) (a (2*i)) (a (2*i+1)) (b (2*i)) (b (2*i+1))

theorem pointwise (a b : Poly) (ha : ∀ j, j < N → Band P (a j))
    (hb : ∀ j, j < N → Band P (b j)) (i : Nat) (hi : i < M) :
    let z := bin a b i
    let s := binSpec a b i
    result false z.1 s.1 ∧ result false z.2 s.2 := by
  dsimp only [bin,binSpec]
  by_cases d : D = 1
  · rw [ite_eq_left d,ite_eq_left d]
    have h : i < N := by unfold M at hi; rw [d,Nat.div_one] at hi; exact hi
    have r := mm_ok (ha i h) (hb i h)
    exact ⟨exit_ok r.2.2.2,show result false 0 0 from ⟨⟨⟨by decide,by decide⟩,rfl⟩,fun _ => by decide⟩⟩
  · rw [ite_eq_right d,ite_eq_right d]
    have dd := parameters.2.2.1.resolve_left d
    unfold M at hi
    rw [dd] at hi
    have hg : Fits P (gamma i) := by
      unfold gamma root Fits
      exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide))⟩
    have t := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ, Nat.mul_comm 2 (N/2)] at t
    have r := Nat.le_trans t (Nat.div_mul_le_self N 2)
    have u := Nat.lt_trans (Nat.lt_succ_self _) r
    exact basemul (ha _ u) (ha _ r) (hb _ u) (hb _ r) hg

-- Separate input/output regions are specified in units of signed limb slots.
def disjoint (a b : Nat) := a+N ≤ b ∨ b+N ≤ a
theorem pointMemory (r a b i j t : Nat) (ra : disjoint r a) (rb : disjoint r b)
    (hi : i < M) (hj : j < D) (ht : t < N) :
    D*i+j < N ∧ r+(D*i+j) ≠ a+t ∧ r+(D*i+j) ≠ b+t := by
  have h := Nat.mul_lt_mul_of_pos_left hi (by decide : 0 < D)
  rw [parameters.2.1.symm] at h
  have g : D*i+j < N := by
    have e := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ,parameters.2.1.symm] at e
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) e
  have away (u : Nat) (hu : disjoint r u) : r+(D*i+j) ≠ u+t := by
    cases hu with
    | inl h => exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left g r)
        (Nat.le_trans h (Nat.le_add_right _ _)))
    | inr h => exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht u)
        (Nat.le_trans h (Nat.le_add_right _ _)))
  exact ⟨g,away a ra,away b rb⟩

-- An independent accumulator-style bit reversal, checked at every table index.
def reverseBits : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | k+1, x, a => reverseBits k (x/2) (2*a+x%2)
theorem ordering : (List.range M).all (fun i =>
    decide (brv K i = reverseBits K i 0 ∧ brv K (brv K i) = i ∧ brv K i < M)) = true := by
  decide +kernel

def table (rev : Bool) := (List.range K).flatMap fun i => block rev (2^i)
theorem tableOrder : ([false,true].all fun rev =>
    let ts := table rev
    decide (ts.length = M-1) && (List.range K).all fun i =>
      let g := groups rev i
      (List.range g).all fun j =>
        decide (readAt ts (g-1+j) = some (zeta rev g j) ∧
         zeta rev g j = (if rev then -(root (reverseBits K (2*g-1-j) 0))
                          else root (reverseBits K (g+j) 0)) % P)) = true := by
  decide +kernel
theorem lookup (rev : Bool) {i t : Nat} (hi : i < K) (ht : t < N/2)
    (v : shape (groups rev i) (stride (groups rev i)) = true) :
    let g := groups rev i
    let j := t / stride g
    readAt (table rev) (g-1+j) = some (zeta rev g j) := by
  have e := List.all_eq_true.mp tableOrder rev (by cases rev <;> simp)
  have r := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp e).2 i (List.mem_range.mpr hi)
  have u := List.all_eq_true.mp r _ (List.mem_range.mpr (addresses v ht).2.2.2.1)
  exact (of_decide_eq_true u).1

-- Signed inputs to both branches of a constant multiply, including a
-- lazily reduced lane. A C99 widening multiply fits even before MLS.
theorem signedWide (hx : Band l x) (hl : l < halfRadix) (hw : Fits P w) :
    let z := recip w (w*R/P)
    let t := qrd (x*z)
    let f := residual x w (w*R/P)
    Band (halfRadix*halfRadix) (x*center w) ∧
    Band (halfRadix*halfRadix) (t*P) ∧
    (x*z+halfRadix/2+halfRadix*halfRadix).tdiv halfRadix-halfRadix = t ∧
    low (low (x*center w)-t*P) = f ∧ Band (P-1) f := by
  have m := signed_tw hl hx hw rfl
  have b := pair_ok hw (show w*R/P=w*R/P from rfl)
  have t := m.2.2.2.2.1
  exact ⟨band_mul (bandWiden hx (Int.le_of_lt hl))
           (bandWiden b.1 (Int.le_of_lt (Int.sub_lt_self _ (by decide)))),
         band_mul ⟨t.1,Int.le_of_lt t.2⟩ ⟨by decide,by decide⟩,
         m.2.2.2.2.2, (packed_low _ _).1.trans m.2.2.1, m.2.1⟩

-- Per-port byte offsets, assuming actual N-element objects. Same-object
-- updates never form an address past the buffer. No integer pointer casts.
theorem byteBounds (i : Nat) (hi : i < N) :
    (i+1)*(32/8) ≤ N*(32/8) ∧ N*(32/8) < 2^32 :=
  ⟨Nat.mul_le_mul_right _ hi,by decide⟩

theorem packBounds (count k j : Nat) (hcount : count = M ∨ count = N/2)
    (hk : k < count/L) (hj : j < L) :
    count ≤ N ∧ k*L+j < count ∧ (k*L+j)/L = k ∧ (k*L+j)%L = j ∧ k*L+L ≤ count := by
  have limit := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at limit
  have top := Nat.le_trans limit (Nat.div_mul_le_self count L)
  have p : 0 < L := by decide
  have ct : count ≤ N := hcount.elim (fun e => e.symm ▸ (by decide : M ≤ N))
    (fun e => e.symm ▸ (by decide : N/2 ≤ N))
  exact ⟨ct,Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) top,
    by rw [Nat.add_comm,Nat.add_mul_div_right _ _ p,Nat.div_eq_of_lt hj,Nat.zero_add],
    by rw [Nat.mul_comm k L,Nat.mul_add_mod,Nat.mod_eq_of_lt hj],top⟩

-- Physical calls are specialized from public strides, never the input polynomial.
def width (rev : Bool) (i : Nat) := stride (groups rev i)
def takeLayers (rev : Bool) (i : Nat) : Nat :=
  if L = 4*D ∧ width rev i ≤ L then 3
  else if (rev = true ∨ (K-i)%2 ≠ 0 ∨ L ≠ 4*D) ∧ i+1 < K ∧
      2*L ≤ width rev i ∧ 2*L ≤ width rev (i+1) then 2 else 1
def tiles (rev : Bool) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, i =>
    if i < K then
      let d := takeLayers rev i
      (i,d) :: tiles rev fuel (i+d)
    else []
def masks (cs : List Cut) := cs.zipIdx.map fun (c,i) =>
  c.lhs.toNat + 2*c.rhs.toNat + 4*c.norm.toNat + 8*(decide (i+1=K)).toNat
def shortPlane (rev : Bool) :=
  (List.range K).flatMap fun j =>
    let h := D*2^j
    if h < L then (List.range (N/2)).map fun k => zeta rev (N/(2*h)) (k/h)
    else []
-- Unsigned minimum of u and u+P (with W-bit wrap) implements fixup.
theorem unsignedFix (hx : Band (P-1) x) :
    min (x%R) ((x%R+P)%R) = fixup x := by
  have b := strict hx
  rw [Int.emod_add_emod]
  unfold fixup
  split
  · rename_i h
    have v := Int.add_lt_add_right h P
    rw [Int.zero_add] at v
    have lo := Int.add_le_add_right (Int.le_of_lt b.1) P
    rw [Int.add_left_neg] at lo
    have r : x%R = x+R := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt]
      · exact Int.le_trans lo (Int.add_le_add_left (by decide : P ≤ R) x)
      · have z := Int.add_lt_add_right h R
        rwa [Int.zero_add] at z
    rw [r,Int.emod_eq_of_lt lo (Int.lt_trans v (by decide))]
    exact Int.min_eq_right (Int.add_le_add_left (by decide : P ≤ R) x)
  · rename_i h
    have lo := Int.le_of_not_gt h
    rw [Int.emod_eq_of_lt lo (Int.lt_trans b.2 (by decide)),
      Int.emod_eq_of_lt (Int.add_nonneg lo (by decide : 0 ≤ P))
        (Int.lt_trans (Int.add_lt_add_right b.2 P) (by decide))]
    exact Int.min_eq_left (Int.le_add_of_nonneg_right (by decide))

-- UZP on h-limb chunks and ZIP on two registers, expressed as
-- destination-to-source maps. TRN on 32-bit chunks exchanges the
-- adjacent layouts in one step in either direction.
def uz (h i : Nat) := (i%L/h*2+i/L)*h+i%h
def zp (h i : Nat) := i/h%2*L+i/(2*h)*h+i%h
def tr (i : Nat) := i%(L/2)/(L/4)*L+i%L/(L/2)*(L/2)+i/L*(L/4)+i%(L/4)

theorem shuffles :
    ((List.range K).all fun j =>
      let h := D*2^j
      decide (h ≥ L) || (List.range (2*L)).all fun i =>
        decide (uz h i < 2*L ∧ zp h i < 2*L ∧ zp h (uz h i) = i ∧ uz h (zp h i) = i ∧
          uz h i = addr h (i%L)+i/L*h ∧ addr h (i%L)%L+h < L)) = true ∧
    ((List.range (2*L)).all fun i =>
      decide (tr i < 2*L ∧ tr (tr i) = i ∧ uz (L/2) (tr i) = uz (L/4) i ∧
        uz (L/4) (tr i) = uz (L/2) i)) = true := by decide +kernel

-- Structured LD2/ST2 and ordinary LD1/ST1 have the same slot owner
-- convention. This also checks the lane ordering of high-half extraction
-- from the two widening operations (UZP2 of the concatenated halves).
theorem binLanes : ((List.range N).all fun j =>
    let base := j/D/L*L
    let l := j/D%L
    let component := j%D
    let widePart := l/(L/2)
    let offset := l%(L/2)
    decide (base+L ≤ M ∧ base+l = j/D ∧ component < D ∧
      D*base + D*l + component = j ∧ widePart < 2 ∧
      widePart*L + 2*offset+1 = 2*l+1 ∧ 2*l+1 < 2*L)) = true := by decide +kernel

-- Identify the register tile that owns limb j. For a wide pair, H
-- is the larger stride. The four vectors start H/2 limbs apart.
def tile (d H j : Nat) :=
  if d = 2 then j/(2*H)*(H/2/L)+j%(H/2)/L
  else if d = 3 then j/(2*L) else owner H j/L
def top (rev : Bool) (i d : Nat) :=
  if d = 2 then max (width rev i) (width rev (i+1)) else width rev i
def inside (id : Nat → Nat) (g : Nat) :=
  (List.range N).all fun j =>
    let h := stride g
    let u := addr h (owner h j)
    decide (u+h < N ∧ id u = id j ∧ id (u+h) = id j)
def validTile (rev : Bool) (i d : Nat) :=
  let H := top rev i d
  let gs := ((List.range d).map fun j => groups rev (i+j))
  let strides := gs.map stride
  decide (i+d ≤ K ∧
    (d = 1 ∨
    (d = 2 ∧ 2*L ≤ H ∧ H/2%L = 0 ∧
      strides = (if rev then [H/2,H] else [H,H/2])) ∨
    (d = 3 ∧ L = 4*D ∧ strides = (if rev then [D,L/2,L] else [L,L/2,D])))) &&
    gs.all (inside (tile d H)) &&
    (List.range N).all fun j =>
      let b := tile d H j
      if d = 2 then
        let g := N/(2*H)
        let group := b/(H/2/L)
        let a := group*(2*H)+b%(H/2/L)*L
        let r := j% (2*H)/(H/2)
        decide (group < g ∧ g-1+g+2*group+1 < M-1 ∧ r < 4 ∧
          j = a+r*(H/2)+j%L ∧ a+3*(H/2)+L ≤ N ∧
          (g-1+group = g-1+owner H j/H) ∧
          (g-1+g+2*group+r/2 = 2*g-1+owner (H/2) j/(H/2)))
      else if d = 3 then
        decide (b*2*L+2*L ≤ N ∧ b = owner L j/L ∧ b = owner D j/L ∧
          b = owner (L/2) j/L)
      else decide (b*L+L ≤ N/2)

def validCalls (rev : Bool) (cs : List Cut) :=
  let calls := tiles rev K 0
  decide (calls.flatMap (fun (i,d) => (List.range d).map (i+·)) = List.range K ∧ cs.length = K) &&
    (calls.all fun (i,d) => validTile rev i d) &&
    ((cs.zip (masks cs)).zipIdx.all fun ((c,b),j) =>
      decide (b%2 = c.lhs.toNat ∧ b/2%2 = c.rhs.toNat ∧ b/4%2 = c.norm.toNat ∧
              b/8 = (decide (j+1=K)).toNat))
theorem traversal : validCalls false forward = true ∧ validCalls true inverse = true := by
  decide +kernel

theorem planeOrder : ([false,true].all fun rev =>
    let xs := shortPlane rev
    (List.range K).all fun j =>
      let h := D*2^j
      let off := (if h = D then 0 else if h = 2*D then 1 else 2)*(N/2)
      decide (h ≥ L) || (List.range (N/2)).all fun k =>
        decide (off+k < xs.length ∧ readAt xs (off+k) = some (zeta rev (N/(2*h)) (k/h)) ∧
          2*(k/L*L)+uz h (k%L) = addr h k ∧
          2*(k/L*L)+uz h (k%L+L) = addr h k+h)) = true := by decide +kernel

-- Locality for an arbitrary sequence of register layers. Each op can
-- include its stage's folds or finish on both results. All earlier tiles
-- may already have been stored, provided the current tile is untouched.
def layers (rev : Bool) (op : Nat → Op) : List Nat → Poly → Poly
  | [], x => x
  | g::gs, x => layers rev op gs (point rev g (op g) x)
theorem fusedLocal (rev : Bool) (op : Nat → Op) (gs : List Nat) (id : Nat → Nat)
    (okg : gs.all (inside id) = true) (x y : Poly) (b : Nat)
    (agree : ∀ j, j < N → id j = b → x j = y j) :
    ∀ j, j < N → id j = b → layers rev op gs x j = layers rev op gs y j := by
  induction gs generalizing x y with
  | nil => exact agree
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at okg
    apply ih okg.2
    intro j hj eq
    have h := of_decide_eq_true (List.all_eq_true.mp okg.1 j (List.mem_range.mpr hj))
    unfold point
    dsimp only
    rw [agree _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h.1) (h.2.1.trans eq),
        agree _ h.1 (h.2.2.trans eq)]

def stored (id : Nat → Nat) (f : Poly → Poly) (x : Poly) : Nat → Poly
  | 0 => x
  | b+1 =>
    let y := stored id f x b
    fun j => if id j = b then f y j else y j
theorem fusedInPlace (rev : Bool) (op : Nat → Op) (gs : List Nat) (id : Nat → Nat)
    (okg : gs.all (inside id) = true) (x : Poly) (b j : Nat) (hj : j < N) :
    stored id (layers rev op gs) x b j =
      if id j < b then layers rev op gs x j else x j := by
  induction b generalizing j with
  | zero => simp [stored]
  | succ b ih =>
    rw [stored]
    dsimp only
    split
    · rename_i e
      rw [ite_eq_left (Nat.lt_succ_of_le (Nat.le_of_eq e))]
      apply fusedLocal rev op gs id okg _ _ b _ j hj e
      intro t ht et
      rw [ih t ht,et,ite_eq_right (Nat.lt_irrefl b)]
    · rename_i e
      rw [ih j hj]
      by_cases h : id j < b+1
      · rw [ite_eq_left h,ite_eq_left (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) e)]
      · rw [ite_eq_right h,ite_eq_right (fun h1 => h (Nat.lt_succ_of_lt h1))]
end Neon

open Neon
private def pairText (w : Int) :=
  "{" ++ toString (center w) ++ ", " ++ toString (recip w (w*R/P)) ++ "}"
private def weights (xs : List Int) := String.intercalate ",\n    " (xs.map pairText)
private def flag (b : Bool) := if b then "1" else "0"
private def plane (xs : List Int) (second : Bool) :=
  String.intercalate ", " (xs.map fun w => toString (if second then recip w (w*R/P) else center w))
private def calls (rev : Bool) (cs : List Cut) :=
  String.intercalate "\n" ((tiles rev K 0).map fun (i,d) =>
    let h := width rev i
    let (op, args) := if d = 3 then ("bottom", [])
      else if d = 2 then ("pair", [max h (width rev (i+1))]) else ("stage", [h])
    let params := args ++ [rev.toNat] ++ (((masks cs).drop i).take d)
    "    mldsa_cc_" ++ op ++ "(p, " ++ String.intercalate ", " (params.map toString) ++ ");")
private def render : String :=
  let src := "/* ccalc signed NTT primitives v1 {\"checksum\":\"30929936d58caae741746ba8aab5ca52177a141f357e3df2725a8d435f61421e\",\"linkage\":\"static inline\",\"names\":[\"mldsa_ntt\",\"mldsa_inv_ntt\",\"mldsa_pointwise\"],\"prefix\":\"mldsa\",\"simd\":\"intrinsics\"}\n * @N@ signed coefficients, q=@P@. Transforms are in-place on (-q,q).\n * Forward in bit-reversed order returns (-q,q). Inverse returns [0,q)\n * scaled by R, where R = 2^32. Pointwise accepts (-q,q] and\n * writes a disjoint result in (-q,q) scaled by 1/R.\n * No input-dependent addresses or control flow. */\n#include <stdint.h>\ntypedef int32_t mldsa_cc_s;\ntypedef int64_t mldsa_cc_d;\ntypedef struct { mldsa_cc_s w, z; } mldsa_cc_tw;\nstatic const mldsa_cc_tw mldsa_cc_forward[] = {\n    @ntt@\n};\nstatic const mldsa_cc_tw mldsa_cc_inverse[] = {\n    @inv_ntt@\n};\n#if 1 == 2\nstatic const mldsa_cc_s mldsa_cc_gamma_w[] = { @gamma_w@ };\nstatic const mldsa_cc_s mldsa_cc_gamma_z[] = { @gamma_z@ };\n#endif\nstatic const mldsa_cc_tw mldsa_cc_bar = @BAR@;\nstatic const mldsa_cc_tw mldsa_cc_scale = @SCALE@;\n#if 1 && defined(__ARM_NEON) && defined(__aarch64__) && !defined(CC_NO_INTRINSICS)\n#define mldsa_cc_NEON 1\n#include <arm_neon.h>\ntypedef int32x4_t mldsa_cc_v;\nstatic inline mldsa_cc_v mldsa_cc_load(const mldsa_cc_s *p) { return vld1q_s32(p); }\nstatic inline void mldsa_cc_store(mldsa_cc_s *p, mldsa_cc_v v) { vst1q_s32(p,v); }\nstatic inline mldsa_cc_v mldsa_cc_dup(mldsa_cc_s v) { return vdupq_n_s32(v); }\nstatic inline mldsa_cc_v mldsa_cc_add(mldsa_cc_v x, mldsa_cc_v y) { return vaddq_s32(x,y); }\nstatic inline mldsa_cc_v mldsa_cc_sub(mldsa_cc_v x, mldsa_cc_v y) { return vsubq_s32(x,y); }\nstatic inline mldsa_cc_v mldsa_cc_fix(mldsa_cc_v x) {\n    const uint32x4_t u=vreinterpretq_u32_s32(x);\n    return vreinterpretq_s32_u32(vminq_u32(u,vaddq_u32(u,vdupq_n_u32(@P@))));\n}\nstatic inline mldsa_cc_v mldsa_cc_low(mldsa_cc_v x, mldsa_cc_v y) {\n    return vreinterpretq_s32_u32(vmulq_u32(vreinterpretq_u32_s32(x),vreinterpretq_u32_s32(y)));\n}\nstatic inline mldsa_cc_v mldsa_cc_twist(mldsa_cc_v x, mldsa_cc_v w, mldsa_cc_v z) {\n    mldsa_cc_v t = vqrdmulhq_s32(x,z);\n    return vreinterpretq_s32_u32(vmlsq_u32(vreinterpretq_u32_s32(mldsa_cc_low(x,w)),\n        vreinterpretq_u32_s32(t), vdupq_n_u32(@P@)));\n}\n#if 1 == 2\n/* One Montgomery correction for a complete two-term dot product. */\nstatic inline mldsa_cc_v mldsa_cc_dot(mldsa_cc_v x, mldsa_cc_v y, mldsa_cc_v u, mldsa_cc_v v) {\n    int64x2_t lo=vmull_s32(vget_low_s32(x),vget_low_s32(u));\n    int64x2_t hi=vmull_high_s32(x,u);\n    lo=vmlal_s32(lo,vget_low_s32(y),vget_low_s32(v));\n    hi=vmlal_high_s32(hi,y,v);\n    const mldsa_cc_v m=mldsa_cc_low(vuzp1q_s32(vreinterpretq_s32_s64(lo),\n                                      vreinterpretq_s32_s64(hi)),mldsa_cc_dup(@PINV@));\n    lo=vmlsl_n_s32(lo,vget_low_s32(m),@P@);\n    hi=vmlsl_high_n_s32(hi,m,@P@);\n    return vuzp2q_s32(vreinterpretq_s32_s64(lo),vreinterpretq_s32_s64(hi));\n}\n#else\nstatic inline mldsa_cc_v mldsa_cc_mul(mldsa_cc_v x, mldsa_cc_v y) {\n    mldsa_cc_v m = mldsa_cc_low(mldsa_cc_low(x,y),mldsa_cc_dup(@PINV@));\n    return vhsubq_s32(vqrdmulhq_s32(x,y),vqrdmulhq_s32(m,mldsa_cc_dup(@P@)));\n}\n#endif\n#else\n#define mldsa_cc_NEON 0\n#ifdef __cplusplus\n#define mldsa_cc_cast(T,x) static_cast<T>(x)\n#else\n#define mldsa_cc_cast(T,x) ((T)(x))\n#endif\ntypedef struct { mldsa_cc_s a[4]; } mldsa_cc_v;\nstatic inline mldsa_cc_v mldsa_cc_load(const mldsa_cc_s *p) {\n    mldsa_cc_v r;\n    for (unsigned j=0; j<4; ++j) r.a[j]=p[j];\n    return r;\n}\nstatic inline void mldsa_cc_store(mldsa_cc_s *p, mldsa_cc_v v) {\n    for (unsigned j=0; j<4; ++j) p[j]=v.a[j];\n}\nstatic inline mldsa_cc_v mldsa_cc_dup(mldsa_cc_s v) {\n    mldsa_cc_v r;\n    for (unsigned j=0; j<4; ++j) r.a[j]=v;\n    return r;\n}\nstatic inline mldsa_cc_v mldsa_cc_add(mldsa_cc_v x, mldsa_cc_v y) {\n    for (unsigned j=0; j<4; ++j) x.a[j]=mldsa_cc_cast(mldsa_cc_s,x.a[j]+y.a[j]);\n    return x;\n}\nstatic inline mldsa_cc_v mldsa_cc_sub(mldsa_cc_v x, mldsa_cc_v y) {\n    for (unsigned j=0; j<4; ++j) x.a[j]=mldsa_cc_cast(mldsa_cc_s,x.a[j]-y.a[j]);\n    return x;\n}\nstatic inline mldsa_cc_v mldsa_cc_fix(mldsa_cc_v x) {\n    for (unsigned j=0; j<4; ++j)\n        x.a[j]=mldsa_cc_cast(mldsa_cc_s,x.a[j]+mldsa_cc_cast(mldsa_cc_d,mldsa_cc_cast(uint32_t,x.a[j]) >> 31)*@P@);\n    return x;\n}\nstatic inline mldsa_cc_s mldsa_cc_round(mldsa_cc_s x, mldsa_cc_s y) {\n    const mldsa_cc_d half = INT64_C(@HALF@);\n    return mldsa_cc_cast(mldsa_cc_s,(mldsa_cc_cast(mldsa_cc_d,x)*y + half/2 + half*half)/half - half);\n}\nstatic inline mldsa_cc_v mldsa_cc_twist(mldsa_cc_v x, mldsa_cc_v w, mldsa_cc_v z) {\n    for (unsigned j=0; j<4; ++j)\n        x.a[j]=mldsa_cc_cast(mldsa_cc_s,mldsa_cc_cast(mldsa_cc_d,x.a[j])*w.a[j] - mldsa_cc_cast(mldsa_cc_d,mldsa_cc_round(x.a[j],z.a[j]))*@P@);\n    return x;\n}\n#if 1 == 2\nstatic inline mldsa_cc_v mldsa_cc_dot(mldsa_cc_v x, mldsa_cc_v y, mldsa_cc_v u, mldsa_cc_v v) {\n    const mldsa_cc_d radix=INT64_C(@HALF@)*2;\n    for (unsigned j=0; j<4; ++j) {\n        const mldsa_cc_d t=mldsa_cc_cast(mldsa_cc_d,x.a[j])*u.a[j]+mldsa_cc_cast(mldsa_cc_d,y.a[j])*v.a[j];\n        const uint32_t low=mldsa_cc_cast(uint32_t,mldsa_cc_cast(mldsa_cc_d,mldsa_cc_cast(uint32_t,t))*(@PINV@));\n        const mldsa_cc_d m=mldsa_cc_cast(mldsa_cc_d,low)-mldsa_cc_cast(mldsa_cc_d,low >> 31)*radix;\n        x.a[j]=mldsa_cc_cast(mldsa_cc_s,(t-m*@P@)/radix);\n    }\n    return x;\n}\n#else\nstatic inline mldsa_cc_v mldsa_cc_mul(mldsa_cc_v x, mldsa_cc_v y) {\n    for (unsigned j=0; j<4; ++j) {\n        const uint32_t t=mldsa_cc_cast(uint32_t,mldsa_cc_cast(mldsa_cc_d,x.a[j])*y.a[j]);\n        const uint32_t u=mldsa_cc_cast(uint32_t,mldsa_cc_cast(mldsa_cc_d,t) * (@PINV@));\n        const mldsa_cc_s m=mldsa_cc_cast(mldsa_cc_s,mldsa_cc_cast(mldsa_cc_d,u) - mldsa_cc_cast(mldsa_cc_d,(u >> 31))*INT64_C(@HALF@)*2);\n        x.a[j]=mldsa_cc_cast(mldsa_cc_s,(mldsa_cc_cast(mldsa_cc_d,mldsa_cc_round(x.a[j],y.a[j]))-mldsa_cc_round(m,@P@))/2);\n    }\n    return x;\n}\n#endif\n#endif\n\nstatic inline mldsa_cc_v mldsa_cc_apply(mldsa_cc_v x, mldsa_cc_tw w) {\n    return mldsa_cc_twist(x,mldsa_cc_dup(w.w),mldsa_cc_dup(w.z));\n}\nstatic inline mldsa_cc_v mldsa_cc_exit(mldsa_cc_v x) { return @POS@ ? mldsa_cc_fix(x) : x; }\n\n/* Flags specialize at each call. A butterfly reads both arms before writing. */\nstatic inline void mldsa_cc_edge(mldsa_cc_v *a, mldsa_cc_v *b, mldsa_cc_v w, mldsa_cc_v z, unsigned rev, unsigned flags) {\n    mldsa_cc_v x=*a,y=*b;\n    if (flags&1U) x=mldsa_cc_apply(x,mldsa_cc_bar);\n    if (flags&2U) y=mldsa_cc_apply(y,mldsa_cc_bar);\n    if (!rev) y=mldsa_cc_twist(y,w,z);\n    mldsa_cc_v hi=mldsa_cc_sub(x,y);\n    mldsa_cc_v lo=mldsa_cc_add(x,y);\n    if (rev) hi=mldsa_cc_twist(hi,w,z);\n    if (flags&8U) {\n        if (rev || (flags&4U)) {\n            const mldsa_cc_tw f=rev ? mldsa_cc_scale : mldsa_cc_bar;\n            lo=mldsa_cc_apply(lo,f); hi=mldsa_cc_apply(hi,f);\n        }\n        if (rev || @POS@) { lo=mldsa_cc_fix(lo); hi=mldsa_cc_fix(hi); }\n    }\n    *a=lo; *b=hi;\n}\nstatic inline void mldsa_cc_wide(mldsa_cc_v *a,mldsa_cc_v *b,mldsa_cc_tw t,unsigned rev,unsigned flags) {\n    mldsa_cc_edge(a,b,mldsa_cc_dup(t.w),mldsa_cc_dup(t.z),rev,flags);\n}\n\n/* For short strides deinterleave h-limb chunks and undo exactly that permutation. */\n#if mldsa_cc_NEON\n#define mldsa_cc_split(T,op,a,b) vreinterpretq_s32_s##T(op##q_s##T( \\\n    vreinterpretq_s##T##_s32(a),vreinterpretq_s##T##_s32(b)))\n#endif\nstatic inline void mldsa_cc_perm(mldsa_cc_v *a, mldsa_cc_v *b, unsigned h, unsigned zip) {\n    const mldsa_cc_v x=*a,y=*b;\n#if mldsa_cc_NEON\n    if (h==4/2) {\n        *a=zip ? mldsa_cc_split(64,vzip1,x,y) : mldsa_cc_split(64,vuzp1,x,y);\n        *b=zip ? mldsa_cc_split(64,vzip2,x,y) : mldsa_cc_split(64,vuzp2,x,y);\n#if 32 == 16\n    } else if (h==2) {\n        *a=zip ? mldsa_cc_split(32,vzip1,x,y) : mldsa_cc_split(32,vuzp1,x,y);\n        *b=zip ? mldsa_cc_split(32,vzip2,x,y) : mldsa_cc_split(32,vuzp2,x,y);\n#endif\n    } else {\n        *a=zip ? vzip1q_s32(x,y) : vuzp1q_s32(x,y);\n        *b=zip ? vzip2q_s32(x,y) : vuzp2q_s32(x,y);\n    }\n#else\n    for (unsigned j=0; j<4; ++j) {\n        unsigned u=j/h*(2*h)+j%h;\n        if (zip) {\n            (u<4 ? a : b)->a[u%4]=x.a[j];\n            (u<4 ? a : b)->a[u%4+h]=y.a[j];\n        } else {\n            a->a[j]=(u<4 ? x : y).a[u%4];\n            b->a[j]=(u<4 ? x : y).a[u%4+h];\n        }\n    }\n#endif\n}\n#undef mldsa_cc_split\nstatic const mldsa_cc_s mldsa_cc_fw[] = { @ntt_w@ };\nstatic const mldsa_cc_s mldsa_cc_fz[] = { @ntt_z@ };\nstatic const mldsa_cc_s mldsa_cc_iw[] = { @inv_ntt_w@ };\nstatic const mldsa_cc_s mldsa_cc_iz[] = { @inv_ntt_z@ };\n\nstatic inline void mldsa_cc_short(mldsa_cc_v *x,mldsa_cc_v *y,unsigned h,unsigned k,unsigned rev,unsigned flags) {\n    const unsigned off=k+(h==1 ? 0U : (h==2*1 ? 1U : 2U))*(@N@/2);\n    mldsa_cc_perm(x,y,h,0);\n    mldsa_cc_edge(x,y,mldsa_cc_load((rev ? mldsa_cc_iw : mldsa_cc_fw)+off),mldsa_cc_load((rev ? mldsa_cc_iz : mldsa_cc_fz)+off),rev,flags);\n    mldsa_cc_perm(x,y,h,1);\n}\n\nstatic inline void mldsa_cc_stage(mldsa_cc_s *p,unsigned h,unsigned rev,unsigned flags) {\n    const mldsa_cc_tw *table = (rev ? mldsa_cc_inverse : mldsa_cc_forward) + (@N@/(2*h)-1);\n    for (unsigned base=0; base<@N@/2; base+=(h>=4 ? h : 4))\n    for (unsigned k=base; k<base+(h>=4 ? h : 4); k+=4) {\n        const unsigned i=base+k;\n        const unsigned gap=h>=4 ? h : 4;\n        mldsa_cc_v x=mldsa_cc_load(p+i),y=mldsa_cc_load(p+i+gap);\n        if (h>=4) mldsa_cc_wide(&x,&y,table[k/h],rev,flags);\n        else mldsa_cc_short(&x,&y,h,k,rev,flags);\n        mldsa_cc_store(p+i,x); mldsa_cc_store(p+i+gap,y);\n    }\n}\n\n/* Fuse two wide layers in a four-register tile. */\nstatic inline void mldsa_cc_pair(mldsa_cc_s *p,unsigned h,unsigned rev,unsigned f0,unsigned f1) {\n    const unsigned g=@N@/(2*h);\n    const mldsa_cc_tw *t=(rev ? mldsa_cc_inverse : mldsa_cc_forward)+(g-1);\n    for (unsigned j=0; j<g; ++j)\n    for (unsigned k=0; k<h/2; k+=4) {\n        mldsa_cc_s *a=p+j*(2*h)+k;\n        mldsa_cc_v x=mldsa_cc_load(a),y=mldsa_cc_load(a+h/2),u=mldsa_cc_load(a+h),v=mldsa_cc_load(a+h+h/2);\n        if (rev) {\n            mldsa_cc_wide(&x,&y,t[g+2*j],rev,f0); mldsa_cc_wide(&u,&v,t[g+2*j+1],rev,f0);\n            mldsa_cc_wide(&x,&u,t[j],rev,f1); mldsa_cc_wide(&y,&v,t[j],rev,f1);\n        } else {\n            mldsa_cc_wide(&x,&u,t[j],rev,f0); mldsa_cc_wide(&y,&v,t[j],rev,f0);\n            mldsa_cc_wide(&x,&y,t[g+2*j],rev,f1); mldsa_cc_wide(&u,&v,t[g+2*j+1],rev,f1);\n        }\n        mldsa_cc_store(a,x); mldsa_cc_store(a+h/2,y); mldsa_cc_store(a+h,u); mldsa_cc_store(a+h+h/2,v);\n    }\n}\n\n#if 4 == 4*1\n/* Bottom three layers stay in a pair of vector registers. */\nstatic inline void mldsa_cc_bottom(mldsa_cc_s *p,unsigned rev,unsigned f0,unsigned f1,unsigned f2) {\n    const mldsa_cc_tw *table = (rev ? mldsa_cc_inverse : mldsa_cc_forward) + (@N@/(2*4)-1);\n    for (unsigned k=0;k<@N@/2;k+=4) {\n        mldsa_cc_v x=mldsa_cc_load(p+2*k),y=mldsa_cc_load(p+2*k+4);\n#if mldsa_cc_NEON\n        const mldsa_cc_s *w=(rev ? mldsa_cc_iw : mldsa_cc_fw)+k, *z=(rev ? mldsa_cc_iz : mldsa_cc_fz)+k;\n        if (rev) mldsa_cc_perm(&x,&y,1,0);\n        else mldsa_cc_wide(&x,&y,table[k/4],rev,f0);\n        if (rev) mldsa_cc_edge(&x,&y,mldsa_cc_load(w),mldsa_cc_load(z),rev,f0);\n        else mldsa_cc_perm(&x,&y,4/2,0);\n        if (!rev) mldsa_cc_edge(&x,&y,mldsa_cc_load(w+@N@/2),mldsa_cc_load(z+@N@/2),rev,f1);\n        const int32x4_t a=(x),b=(y);\n        x=(vtrn1q_s32(a,b)); y=(vtrn2q_s32(a,b));\n        if (rev) mldsa_cc_edge(&x,&y,mldsa_cc_load(w+@N@/2),mldsa_cc_load(z+@N@/2),rev,f1);\n        else mldsa_cc_edge(&x,&y,mldsa_cc_load(w),mldsa_cc_load(z),rev,f2);\n        mldsa_cc_perm(&x,&y,rev ? 4/2 : 1,1);\n        if (rev) mldsa_cc_wide(&x,&y,table[k/4],rev,f2);\n#else\n        if (rev) mldsa_cc_short(&x,&y,1,k,rev,f0);\n        else mldsa_cc_wide(&x,&y,table[k/4],rev,f0);\n        mldsa_cc_short(&x,&y,4/2,k,rev,f1);\n        if (rev) mldsa_cc_wide(&x,&y,table[k/4],rev,f2);\n        else mldsa_cc_short(&x,&y,1,k,rev,f2);\n#endif\n        mldsa_cc_store(p+2*k,x); mldsa_cc_store(p+2*k+4,y);\n    }\n}\n#endif\n#ifdef __cplusplus\nextern \"C\" {\n#endif\nstatic inline void mldsa_ntt(int32_t *p);\nstatic inline void mldsa_inv_ntt(int32_t *p);\nstatic inline void mldsa_pointwise(int32_t *r, const int32_t *a, const int32_t *b);\n\nstatic inline void mldsa_ntt(int32_t *p) {\n@ntt_calls@\n}\nstatic inline void mldsa_inv_ntt(int32_t *p) {\n@inv_ntt_calls@\n}\nstatic inline void mldsa_pointwise(int32_t *r, const int32_t *a, const int32_t *b) {\n#if 1 == 1 && defined(__GNUC__) && !defined(__clang__)\n#pragma GCC unroll 4\n#endif\n    for (unsigned i=0; i<@N@/1; i+=4) {\n#if 1 == 2\n        mldsa_cc_v xe,xo,ye,yo;\n#if mldsa_cc_NEON\n        const int32x4x2_t left=vld2q_s32(a+2*i), right=vld2q_s32(b+2*i);\n        xe=left.val[0]; xo=left.val[1]; ye=right.val[0]; yo=right.val[1];\n#else\n        for (unsigned j=0; j<4; ++j) {\n            unsigned t=2*(i+j);\n            xe.a[j]=a[t]; xo.a[j]=a[t+1]; ye.a[j]=b[t]; yo.a[j]=b[t+1];\n        }\n#endif\n        const mldsa_cc_v high=mldsa_cc_twist(xo,mldsa_cc_load(mldsa_cc_gamma_w+i),mldsa_cc_load(mldsa_cc_gamma_z+i));\n        const mldsa_cc_v even=mldsa_cc_exit(mldsa_cc_dot(xe,high,ye,yo));\n        const mldsa_cc_v odd=mldsa_cc_exit(mldsa_cc_dot(xe,xo,yo,ye));\n#if mldsa_cc_NEON\n        const int32x4x2_t pair={{even,odd}};\n        vst2q_s32(r+2*i,pair);\n#else\n        for (unsigned j=0; j<4; ++j) {\n            r[2*(i+j)]=even.a[j]; r[2*(i+j)+1]=odd.a[j];\n        }\n#endif\n#else\n        mldsa_cc_store(r+i,mldsa_cc_exit(mldsa_cc_mul(mldsa_cc_load(a+i),mldsa_cc_load(b+i))));\n#endif\n    }\n}\n#ifdef __cplusplus\n}\n#endif\n#undef mldsa_cc_NEON\n#undef mldsa_cc_cast\n"
  let params := [("@P@", toString P), ("@N@", toString N), ("@HALF@", toString halfRadix),
    ("@PINV@", toString Pinv), ("@SCALE@", pairText scale), ("@BAR@", pairText 1),
    ("@POS@", flag positive), ("@ntt@", weights (table false)), ("@inv_ntt@", weights (table true)),
    ("@gamma_w@", plane ((List.range M).map gamma) false),
    ("@gamma_z@", plane ((List.range M).map gamma) true),
    ("@ntt_w@", plane (shortPlane false) false), ("@ntt_z@", plane (shortPlane false) true),
    ("@inv_ntt_w@", plane (shortPlane true) false), ("@inv_ntt_z@", plane (shortPlane true) true),
    ("@ntt_calls@", calls false forward), ("@inv_ntt_calls@", calls true inverse)]
  params.foldl (fun t kv => t.replace kv.1 kv.2) src
def main : IO Unit := IO.print render

/-- info: 'Neon.ntt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Neon.ntt
/-- info: 'Neon.inv_ntt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Neon.inv_ntt
/-- info: 'Neon.pointwise' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Neon.pointwise
/-- info: 'Neon.signedWide' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Neon.signedWide
/-- info: 'Neon.pointMemory' does not depend on any axioms -/
#guard_msgs in
#print axioms Neon.pointMemory
/-- info: 'Neon.noAlias' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Neon.noAlias
/-- info: 'Neon.shuffles' does not depend on any axioms -/
#guard_msgs in
#print axioms Neon.shuffles
/-- info: 'Neon.traversal' does not depend on any axioms -/
#guard_msgs in
#print axioms Neon.traversal
/-- info: 'Neon.fusedInPlace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Neon.fusedInPlace
