import Init

-- Exact GELU fit in the coordinate u = 2*x/11. An entry (k,n) denotes
-- n copies of T_k(u), with a common denominator for the whole row.
-- The eight affine rows below have denominator 2^32.
private abbrev Row := List (Nat × Int)

-- Chebyshev identity: 2 T_k T_i = T_(k+i) + T_|k-i|.
-- Each join represents T_k * a + b and doubles the denominator.
private def join (k : Nat) (a b : Row) : Row :=
  a.flatMap (fun (i,n) => [(k+i,n), ((k-i)+(i-k),n)]) ++
    b.map (fun (i,n) => (i,2*n))

private def line (m c : Int) : Row := [(2,m), (0,c)]

private def gelu : Row :=
  let s3 := join 4 (line (-17376) 41568) (line (-172480) 372608)
  let s6 := join 4 (line (-2708048) 5244960) (line (-16640264) 28770884)
  let s10 := join 4 (line (-307350608) 471907560) (line (-1079929840) 1490820464)
  let s13 := join 4 (line (-5526331784) 7082605384) (line (-13077110816) 22741657092)
  let s15 := join 16 (join 8 s3 s6) (join 8 s10 s13)
  -- s15 has denominator 2^35. The last operations give u*(11/4 + u*s15).
  join 1 (join 1 s15 [(0,11 * 2^33)]) []

-- Independent target in ascending order, with denominator 2^32.
private def target : List Int := [7391549413, 11811160064, 5241912669, 0, -1164997794, 0, 512387203, 0, -253881274, 0, 123635917, 0, -56547135, 0, 23920900, 0, -9323629, 0, 3351281, 0, -1113969, 0, 343642, 0, -98747, 0, 26528, 0, -6670, 0, 1512, 0, -543]

private def coeff (k : Nat) : Int :=
  gelu.foldl (fun acc (i,n) => if i == k then acc+n else acc) 0

theorem gelu_coefficients :
    (gelu.all (fun t => t.1 ≤ 32) &&
     decide ((List.range 33).map coeff = target.map (fun n => n * 2^5))) = true := by
  decide +kernel

/-- info: 'gelu_coefficients' does not depend on any axioms -/
#guard_msgs in
#print axioms gelu_coefficients
#print axioms gelu_coefficients
