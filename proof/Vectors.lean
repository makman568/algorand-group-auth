import GroupAuth

/-!
# The conformance vectors

Prints `vectors/perSenderGroup.json`: for each group, its senders and flags, and at each
position the perSenderGroup check's decision (`outcome`) and the uint64 mask a leader there
would compute (`chainMaskU64`). Run from `proof/`:

    lake env lean --run Vectors.lean > ../vectors/perSenderGroup.json

The groups:

* every pattern of senders over one to four positions, up to renaming, with
  every combination of `RekeyTo` and `CloseRemainderTo` at every position;
* every pattern over five to seven positions, with neither;
* 32 groups of 16 and 32 of 17 over three senders, from a fixed generator,
  with about one position in eight rekeying and one in eight closing;
* 65 positions from one sender, the size check's negative control;
* 16 groups of each size from 8 to 15 over four senders, and 16 of 16 and 16
  of 17 over eight, from the same generator with its own seed;
* at each size from 8 to 17, three shapes: every position its own sender, so
  every one a leader; one sender, then a second at the last two positions, so
  a leader just before the end; and four senders in turn.
-/

open GroupAuth

/-- Every sender pattern of length `n` up to renaming: each sender is at most
one more than the largest before it. -/
def patterns : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
    (patterns n).flatMap fun p =>
      let top := p.foldl max 0
      (List.range (top + 1)).map fun s => p ++ [s + 1]

/-- The four ways a position can leave its sender: neither, a rekey, a
close-out, or both. -/
def flagsOf (code : Nat) : Bool × Bool := (code % 2 == 1, code / 2 % 2 == 1)

/-- Every assignment of flags to `n` positions. -/
def flagLists : Nat → List (List (Bool × Bool))
  | 0 => [[]]
  | n + 1 => (flagLists n).flatMap fun fs => (List.range 4).map fun c => fs ++ [flagsOf c]

def mkGroup (senders : List Nat) (flags : List (Bool × Bool)) : Group :=
  ⟨(senders.zip flags).zipIdx.map fun ((s, r, c), k) => ⟨s, r, c, k⟩, true⟩

/-- A 64-bit linear congruential generator; only its high bits are used. -/
def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `n` positions over senders 1 to `k`, each rekeying or closing with
probability one in eight, from seed `x`. -/
def sample (k n x : Nat) : List Nat × List (Bool × Bool) × Nat :=
  (List.range n).foldl (fun (ss, fs, x) _ =>
    let x1 := lcg x
    let x2 := lcg x1
    let f := x2 / 2 ^ 61
    (ss ++ [x1 / 2 ^ 32 % k + 1], fs ++ [(f == 0, f == 1)], x2)) ([], [], x)

/-- Groups over senders 1 to `k`, one of each size in `sizes`, from seed `x`. -/
def sampled (k : Nat) (sizes : List Nat) (x : Nat) : List Group :=
  (sizes.foldl
    (fun (acc, x) n => let (ss, fs, x') := sample k n x; (acc ++ [mkGroup ss fs], x'))
    ([], x)).1

/-- The three shapes of `n` positions with no rekey or close-out. -/
def shapes (n : Nat) : List Group :=
  let none := List.replicate n (false, false)
  [mkGroup ((List.range n).map (· + 1)) none,
   mkGroup (List.replicate (n - 2) 1 ++ [2, 2]) none,
   mkGroup ((List.range n).map (· % 4 + 1)) none]

def hex64 (m : UInt64) : String :=
  let digits := (Nat.toDigits 16 m.toNat)
  "\"0x" ++ String.ofList (List.replicate (16 - digits.length) '0' ++ digits) ++ "\""

def jsonList (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

def bit (b : Bool) : String := if b then "1" else "0"

def outcomeName : Outcome → String
  | .fault => "\"fault\""
  | .follower => "\"follower\""
  | .leader _ => "\"leader\""

def groupLine (G : Group) : String :=
  let ps := List.range G.size
  "{\"senders\":" ++ jsonList (G.txns.map fun t => toString t.sender) ++
    ",\"rekeys\":" ++ jsonList (G.txns.map fun t => bit t.rekeys) ++
    ",\"closes\":" ++ jsonList (G.txns.map fun t => bit t.closes) ++
    ",\"outcomes\":" ++ jsonList (ps.map fun i => outcomeName (outcome G i)) ++
    ",\"masks\":" ++ jsonList (ps.map fun i => match chainMaskU64 G i with
      | some m => hex64 m
      | none => "null") ++ "}"

def groups : List Group :=
  let small := (List.range 4).flatMap fun k =>
    (patterns (k + 1)).flatMap fun p => (flagLists (k + 1)).map (mkGroup p)
  let medium := [5, 6, 7].flatMap fun n =>
    (patterns n).map fun p => mkGroup p (List.replicate n (false, false))
  let threeSenders := sampled 3 ([16, 17].flatMap fun n => List.replicate 32 n) 20261209
  let big := mkGroup (List.replicate 65 1) (List.replicate 65 (false, false))
  let moreSenders := sampled 4 ((List.range 8).flatMap fun k => List.replicate 16 (k + 8)) 20261211 ++
    sampled 8 ([16, 17].flatMap fun n => List.replicate 16 n) 20261212
  let shaped := (List.range 10).flatMap fun k => shapes (k + 8)
  small ++ medium ++ threeSenders ++ [big] ++ moreSenders ++ shaped

def main : IO Unit := do
  IO.println "{"
  IO.println "\"format\":\"group-auth-perSenderGroup-vectors/1\","
  IO.println s!"\"maxGroupSize\":{maxGroup},"
  IO.println "\"groups\":["
  let gs := groups
  let lines := gs.map groupLine
  IO.println (",\n".intercalate lines)
  IO.println "]"
  IO.println "}"
