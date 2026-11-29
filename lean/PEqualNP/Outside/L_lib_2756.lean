import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2756

noncomputable def peak {I : Type*} [Fintype I] [Nonempty I] (f : I → Int) : Int :=
  Finset.univ.sup' Finset.univ_nonempty f

theorem le_peak {I : Type*} [Fintype I] [Nonempty I] (f : I → Int) (i : I) :
    f i ≤ peak f := Finset.le_sup' f (Finset.mem_univ i)

theorem peak_le {I : Type*} [Fintype I] [Nonempty I] (f : I → Int) {a : Int}
    (h : ∀ i, f i ≤ a) : peak f ≤ a :=
  Finset.sup'_le _ _ (fun i _ => h i)

theorem peak_attained {I : Type*} [Fintype I] [Nonempty I] (f : I → Int) :
    ∃ i, peak f = f i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨i, le_antisymm (peak_le _ fun j => hi j (Finset.mem_univ j)) (le_peak _ _)⟩

abbrev Column (T : Type*) := Option T
abbrev Matching (T : Type*) := Equiv.Perm (Column T)

def matchingWeight {T : Type*} [Fintype T] (z : Column T → T → Int) (p : Matching T) : Int :=
  ∑ i, z (p (some i)) i

theorem swapWeight {T : Type*} [Fintype T] [DecidableEq T]
    (z : Column T → T → Int) (p : Matching T) (i : T) :
    let q : Matching T := (Equiv.swap none (some i)).trans p
    q none ≠ p none ∧ matchingWeight z q + z (q none) i =
      matchingWeight z p + z (p none) i := by
  classical
  dsimp only
  constructor
  · simp
  · unfold matchingWeight
    rw [← Finset.univ.sum_erase_add (fun j => z (((Equiv.swap none (some i)).trans p) (some j)) j)
      (Finset.mem_univ i), ← Finset.univ.sum_erase_add (fun j => z (p (some j)) j)
      (Finset.mem_univ i)]
    have same : ∑ j ∈ Finset.univ.erase i, z (((Equiv.swap none (some i)).trans p) (some j)) j =
        ∑ j ∈ Finset.univ.erase i, z (p (some j)) j := by
      apply Finset.sum_congr rfl
      intro j hj
      have ne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Equiv.swap_apply_of_ne_of_ne, ne]
    rw [same]
    simp
    omega

theorem omitColumn {T : Type*} [Fintype T] [DecidableEq T]
    (z : Column T → T → Int) (bad : Column T) (i : T) :
    ∃ p : Matching T, p none ≠ bad ∧
      peak (fun q => matchingWeight z q + z (q none) i) =
        matchingWeight z p + z (p none) i := by
  obtain ⟨p, hp⟩ := peak_attained (fun q => matchingWeight z q + z (q none) i)
  by_cases h : p none = bad
  · obtain ⟨ne, hw⟩ := swapWeight z p i
    exact ⟨_, h ▸ ne, hp.trans hw.symm⟩
  · exact ⟨p, h, hp⟩

abbrev Coord (k : Nat) := Fin (k+1)

def Physical {k : Nat} (visible : Coord k → Bool) (L : (Coord k → Int) → Prop) : Prop :=
    ∃ n p q : Nat, let P := Fin (p+1)
      ∃ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
          (port : (Coord k) → P) (bit : P → Bool) (u v : Fin q → P) (A : Fin q → Finset Int),
        G.Connected ∧ (∀ a b, G.Adj a b → side a ≠ side b) ∧
        (∀ i, side (tip i) = false) ∧ (∀ i, bit (port i) = visible i) ∧
        (∀ e x y z, x ∈ A e → z ∈ A e → x % 2 = y % 2 → y % 2 = z % 2 →
          x ≤ y → y ≤ z → y ∈ A e) ∧
        ∀ z, L z ↔ z 0 = 0 ∧ ∃ (h : P → Int) (H : Fin n → Int)
          (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
          (∀ i, h (port i) = z i) ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
          (∀ a b, G.Adj a b → |H a-H b| = 1) ∧
          (∀ i, H (tip i) = 6*(2*h i+(if bit i then 1 else 0))) ∧
          ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
            2*(h (v e)-h (u e))+(if bit (v e) then 1 else 0)-
              (if bit (u e) then 1 else 0) ∈ A e

def residueColor (h : Int) : Fin 3 :=
  ⟨(h % 3).toNat, by have := Int.emod_lt_of_pos h (by decide : (0:Int) < 3); omega⟩

theorem residueColor_val (h : Int) : ((residueColor h).val : Int) = h % 3 := by
  simp [residueColor, Int.emod_nonneg]

theorem unitStep {x y : Int} (h : |x-y| = 1) : x-y = 1 ∨ x-y = -1 := by
  rcases le_total 0 (x-y) with hp | hn
  · exact Or.inl (by rwa [abs_of_nonneg hp] at h)
  · right
    rw [abs_of_nonpos hn] at h
    omega

theorem commonParity {N : Type*} {G : SimpleGraph N} (conn : G.Connected)
    (H K : N → Int) (uH : ∀ a b, G.Adj a b → |H a-H b| = 1)
    (uK : ∀ a b, G.Adj a b → |K a-K b| = 1)
    (s : N) (hs : H s % 2 = K s % 2) (a : N) : H a % 2 = K a % 2 := by
  have walk := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (conn s a)
  induction walk with
  | refl => exact hs
  | tail _ adj ih =>
    have h := unitStep (uH _ _ adj)
    have k := unitStep (uK _ _ adj)
    omega

noncomputable def blend {k : Nat} {I : Type*} [Fintype I] [Nonempty I]
    (c : I → Int) (z : I → Coord k → Int) (i : Coord k) : Int :=
  peak (fun j => c j + z j i) - peak (fun j => c j + z j 0)

theorem physicalBlend {k : Nat} {visible : Coord k → Bool} {L : (Coord k → Int) → Prop}
    (phys : Physical visible L) {I : Type*} [Fintype I] [Nonempty I]
    (c : I → Int) (z : I → Coord k → Int) (good : ∀ j, L (z j)) :
    L (blend c z) := by
  classical
  obtain ⟨n,m,q,G,side,tip,port,bit,u,v,A,conn,_,_,_,conv,rep⟩ := phys
  choose h H f mid props using fun j => ((rep _).mp (good j)).2
  let anchor := peak (fun j => c j + z j 0)
  let h' := fun a => peak (fun j => c j + h j a) - anchor
  let H' := fun a => peak (fun j => 12*c j + H j a) - 12*anchor
  have tipHeight (i) : H' (tip i) = 6*(2*h' i+(if bit i then 1 else 0)) := by
    obtain ⟨j, hj⟩ := peak_attained (fun j => c j + h j i)
    obtain ⟨l, hl⟩ := peak_attained (fun j => 12*c j + H j (tip i))
    have hj' := le_peak (fun j => 12*c j + H j (tip i)) j
    have hl' := le_peak (fun j => c j + h j i) l
    have sj := (props j).2.2.2.1 i
    have sl := (props l).2.2.2.1 i
    dsimp [H', h']
    omega
  refine (rep _).mpr ⟨by simp [blend], h', H', fun a => residueColor (H' a), fun _ => 1, ?_, ?_, ?_, tipHeight, ?_⟩
  · intro i
    simp only [h', anchor, blend, (fun j => (props j).1 i)]
  · intro a
    exact (residueColor_val _).symm
  · intro a b hab
    obtain ⟨j,hj⟩ := peak_attained (fun j => 12*c j + H j a)
    obtain ⟨l,hl⟩ := peak_attained (fun j => 12*c j + H j b)
    have jb := le_peak (fun j => 12*c j + H j b) j
    have la := le_peak (fun j => 12*c j + H j a) l
    have js := unitStep ((props j).2.2.1 a b hab)
    have ls := unitStep ((props l).2.2.1 a b hab)
    have parity := commonParity conn (H j) (H l) (props j).2.2.1 (props l).2.2.1
      (tip 0) (by have sj := (props j).2.2.2.1 0; have sl := (props l).2.2.2.1 0; omega) b
    dsimp [H']
    rw [hj, hl]
    have diff : 12*c j + H j a - 12*anchor - (12*c l + H l b - 12*anchor) = 1 ∨
        12*c j + H j a - 12*anchor - (12*c l + H l b - 12*anchor) = -1 := by omega
    rcases diff with hp | hn
    · rw [hp]; decide
    · rw [hn]; decide
  · intro e
    have tipZero (i) : residueColor (H' (tip i)) = 0 := by
      apply Fin.ext
      simp [residueColor, tipHeight]
      omega
    refine ⟨by change (1 : Fin 3) ≠ residueColor (H' (tip (u e))); rw [tipZero]; decide,
      by change (1 : Fin 3) ≠ residueColor (H' (tip (v e))); rw [tipZero]; decide, ?_⟩
    obtain ⟨j, hj⟩ := peak_attained (fun j => c j + h j (u e))
    obtain ⟨l, hl⟩ := peak_attained (fun j => c j + h j (v e))
    have jv := le_peak (fun j => c j + h j (v e)) j
    have lu := le_peak (fun j => c j + h j (u e)) l
    have wj := ((props j).2.2.2.2 e).2.2
    have wl := ((props l).2.2.2.2 e).2.2
    apply conv e _ _ _ wj wl <;> dsimp [h'] <;> omega

theorem helly {k B m : Nat} (enough : k+1 ≤ B) (visible : Coord k → Bool)
    (L : Fin m → (Coord k → Int) → Prop) (phys : ∀ j, Physical visible (L j))
    (small : ∀ S : Finset (Fin m), S.card ≤ B → ∃ z, ∀ j ∈ S, L j z) :
    ∃ z, ∀ j, L j z := by
  classical
  suffices all : ∀ S : Finset (Fin m), ∃ z, ∀ j ∈ S, L j z by
    simpa using all Finset.univ
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases few : S.card ≤ B
    · exact small S few
    · have size : Fintype.card (Column (Coord k)) ≤ Fintype.card S := by
        simp [Column, Coord]
        omega
      obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le size
      choose z good using fun col => ih (S.erase (pick col).val) (Finset.erase_ssubset (pick col).property)
      let w := matchingWeight z
      let vectors := fun p : Matching (Coord k) => z (p none)
      refine ⟨blend w vectors, ?_⟩
      intro j hj
      obtain ⟨bad, only⟩ : ∃ bad, ∀ col, (pick col).val = j → col = bad := by
        by_cases matched : ∃ col, (pick col).val = j
        · obtain ⟨col, hc⟩ := matched
          exact ⟨col, fun d hd => pick.injective (Subtype.ext (hd.trans hc.symm))⟩
        · exact ⟨none, fun d hd => (matched ⟨d, hd⟩).elim⟩
      let R := {p : Matching (Coord k) // p none ≠ bad}
      have : Nonempty R := by
        obtain ⟨p,hp,_⟩ := omitColumn z bad 0
        exact ⟨⟨p,hp⟩⟩
      have peakEq (i : Coord k) : peak (fun p : R => w p.val + vectors p.val i) =
          peak (fun p => w p + vectors p i) := by
        apply le_antisymm
        · exact peak_le _ fun p => le_peak (fun q => w q + vectors q i) p.val
        · obtain ⟨p,hp,hmax⟩ := omitColumn z bad i
          rw [show peak (fun p => w p + vectors p i) = w p + vectors p i from hmax]
          exact le_peak (fun q : R => w q.val + vectors q.val i) ⟨p,hp⟩
      have eligible (p : R) : L j (vectors p.val) := by
        apply good (p.val none) j
        exact Finset.mem_erase.mpr ⟨fun eq => p.property (only _ eq.symm), hj⟩
      have hb := physicalBlend (phys j) (fun p : R => w p.val) (fun p => vectors p.val) eligible
      convert hb using 1
      funext i
      simp only [blend, peakEq]

def nextPort {k : Nat} (j : Coord k) : Coord k :=
  if h : j.val < k then ⟨j.val+1, by omega⟩ else 0

def pathTip {k : Nat} (i : Coord k) : Fin (12*k+1) :=
  ⟨12*i.val, by have := i.isLt; omega⟩

def wall {k : Nat} (j : Coord k) : Finset Int :=
  if j.val = k then {-2} else {-2,0}

def piece {k : Nat} (j : Coord k) (z : Coord k → Int) : Prop :=
  z 0 = 0 ∧ (∃ H : Fin (12*k+1) → Int,
    (∀ a b, (SimpleGraph.pathGraph _).Adj a b → |H a-H b| = 1) ∧
    ∀ i, H (pathTip i) = 12*z i) ∧ 2*(z (nextPort j)-z j) ∈ wall j

theorem piecePhysical {k : Nat} (j : Coord k) : Physical (fun _ => false) (piece j) := by
  refine ⟨12*k+1, k, 1, SimpleGraph.pathGraph _, fun a => decide (a.val % 2 = 1),
    pathTip, id, fun _ => false, fun _ => j, fun _ => nextPort j, fun _ => wall j,
    SimpleGraph.connected_pathGraph_add_one _, ?_, ?_, fun _ => rfl, ?_, ?_⟩
  · intro a b hab
    have h := SimpleGraph.pathGraph_adj.mp hab
    simp only [ne_eq, decide_eq_decide]
    omega
  · intro i
    change decide (12*i.val % 2 = 1) = false
    simp only [decide_eq_false_iff_not]
    omega
  · intro _ x y z hx hz hxy hyz hle hge
    dsimp at hx hz ⊢
    by_cases hj : j.val = k <;> simp [wall, hj] at hx hz ⊢ <;> omega
  · intro z
    constructor
    · rintro ⟨zero,⟨H,step,tips⟩,hw⟩
      refine ⟨zero,z,H,fun a => residueColor (H a),fun _ => 1,fun _ => rfl,?_,step,?_,?_⟩
      · exact fun a => (residueColor_val _).symm
      · intro i
        simp [tips]
        ring
      · intro e
        have tipZero (i) : residueColor (H (pathTip i)) = 0 := by
          apply Fin.ext
          simp [residueColor,tips]
          omega
        simpa [tipZero] using hw
    · rintro ⟨zero,h,H,f,mid,ports,_,step,tips,walls⟩
      have ports' (i) : h i = z i := ports i
      refine ⟨zero,⟨H,step,?_⟩,?_⟩
      · intro i
        have eq := tips i
        simp [ports'] at eq
        omega
      · simpa [ports'] using (walls 0).2.2

def ramp (cut x : Nat) : Int :=
  if x ≤ 12*cut then (x % 2 : Nat) else
    if x ≤ 12*(cut+1) then (x : Int)-12*(cut : Int) else 12+(x % 2 : Nat)

theorem rampStep (c x : Nat) : |ramp c x - ramp c (x+1)| = 1 := by
  unfold ramp
  split_ifs <;> rw [abs_eq_max_neg] <;> omega

def threshold {k : Nat} (cut i : Coord k) : Int := if cut.val < i.val then 1 else 0

theorem rampTip {k : Nat} (cut i : Coord k) :
    ramp cut.val (pathTip i).val = 12*threshold cut i := by
  change ramp cut.val (12*i.val) = 12*threshold cut i
  unfold ramp threshold
  split_ifs <;> omega

theorem thresholdPiece {k : Nat} {cut j : Coord k} (ne : j ≠ cut) :
    piece j (threshold cut) := by
  refine ⟨by simp [threshold], ⟨fun x => ramp cut.val x.val, ?_, rampTip cut⟩, ?_⟩
  · intro a b hab
    rcases SimpleGraph.pathGraph_adj.mp hab with fwd | bwd
    · simpa only [← fwd] using rampStep cut.val a.val
    · rw [abs_sub_comm]
      simpa only [← bwd] using rampStep cut.val b.val
  · have different : j.val ≠ cut.val := fun h => ne (Fin.ext h)
    have cj := cut.isLt
    have jj := j.isLt
    simp only [nextPort, threshold, wall]
    split_ifs <;> simp_all <;> omega

theorem noCommon {k : Nat} : ¬ ∃ z, ∀ j : Coord k, piece j z := by
  rintro ⟨z,good⟩
  have descending (i : Fin k) : z i.succ ≤ z i.castSucc := by
    have h := (good i.castSucc).2.2
    have hi : i.val < k := i.isLt
    simp [nextPort,wall,hi,hi.ne] at h
    change 2 * (z i.succ - z i.castSucc) = -2 ∨ z i.succ - z i.castSucc = 0 at h
    omega
  have below (i : Coord k) : z i ≤ z 0 := by
    induction i using Fin.induction with
    | zero => exact le_rfl
    | succ i ih => exact (descending i).trans ih
  have last := (good (Fin.last k)).2.2
  simp [wall,nextPort] at last
  have := below (Fin.last k)
  omega

theorem missingPiece {k B : Nat} (lt : B < k+1) (S : Finset (Coord k)) (hs : S.card ≤ B) :
    ∃ z, ∀ j ∈ S, piece j z := by
  classical
  have missing : ∃ cut : Coord k, cut ∉ S := by
    by_contra! h
    have all : S = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    simp [all, Coord] at hs
    omega
  obtain ⟨cut,hc⟩ := missing
  exact ⟨threshold cut, fun j hj => thresholdPiece (fun eq => hc (eq ▸ hj))⟩

end PEqualNP.Outside.L_lib_2756

open PEqualNP.Outside.L_lib_2756 in
theorem PEqualNP.Outside.L_lib_2756 : (∀ k B : Nat, let T := Fin (k+1)
  let Z := T → Int
  let physical := fun (visible : T → Bool) (L : Z → Prop) =>
    ∃ n p q : Nat, let P := Fin (p+1)
      ∃ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
          (port : T → P) (bit : P → Bool) (u v : Fin q → P) (A : Fin q → Finset Int),
        G.Connected ∧ (∀ a b, G.Adj a b → side a ≠ side b) ∧
        (∀ i, side (tip i) = false) ∧ (∀ i, bit (port i) = visible i) ∧
        (∀ e x y z, x ∈ A e → z ∈ A e → x % 2 = y % 2 → y % 2 = z % 2 →
          x ≤ y → y ≤ z → y ∈ A e) ∧
        ∀ z, L z ↔ z 0 = 0 ∧ ∃ (h : P → Int) (H : Fin n → Int)
          (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
          (∀ i, h (port i) = z i) ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
          (∀ a b, G.Adj a b → |H a-H b| = 1) ∧
          (∀ i, H (tip i) = 6*(2*h i+(if bit i then 1 else 0))) ∧
          ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
            2*(h (v e)-h (u e))+(if bit (v e) then 1 else 0)-
              (if bit (u e) then 1 else 0) ∈ A e
  (∀ (m : Nat) (visible : T → Bool) (L : Fin m → Z → Prop), visible 0 = false →
    (∀ j, physical visible (L j)) →
    ((∀ S : Finset (Fin m), S.card ≤ B → ∃ z : Z, ∀ j ∈ S, L j z) →
      ∃ z : Z, ∀ j, L j z)) ↔ k+1 ≤ B) := by
  intro k B
  constructor
  · intro universal
    by_contra hB
    have lt : B < k+1 := Nat.lt_of_not_ge hB
    exact noCommon (universal (k+1) (fun _ => false) piece rfl piecePhysical (missingPiece lt))
  · intro enough m visible L _ phys small
    exact helly enough visible L phys small
