import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130846__k12
open PEqualNP.CircuitLowerBounds

abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d

theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))

theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [bin, flipOp, BitVec.and_comm, BitVec.or_comm]

theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  all_goals simp_all [flipOp, allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)

theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩

theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩

theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit, zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit, neg, i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm, h, bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm, h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm, h, bit_neg, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by simp [neg, zero, one])
  · rintro rfl; exact h.1 (by simp [neg, zero, one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h

def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime, bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_or,
        Bool.or_false, Bool.true_or, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx, hy, bit_neg, bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin, bit_zero, bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg, zero, one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this

theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)

theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl

private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))

theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime, bit_zero, bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, by simp, Live.stop hp, by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by cases k <;> simp [kept, mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, if_pos h, if_pos (this.mpr h)]
  · simp only [cost, if_neg h, if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost, ca, cb, both_constant op ca cb]
    · simp [cost, ca, cb]
    · simp [cost, ca, cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (by simp), fun _ h => available_cons _ h, by simp [cost, ca, cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (by simp), by simp [mass, cost, nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept, hn, ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv; simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid, kept, h, hab, ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j = a <;> by_cases bj : j = b <;> simp_all [ka, kb]
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) hv
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map, Function.comp_def, table_observe]
  rw [e, nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, by simp, ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, by simp, aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) : observe (rename f a) = restrictRows f (observe a) := by
  funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left (by simp)) hv

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [ka, kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = Nat.testBit r 0 := by
  rw [Nat.testBit_zero]
  show (r % 2 == 1) = decide (r % 2 = 1)
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2, if_neg h0, if_neg h1, if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin, h0, h1, h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; simpa using h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp [plainWord, this]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi); simp [plainWord, this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h

theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)

def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && ((T.testBit q ^^ flip) == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hv⟩, hr⟩, hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, (hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1.2
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j, hj, h⟩
    · exact Or.inr (Or.inl ⟨false, funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true, funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r; exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, hv⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        exact (by simpa using (hr r.val r.isLt).2 : T.testBit (rowOf vs w r.val) = G.testBit r.val)
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := by simpa using hfu
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2
        cases ht : T.testBit (rowOf vs w r.val) <;> cases hg : G.testBit r.val <;> simp_all
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        exact (by simpa using (hr r.val r.isLt).2 : T.testBit (rowOf vs w r.val) = G.testBit r.val)
      rw [obs]; exact hL
    · have hu : u = true := by simpa using hfu
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2
        cases ht : T.testBit (rowOf vs w r.val) <;> cases hg : G.testBit r.val <;> simp_all
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩

def bl (b : Bool) : Nat := bif b then 1 else 0
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC, kept]
  · simp only [kept, ite_true, mass_cons]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW, kept, List.map_map, Function.comp_def, RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; simp at h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka with | false => rfl | true => simp [hka rfl], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; simp at h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb with | false => rfl | true => simp [hkb rfl], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega

theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          simp only [Nat.testBit_zero]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
            simp [h1, h2, Nat.add_mod] at h0 ⊢
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        simp at hb ⊢
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
          simp [Nat.testBit_zero, h1, h2] at h0 <;> omega
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega

theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega

theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha

theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega

theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp [hi]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hv0]

theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne

def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))

theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp [mkRep]
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _

theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp [hj]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj

def packU (blkM N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => Nat.lor (bif tbF w p then blkM else 0) (Nat.mul (packU blkM N w ps) (Nat.pow 2 N))

theorem packU_lt (N w : Nat) : ∀ P : List Nat, packU (Nat.sub (Nat.pow 2 N) 1) N w P < 2 ^ (P.length * N)
  | [] => by simp [packU]
  | p :: ps => by
    have ih := packU_lt N w ps
    unfold packU
    rw [List.length_cons, Nat.succ_mul, tbF_eq]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)

theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) N w P).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp at hi
  | p :: ps, i, j, hi, hj => by
    unfold packU
    rw [tb_lor, tbF_eq]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) N w ps) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N = packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp [show ¬(j ≥ N) by omega]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp [Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp [hj]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N = packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp at hi; exact hi) hj

def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => Nat.lor (bif tbF w q then 1 else 0) (Nat.mul (packVraw w qs) 2)

theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w Q < 2 ^ Q.length
  | [] => by simp [packVraw]
  | q :: qs => by
    have ih := packVraw_lt w qs
    unfold packVraw; rw [List.length_cons, Nat.pow_succ, tbF_eq]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w qs * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w Q).testBit j = w.testBit Q[j]
  | [], _, hj => by simp at hj
  | q :: qs, j, hj => by
    unfold packVraw; rw [tb_lor, tbF_eq]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w qs) 2).testBit 0 = false := by
        change (packVraw w qs * 2).testBit 0 = false
        rw [show packVraw w qs * 2 = packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]; simp
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w qs * 2).testBit (j' + 1) = _
      rw [show packVraw w qs * 2 = packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp at hj; exact hj)

theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp [hvp, hvq] at hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; simp)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · rw [if_pos h] at e2 ⊢; exact e2
      · rw [if_neg h] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H

def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))

theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv

theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp [Ne.symm h]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)

theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; simp
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; simp
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e

theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx

theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl

theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest

def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd, Bool.true_and] at h3; rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]; simp
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd, Bool.true_and] at h3; rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (by simp)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (by simp [hj])
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; simpa [show (permN [] : Nat → Nat) = id from rfl] using hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (by simp)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (by simp [hj])
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z

def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp [kidRaw, kidW, kept]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp [kidRaw, kidW, kept]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp [kidRaw] at hx <;> tauto
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]

def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)

def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)

def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0

def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws

def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)

def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse

def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []

def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2

def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false

def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs

def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx rest a b z ka kb h then some hs' else none
    | [] => none

def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a b z kaM kbM kRest kz : Nat) (rest hs : List Nat) : Option (List Nat) :=
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else
    let m0 := Nat.lor kRest kz
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none => none
    | some hs1 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
    | none => none
    | some hs2 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
    | none => none
    | some hs3 =>
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false false m0 hs3

def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (rest hs : List Nat) : Option (List Nat) :=
  bif u then
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none => none
    | some hs1 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
    | none => none
    | some hs2 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
    | none => none
    | some hs3 =>
    chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) rest hs3
  else
    match chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none => none
    | some hs1 =>
    chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) rest hs1

def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest (prefWs ++ bsWs) hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs

def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs

def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; simpa using h
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩

def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM _M N repM allM : Nat) (P Q : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map fun w =>
      let uw := packU blkM N w P
      let vw := Nat.mul (packVraw w Q) repM
      let vw' := bif u then vw else Nat.sub allM vw
      (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
    let sfs := suffOr winfo
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s sfs 0 hs

def levelLoop (u : Bool) (T k n0 n1 nl blkM M N repM allM : Nat) (P Q : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx ss hs'

abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  refine ⟨f, roots, bank, dom, nc, ?_, b2, lo⟩
  simpa [mkCut] using b1

theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => simp at hel
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; simp
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · rw [if_pos hkwu] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]; simp only [kidW, kept, List.length_cons]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp [bl] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · rw [if_neg hkwu] at hi; exact Bool.noConfusion hi
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi

def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))

def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true

theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩

theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2

theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp [hu] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;> simp_all
  · exact htb

theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w Q) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P,
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) N w P
  set vw := Nat.mul (packVraw w Q) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w Q) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w Q) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]

theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih

theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp [h1, h2] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp [h1, h2] at eb ⊢

theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp_all
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp_all

theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp [kidW, kept, or_left_comm]

theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {rest hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = rest.length) (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m (rest ++ extra))
    (hefin : ((rest ++ extra).map W).toFinset = (kidW rest a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      rest a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2

theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {rest hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: rest).Perm s)
    (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hkR : KMaskCov u t.mts t.xts kRest rest)
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a b (nb o a b) kaM kbM kRest kz rest hs = some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: rest).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW rest a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) (rest.map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: rest).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; simp
      · rcases mem_kept h with h | h
        · rw [h]; simp
        · simp [h]
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw rest a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  cases hskip : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hchk
    have rlen_eq : s.length - 2 = rest.length := by
      have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
    set allM := 2 ^ (t.mts.length * t.xts.length) - 1
    set n0 := t.cuts.length
    set n1 := t.cuts.length + t.kws.length
    set nl := next.length
    set cuts := toC16 t.cuts
    set kwms := toC16 (t.kws.map mkKwM)
    set nx := toC16 next
    set m0 := Nat.lor kRest kz
    cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none => rw [h1] at hchk; cases hchk
    | some hs1 =>
      rw [h1] at hchk; dsimp only at hchk
      cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
      | none => rw [h2] at hchk; cases hchk
      | some hs2 =>
        rw [h2] at hchk; dsimp only at hchk
        cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
        | none => rw [h3] at hchk; cases hchk
        | some hs3 =>
          rw [h3] at hchk; dsimp only at hchk
          cases ja <;> cases jb
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin rest a b z false false) hchk
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin rest a b z false true) h3
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true false) h2
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true true) h1
  · simp only [Bool.or_eq_true] at hskip
    rcases hskip with (hz0 | hzf) | hzs
    · exfalso; apply hnot0; rw [Nat.eq_of_beq_eq_true hz0]; rfl
    · exfalso; apply hnot1; rw [Nat.eq_of_beq_eq_true hzf]; exact W_full
    · exfalso; obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs; apply hfresh; rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy

theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {rest hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: rest).Perm s) (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest rest)
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest rest hs = some hs_out) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hnot0 hnot1 hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk

theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest rest ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest rest hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          (cases l <;> simp [suffOr]; cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simpa [hst] using hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) (prefWs ++ tlWs) hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs ++ tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨rest, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm

theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest rest ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest rest hs' = some hs_r) ∨
      (∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest rest ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest rest hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          (cases l <;> simp [suffOr]; cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨rest, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨rest, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨rest, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨rest, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩

theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    let mkInfo : Nat → Nat × Nat × Nat × Nat := fun w =>
      let uw := packU (Nat.sub (Nat.pow 2 t.xts.length) 1) t.xts.length w t.mts
      let vw := Nat.mul (packVraw w t.xts) (mkRep t.xts.length t.mts.length)
      let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) vw
      (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
    let winfo := s.map mkInfo
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hfst : winfo.map Prod.fst = s := by simp [winfo, List.map_map, Function.comp_def, mkInfo]
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' (mkInfo a) (List.mem_map_of_mem ham) (mkInfo c) (List.mem_map_of_mem hcm) hac
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: rest).Perm s →
        KMaskCov u t.mts t.xts kRest rest →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest rest hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        (rest.length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW rest p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨rest, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨rest, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = rest.length := by rw [rp.length_eq, List.length_map]
      have fits : rest.length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept, lenr] at h <;> simp [bl] <;> omega
      have r := runPair (hwinfo _ (List.mem_map_of_mem ham)) (hwinfo _ (List.mem_map_of_mem hcm)) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp [kept, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = rest.length := by rw [rp.length_eq, List.length_map]
      have fits : rest.length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept, lenr] at h <;> simp [bl] <;> omega
      have hfl := flip_flip hd
      have r := runPair (hwinfo _ (List.mem_map_of_mem hcm)) (hwinfo _ (List.mem_map_of_mem ham)) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp [kept, rp.mem_iff, or_left_comm]
      rw [e]; exact r

theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
        (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
        t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst

def cfgChk (t : Tabs) (n0 n1 blkM M N repM allM : Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)

def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N repM allM : Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)

theorem mkDagCfg {u R T E t n0 n1 blkM M N repM allM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N repM allM = true) :
    DagCfg u R T E t n0 n1 blkM M N repM allM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true] at hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true hc.1.1.1.1.1.1, Nat.eq_of_beq_eq_true hc.1.1.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.1.1.2, Nat.eq_of_beq_eq_true hc.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.2, Nat.eq_of_beq_eq_true hc.1.2,
    Nat.eq_of_beq_eq_true hc.2, rfl, rfl⟩

theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N repM allM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N repM allM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM M N repM allM t.mts t.xts cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, eM, eN, eblk, erep, eall, ecuts, ekwms⟩ := hC
  subst e0 e1 eM eN eblk erep eall ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h

theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this

def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
set_option maxHeartbeats 0 in
theorem sample_ti : ∀ r : Row, PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by decide +kernel
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl

theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp [Tp, hb0]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by simp [hb0])
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp [Tp, hb0]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem tooSmall_mono {T V : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true)
    (hm : LowN false [0, 1, 2, 3, 4, 5] T V) (hf : LowN true [0, 1, 2, 3, 4, 5] T (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hbt0 : T.testBit 0 = false := by
    have := (baseOK_ok hB).2.1
    unfold plainWord at this; rw [bit_W] at this; simpa using this
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := by simpa [hbt0] using hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k, hk, run⟩ := physical hB' false C legal (fun _ => mono) (Or.inl hbt0) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    have run' : Live false (W T) k theInputs.toFinset := by simpa [hbt0] using run
    exact excludes hB hm k (by omega) run'
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
    have run' : Live true (W T) k theInputs.toFinset := by simpa [hbt0] using run
    exact excludes hB hf k (by omega) run'

theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩

theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp [hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj

set_option maxHeartbeats 0 in
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by decide +kernel

def nmOK (T p q : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && Nat.beq (Nat.land p q) p && T.testBit p && !(T.testBit q)

theorem tooSmall_nonmono {T Tp V p q : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nmOK T p q = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nmOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp, hq⟩, hle'⟩, htp⟩, htq⟩ := hnm
  have hle : p &&& q = p := Nat.eq_of_beq_eq_true hle'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hasNot : ∃ g ∈ C.gates, isNot g = true := by
    by_contra hm
    push Not at hm
    have hgs : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
      intro g hg
      have h1 := (legal g hg).1
      rcases h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · simp only [Set.mem_singleton_iff] at h; have := hm g hg; simp [isNot, h] at this
    have hp0 : C.eval (List.ofFn fun i : Fin 6 => p.testBit i) = true := by
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only [Fin.val_mk] at this; rw [this, htp]
    have hq0 : C.eval (List.ofFn fun i : Fin 6 => q.testBit i) = false := by
      rw [correct]; unfold fOf; have := ti_row ⟨q, hq⟩; simp only [Fin.val_mk] at this; rw [this, htq]
    have hw : (C.wires (List.ofFn fun i : Fin 6 => q.testBit i)).getD C.output false = true :=
      wires_mono C.gates hgs _ _ (by simp) (fun i hi => by
        have hi6 : i < 6 := by by_contra hge; rw [List.getD_eq_default _ _ (by simp; omega)] at hi; exact Bool.false_ne_true hi
        rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn] at hi
        rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn]
        have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
        rw [Nat.testBit_and, hi, Bool.true_and] at he; exact he) C.output hp0
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  obtain ⟨g, hg, hop⟩ := hasNot
  have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp [isNot, h] at this

private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by simp [eq], hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)

private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega

private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he

private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      exact Bool.noConfusion hi

private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp [GateOp.eval]
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false <;> simp_all
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv

private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp <;> omega

def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)

theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => by
        by_contra hnt
        have := List.countP_eq_zero.mp h0 g hg
        exact hnt (by cases hq : isNot g <;> simp_all)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp_all [isNot]
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp [x]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp [x]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2 <;> simp_all
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3 <;> simp_all
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp [l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp [l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

theorem table2_mono {T V : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] T (V - 1))
    (wit : Circuit) (hmono : PEqualNP.MetaComplexity.Monotone2 wit) (hsz : wit.size ≤ V)
    (hwit : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T x)
    (s : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) s) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ s at hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · refine ⟨C, ?_, hs, correct⟩
    intro g hg
    refine ⟨?_, (legal g hg).2⟩
    rcases (legal g hg).1 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · simp only [Set.mem_singleton_iff] at h1
      have hnt := mono g hg
      simp [isNot, h1] at hnt
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have hbt0 : T.testBit 0 = false := by
      have := (baseOK_ok hB).2.1
      unfold plainWord at this; rw [bit_W] at this; simpa using this
    have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := by simpa [hbt0] using hB
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with hlt | hge
      · exact hlt
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length hge) g hg
        simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
    have run' : Live true (W T) k theInputs.toFinset := by simpa [hbt0] using run
    have hge : V - 1 ≤ k := by
      by_contra hlt
      exact excludes hB hf k (by omega) run'
    exact ⟨wit, hmono, by omega, hwit⟩

def fOf5 (T : Nat) (x : Fin 5 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs5 : List Sig := rootsW [0, 1, 2, 3, 4]
def sample5 (r : Row) (i : Fin 5) : Bool := bit r (theInputs5.getD i.val zero)
theorem theList5 : List.ofFn (fun i : Fin 5 => theInputs5.getD i.val zero) = theInputs5 := rfl
theorem sampled5 (r : Row) : List.ofFn (sample5 r) = theInputs5.map (bit r) := by rw [← theList5, List.map_ofFn]; rfl
set_option maxHeartbeats 0 in
theorem sample5_ti : ∀ r : Row, PEqualNP.MetaComplexity.tableIndex (sample5 r) = r.val % 32 := by decide +kernel
theorem theTable5 {T64 T32 : Nat} (hExt : ∀ r : Row, T64.testBit r.val = T32.testBit (r.val % 32)) :
    ∀ r : Row, bit r (W T64) = fOf5 T32 (sample5 r) := by
  intro r; rw [bit_W, hExt]; simp only [fOf5, sample5_ti]
theorem theEval5 (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs5).getD i zero) = (C.wires (List.ofFn (sample5 r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled5]; rfl

theorem physical5 {T32 T64 : Nat} {E}
    (hExt : ∀ r : Row, T64.testBit r.val = T32.testBit (r.val % 32))
    (hB : baseOK T64 [0, 1, 2, 3, 4] E = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = fOf5 T32 x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true (W T64) k theInputs5.toFinset := by
  have b := baseOK_ok hB
  have hbw : bit 0 (W T64) = false := by simpa [plainWord] using b.2.1
  have goalEq : (execute C.gates theInputs5).getD C.output zero = W T64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval5 C legal C.output r).trans ((computes (sample5 r)).trans (theTable5 hExt r).symm)
  have out := get_rep (u := true) (execute C.gates theInputs5) C.output
  unfold Repr at out
  rw [goalEq, nrm_id hbw] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := true) C.gates theInputs5 legal (by simp) b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs5 at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs5.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs5 a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem excludes5 {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4] E = true) (low : LowN u [0, 1, 2, 3, 4] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs5.toFinset := by
  intro k small run
  have nd : theInputs5.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs5 nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs5.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem twonot5_mono {T32 T64 V : Nat} {E}
    (hB : baseOK T64 [0, 1, 2, 3, 4] E = true)
    (hExt : ∀ r : Row, T64.testBit r.val = T32.testBit (r.val % 32))
    (hf : LowN true [0, 1, 2, 3, 4] T64 (V - 1))
    (wit : Circuit)
    (hmono : ∀ g ∈ wit.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hsz : wit.gates.length ≤ V)
    (hwit : ∀ x : Fin 5 → Bool, wit.eval (List.ofFn x) = fOf5 T32 x) :
    ∀ (gates : List Gate) (o : Nat),
      (∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ i j k : Fin gates.length, (gates.get i).op = GateOp.not → (gates.get j).op = GateOp.not → (gates.get k).op = GateOp.not → i = j ∨ i = k ∨ j = k) →
      (∀ x : Fin 5 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = fOf5 T32 x) →
      ∃ (gates' : List Gate) (o' : Nat),
        (∀ g ∈ gates', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        gates'.length ≤ gates.length ∧
        ∀ x : Fin 5 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = fOf5 T32 x := by
  classical
  intro gates o legal _ correct
  by_cases mono : ∀ g ∈ gates, isNot g = false
  · exact ⟨gates, o, fun g hg => ⟨mono_ops gates legal mono g hg, (legal g hg).2⟩, Nat.le_refl _, correct⟩
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have lt : gates.countP (fun q => !isNot q) < gates.length := by
      rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with hlt | hge
      · exact hlt
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length hge) g hg
        simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical5 hExt hB ⟨gates, o⟩ legal correct
    dsimp only at hk
    have hge : V - 1 ≤ k := by
      by_contra hlt
      exact excludes5 hB hf k (by omega) run
    exact ⟨wit.gates, wit.output, hmono, by omega, hwit⟩

def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 1075813776603614958
def w4 : Nat := 18374966859414961920
def w5 : Nat := 17447774138291909154
def w6 : Nat := 768438411859724970
def w7 : Nat := 17294086455919964160
def w8 : Nat := 2459565876494606882
def w9 : Nat := 3472328296227680304
def w10 : Nat := 3674993371882992384
def w11 : Nat := 3458817291183992832
def w12 : Nat := 17216961135462248174
def w13 : Nat := 3526372316402430192
def w14 : Nat := 4539697694678990592
def w15 : Nat := 13902824189954408688
def w16 : Nat := 14916149568230969088
def w17 : Nat := 18216212550151634124
def w18 : Nat := 18062524867779689130
def w19 : Nat := 13889313184910721216
def w20 : Nat := 14699973487531969536
def w21 : Nat := 11574427654092267680
def w22 : Nat := 1075237297503077024
def w23 : Nat := 1075809086499326634
def w24 : Nat := 18229710309516177648
def w25 : Nat := 17216314287617516192
def w26 : Nat := 17072196900484849824
def w27 : Nat := 17366145149486297344
def w28 : Nat := 17366149547532809472
def w29 : Nat := 225176545447116
def w30 : Nat := 15924971278159633664
def w31 : Nat := 17339123139398922400
def w32 : Nat := 17654379923751630080
def w33 : Nat := 66991774617174186
def w34 : Nat := 1012758004506692106
def w35 : Nat := 14757170082422194176
def w36 : Nat := 144689176128915978
def w37 : Nat := 13889317600137102532
def w38 : Nat := 17216886076613765802
def w39 : Nat := 723401728380766730
def w40 : Nat := 14757381188654776320
def w41 : Nat := 17510262536618963712
def w42 : Nat := 922112023918804992
def w43 : Nat := 18374742559042843392
def w44 : Nat := 14757386428514878660
def w45 : Nat := 1012762419733073422
def w46 : Nat := 1107604033614315520
def w47 : Nat := 1152640029898506240
def w48 : Nat := 3458483039649071104
def w49 : Nat := 11718545041224934048
def w50 : Nat := 16204128072107073696
def w51 : Nat := 17149894301996591616
def w52 : Nat := 4254277713131092746
def w53 : Nat := 6124988953138320640
def w54 : Nat := 15060266955363635456
def w55 : Nat := 18446462603027742720
def w56 : Nat := 17699416607230588320
def w57 : Nat := 14846905667382070794
def w58 : Nat := 18422818335611355050
def w59 : Nat := 14891942350861029034
def w60 : Nat := 14902075604643794638
def w61 : Nat := 14757381738410590336
def w62 : Nat := 18446727173013237920
def w63 : Nat := 13520557050956
def w64 : Nat := 14070312864972
def w65 : Nat := 47851476196393130
def w66 : Nat := 18374967735588290508
def w67 : Nat := 1083695196212432650
def w68 : Nat := 5787213827046133840
def w69 : Nat := 6147507294877799760
def w70 : Nat := 12295014589755599520
def w71 : Nat := 17361429550272098352
def w72 : Nat := 12297679264776069666
def w73 : Nat := 16204198715729174752
def w74 : Nat := 18377781652132396810
def w75 : Nat := 18384537154654240546
def w76 : Nat := 18037191733322775120
def w77 : Nat := 262705969688302
def w78 : Nat := 18378344610675883788
def w79 : Nat := 277953103592652
def w80 : Nat := 278090542546156
def w81 : Nat := 278159262022908
def w82 : Nat := 2497847057451721386
def w83 : Nat := 17197820544983690922
def w84 : Nat := 279052615220684
def w85 : Nat := 281251638476748
def w86 : Nat := 11719107999768421026
def w87 : Nat := 12587190073825341102
def w88 : Nat := 9795471784725742
def w89 : Nat := 13736181589134588
def w90 : Nat := 67555025218437360
def w91 : Nat := 2459715994191571626
def w92 : Nat := 144905522221600462
def w93 : Nat := 153697062580521642
def w94 : Nat := 18216198479838769152
def w95 : Nat := 13835283235048836300
def w96 : Nat := 18446726485818470400
def w97 : Nat := 922126094231669964
def w98 : Nat := 18432388630850633676
def w99 : Nat := 14771525306237779968
def w100 : Nat := 17294100526232829132
def w101 : Nat := 18215934597048041472
def w102 : Nat := 18446518678120772352
def w103 : Nat := 868082074056920076
def w104 : Nat := 886083226891452416
def w105 : Nat := 3684563667122271010
def w106 : Nat := 936467247734390784
def w107 : Nat := 1011636502646099466
def w108 : Nat := 18378907552039501578
def w109 : Nat := 14757394382794312704
def w110 : Nat := 1080880403494997760
def w111 : Nat := 1081443396398223114
def w112 : Nat := 1138302174930669516
def w113 : Nat := 12249977906276641280
def w114 : Nat := 18432163454305186560
def w115 : Nat := 3688504376926679856
def w116 : Nat := 15924821744578221312
def w117 : Nat := 18384537738769792938
def w118 : Nat := 17303094342371569824
def w119 : Nat := 14770906264011328764
def w120 : Nat := 16186184042337591456
def w121 : Nat := 18446515585744318512
def w122 : Nat := 3458520569073312290
def w123 : Nat := 3472540227093983472
def w124 : Nat := 3530875984750326016
def w125 : Nat := 3612725459997096618
def w126 : Nat := 3650786154513052330
def w127 : Nat := 3742548397101429744
def w128 : Nat := 5859272520612467024
def w129 : Nat := 17577817561837401072
def w130 : Nat := 18014673391583296000
def w131 : Nat := 18158777584576425984
def w132 : Nat := 3684788551609941930
def w133 : Nat := 3689345503322124336
def w134 : Nat := 3689346396675322112
def w135 : Nat := 3689348595698578176
def w136 : Nat := 18446729784353354496
def w137 : Nat := 3722844848079385514
def w138 : Nat := 4251462920413657856
def w139 : Nat := 4611460619617383168
def w140 : Nat := 5836754178872987904
def w141 : Nat := 14703351238792891404
def w142 : Nat := 6845575888801652480
def w143 : Nat := 6872211557990727680
def w144 : Nat := 9178110642834322176
def w145 : Nat := 11565525097418653644
def w146 : Nat := 11673508357745975808
def w147 : Nat := 18446639212082995360
def w148 : Nat := 15982393049595305420
def w149 : Nat := 11596945995831746800
def w150 : Nat := 12731954308802739452
def w151 : Nat := 13871312032076188876
def w152 : Nat := 14123503939001304064
def w153 : Nat := 15982242639840564480
def w154 : Nat := 18432387754677305088
def w155 : Nat := 14844090874664635904
def w156 : Nat := 18441733749544465186
def w157 : Nat := 18445674459348874032
def w158 : Nat := 14757385586701288448
def w159 : Nat := 14915640494347190272
def w160 : Nat := 17361412782719770864
def w161 : Nat := 18446691301446373376
def w162 : Nat := 17361655774789565936
def w163 : Nat := 15928349029420555532
def w164 : Nat := 16141163774223642350
def w165 : Nat := 17077544925043597472
def w166 : Nat := 17307611531276516604
def w167 : Nat := 17339136659955973356
def w168 : Nat := 18224941796304879616
def w169 : Nat := 18225206366290374816
def w170 : Nat := 18229445395933298688
def w171 : Nat := 17361377598347673840
def w172 : Nat := 17361553176610775200
def w173 : Nat := 17510276606931828684
def w174 : Nat := 18432374560537768704
def w175 : Nat := 18446500132451983906
def w176 : Nat := 18446551663469613312
def w177 : Nat := 18446640723911483904
def w178 : Nat := 17519832831858242338
def w179 : Nat := 18287992191102746624
def w180 : Nat := 18432107379212156928
def w181 : Nat := 18446516479097516288
def w182 : Nat := 18293041148498669568
def w183 : Nat := 18369883817158569984
def w184 : Nat := 18441291187524247712
def w185 : Nat := 14910867145002715818
def w186 : Nat := 15983368883345053008
def w187 : Nat := 15986746583066367312
def w188 : Nat := 17212945383989226144
def w189 : Nat := 17216323083710540448
def w190 : Nat := 17447783518500485802
def w191 : Nat := 14766965554206919918
def w192 : Nat := 14770681912099602672
def w193 : Nat := 15947489619899112784
def w194 : Nat := 18085043209519168250
def w195 : Nat := 17506330657267317498
def w196 : Nat := 17483803485075075746
def w197 : Nat := 17361376567555522560
def w198 : Nat := 18369895542419290794
def w199 : Nat := 187647121205930
def w200 : Nat := 5832250510525092080
def w201 : Nat := 8102099357864587376
def w202 : Nat := 8574984534393648896
def w203 : Nat := 12610271374108307200
def w204 : Nat := 12731870419501494448
def w205 : Nat := 13474975696904305408
def w206 : Nat := 15046755950319947984
def w207 : Nat := 17149969068787297792
def w208 : Nat := 17307597460963651632
def w209 : Nat := 17316604797659443280
def w210 : Nat := 17348130476094714048
def w211 : Nat := 18158790778715962368
def w212 : Nat := 242992069795072
def w213 : Nat := 264913582878960
def w214 : Nat := 267181325611776
def w215 : Nat := 269380348867840
def w216 : Nat := 280375465148160
def w217 : Nat := 3617008641903833650
def w218 : Nat := 14974187289516638208
def w219 : Nat := 57421771435671756
def w220 : Nat := 3675217672255110912
def w221 : Nat := 15986934255957377024
def w222 : Nat := 17216698429492559872
def w223 : Nat := 71776119077928960
def w224 : Nat := 191968863329059498
def w225 : Nat := 624321024727058602
def w226 : Nat := 633891319966337228
def w227 : Nat := 13835269164735971328
def w228 : Nat := 3689292520605548544
def w229 : Nat := 18374686483949813760
def w230 : Nat := 18446687779573189836
def w231 : Nat := 778571665642490574
def w232 : Nat := 792352059624980480
def w233 : Nat := 886096747448503372
def w234 : Nat := 913681716079365294
def w235 : Nat := 936763016362331392
def w236 : Nat := 18446742978492890880
def w237 : Nat := 1085086035472220160
def w238 : Nat := 1128731879691390890
def w239 : Nat := 2233819500556328704
def w240 : Nat := 2242511139975921664
def w241 : Nat := 2373433219341099248
def w242 : Nat := 15046614663075745872
def w243 : Nat := 18229723555195321596
def w244 : Nat := 18442521884633399280
def w245 : Nat := 18226345803934399728
def w246 : Nat := 18446727516610621680
def w247 : Nat := 2516987647930278638
def w248 : Nat := 2518113565017252594
def w249 : Nat := 2521734316937904128
def w250 : Nat := 3327647950551526958
def w251 : Nat := 3386758597617659648
def w252 : Nat := 3396328892856938274
def w253 : Nat := 3459028397416574976
def w254 : Nat := 4919131752989213764
def w255 : Nat := 3511172435728281786
def w256 : Nat := 3529750067663352060
def w257 : Nat := 3617229403222899450
def w258 : Nat := 3673304496252531450
def w259 : Nat := 4957412933946328268
def w260 : Nat := 5497853135693827148
def w261 : Nat := 9838263505978427528
def w262 : Nat := 9847833801217706154
def w263 : Nat := 9857404096456984780
def w264 : Nat := 13522827173100698538
def w265 : Nat := 13892690936171643084
def w266 : Nat := 3688729501932519408
def w267 : Nat := 3732415143318664140
def w268 : Nat := 3963228146148325120
def w269 : Nat := 4340410370284600380
def w270 : Nat := 4543075445939912460
def w271 : Nat := 4551519824092217130
def w272 : Nat := 4968672104816067828
def w273 : Nat := 5692636791740321536
def w274 : Nat := 5711777382218878788
def w275 : Nat := 17207390840222969548
def w276 : Nat := 5826620925090222300
def w277 : Nat := 6123863036051346684
def w278 : Nat := 6704836252929907980
def w279 : Nat := 6866968313454157644
def w280 : Nat := 7378697629483820646
def w281 : Nat := 8286749760128316160
def w282 : Nat := 8309268101867795280
def w283 : Nat := 8391460049216894068
def w284 : Nat := 8444378152304670000
def w285 : Nat := 8594125124872206148
def w286 : Nat := 8606510212828919664
def w287 : Nat := 9259626012575059148
def w288 : Nat := 9869789184413698296
def w289 : Nat := 9982943851654580874
def w290 : Nat := 10304393179985645312
def w291 : Nat := 10342674360942759816
def w292 : Nat := 11595820078744772844
def w293 : Nat := 12176793295623334140
def w294 : Nat := 12541590431802895884
def w295 : Nat := 12649678472152395660
def w296 : Nat := 12898506148373639936
def w297 : Nat := 12943542831852598176
def w298 : Nat := 13310591802206107832
def w299 : Nat := 13416428008381659696
def w300 : Nat := 13455272147882261178
def w301 : Nat := 13513256877861419912
def w302 : Nat := 13524516048731159472
def w303 : Nat := 14612714913291487946
def w304 : Nat := 15348501729628968192
def w305 : Nat := 18386788988828188458
def w306 : Nat := 13901135314323947754
def w307 : Nat := 13902613083721826544
def w308 : Nat := 14178673876263027908
def w309 : Nat := 14482108531202509050
def w310 : Nat := 14973571339666640844
def w311 : Nat := 17072280789786094828
def w312 : Nat := 14719114078010526788
def w313 : Nat := 14738254668489084040
def w314 : Nat := 14754017507706719424
def w315 : Nat := 14766740961777025194
def w316 : Nat := 14901859258551110154
def w317 : Nat := 14915938461998386944
def w318 : Nat := 14973359357260730112
def w319 : Nat := 15914683491453522000
def w320 : Nat := 17207315197258934784
def w321 : Nat := 17348129651460993024
def w322 : Nat := 14772032181098302720
def w323 : Nat := 14954993707731570570
def w324 : Nat := 18388477864458649392
def w325 : Nat := 14988208261797302272
def w326 : Nat := 15402545749803718080
def w327 : Nat := 15852912584593300480
def w328 : Nat := 15875430926332779600
def w329 : Nat := 15924728286089838592
def w330 : Nat := 18298404497500732912
def w331 : Nat := 18446705595097537792
def w332 : Nat := 15983518966682279376
def w333 : Nat := 18438018216285503456
def w334 : Nat := 18446709855705096416
def w335 : Nat := 16208139425533583598
def w336 : Nat := 16348879061405328098
def w337 : Nat := 16915778314696714944
def w338 : Nat := 17005851681654631424
def w339 : Nat := 17050888365133589664
def w340 : Nat := 17153909778591706638
def w341 : Nat := 17159539364026576418
def w342 : Nat := 17213020425657839328
def w343 : Nat := 18017488184300730890
def w344 : Nat := 18225219886847425772
def w345 : Nat := 18134583561346022314
def w346 : Nat := 18446650250148948650
def w347 : Nat := 17555862178641408930
def w348 : Nat := 17564306556793713600
def w349 : Nat := 17601461820663854148
def w350 : Nat := 17654110543402762240
def w351 : Nat := 18288271243717967308
def w352 : Nat := 18446731983376610560
def w353 : Nat := 17709549861013353924
def w354 : Nat := 17908837185407744136
def w355 : Nat := 18028747355170470450
def w356 : Nat := 18070969245931993800
def w357 : Nat := 18172301783759649840
def w358 : Nat := 18182435037542415444
def w359 : Nat := 18206079296368868520
def w360 : Nat := 18350759642045021866
def w361 : Nat := 3038287259199220266
def w362 : Nat := 10127624197330734220
def w363 : Nat := 16927600444109941482
def w364 : Nat := 18429010879589711808
def w365 : Nat := 14468034567615334600
def w366 : Nat := 15914838024376868060
def w367 : Nat := 18446744069414584320

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 5 15 s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_0 : List (List Nat) := []
theorem s0_l_0 : LevelN true s0_T 0 s0_d_0 := LevelN_nil true s0_T 0
def s0_d_1 : List (List Nat) := []
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := LevelN_nil true s0_T 1
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 0 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := s0_x_1) (decHints s0_P 0 []) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 8825501086245354106
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (204,3,[0,2],false) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(204,3,[0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0,1,0]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 4681 32767 s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_0 : List (List Nat) := []
theorem s1_l_0 : LevelN true s1_T 0 s1_d_0 := LevelN_nil true s1_T 0
def s1_d_1 : List (List Nat) := []
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := LevelN_nil true s1_T 1
def s1_d_2 : List (List Nat) := []
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := LevelN_nil true s1_T 2
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 0 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := s1_x_2) (decHints s1_P 1 [46]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 7957419012188434030
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (240,3,[0,1],false) := mkSlice (w := 4) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(240,3,[0,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 5 3 4681 32767 s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_0 : List (List Nat) := []
theorem s2_l_0 : LevelN true s2_T 0 s2_d_0 := LevelN_nil true s2_T 0
def s2_d_1 : List (List Nat) := []
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := LevelN_nil true s2_T 1
def s2_d_2 : List (List Nat) := []
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := LevelN_nil true s2_T 2
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 0 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := s2_x_2) (decHints s2_P 1 [46]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (85,3,[1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(85,3,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 7 5 3 4681 32767 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_0 : List (List Nat) := []
theorem s3_l_0 : LevelN true s3_T 0 s3_d_0 := LevelN_nil true s3_T 0
def s3_d_1 : List (List Nat) := []
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := LevelN_nil true s3_T 1
def s3_d_2 : List (List Nat) := []
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := LevelN_nil true s3_T 2
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 0 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := s3_x_2) (decHints s3_P 1 [46]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 14033993530586874562
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (170,3,[1,2],true) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(170,3,[1,2],true)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 31 3 5 1057 32767 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_0 : List (List Nat) := []
theorem s4_l_0 : LevelN true s4_T 0 s4_d_0 := LevelN_nil true s4_T 0
def s4_d_1 : List (List Nat) := []
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := LevelN_nil true s4_T 1
def s4_d_2 : List (List Nat) := []
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := LevelN_nil true s4_T 2
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 0 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := s4_x_2) (decHints s4_P 1 [46]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 15625477333024561368
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 4369 65535 s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_0 : List (List Nat) := []
theorem s5_l_0 : LevelN true s5_T 0 s5_d_0 := LevelN_nil true s5_T 0
def s5_d_1 : List (List Nat) := []
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := LevelN_nil true s5_T 1
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 0 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := s5_x_1) (decHints s5_P 0 []) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 4462009415677787628
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (65280,4,[0,1,2],true) := mkSlice (w := 8) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(61680,4,[0,1,3],false),(65280,4,[0,1,2],true),(13107,3,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(1,0,1)]),(3,[(1,0,1)]),(2,[(2,0,1)]),(3,[(2,0,1)]),(0,[(0,0,1)]),(1,[(0,0,2)]),(0,[(0,1,2)]),(1,[(0,1,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6,7,8,10,11,12,13],[0,1,4,9,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 13 13 63 10 6 18300341342965825 1152921504606846975 s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[4,0,1,2,3,14,17,5,7,13,15,16,18,19,6,8],[21,22,27,9,10,11,12,20,23,24,25,26,28]]
def s6_d_0 : List (List Nat) := []
theorem s6_l_0 : LevelN true s6_T 0 s6_d_0 := LevelN_nil true s6_T 0
def s6_d_1 : List (List Nat) := []
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := LevelN_nil true s6_T 1
def s6_d_2 : List (List Nat) := []
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := LevelN_nil true s6_T 2
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 0 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w3,w1,w2,w4],[w1,w2,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := s6_x_2) (decHints s6_P 0 []) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w6,w1,w7,w2,w4],[w8,w9,w1,w2,w4],[w8,w10,w1,w2,w4],[w8,w1,w7,w2,w4],[w11,w0,w1,w2,w4],[w9,w0,w1,w7,w4],[w9,w1,w12,w2,w4],[w13,w0,w1,w2,w4],[w10,w0,w1,w7,w2],[w10,w1,w12,w2,w4],[w14,w0,w1,w2,w4],[w0,w15,w1,w2,w4],[w0,w1,w16,w2,w4],[w0,w1,w2,w17,w4],[w1,w12,w7,w2,w4],[w1,w7,w2,w18,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 12 [27630116086098]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 16 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w8,w1,w2,w4],[w9,w0,w1,w2,w4],[w10,w0,w1,w2,w4],[w0,w19,w1,w2,w4],[w0,w20,w1,w2,w4],[w0,w1,w7,w2,w4],[w1,w12,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 16) (nx := s6_x_4) (decHints s6_P 141 [13404032250761056782,4927785926833752960,1306380002706926587,1027004007311423044,4084767130069898331,148634445883125774,12911895565255708690,1304954325222679564,12925344174961242649,504650772495227713,4285095753552212011,7]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 7 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 7) (nx := s6_x_5) (decHints s6_P 26 [12831338157162179361,918210929382192]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 7234017283807667300
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (240,3,[0,1],false) := mkSlice (w := 4) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(240,3,[0,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 31 3 5 1057 32767 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_0 : List (List Nat) := []
theorem s7_l_0 : LevelN true s7_T 0 s7_d_0 := LevelN_nil true s7_T 0
def s7_d_1 : List (List Nat) := []
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := LevelN_nil true s7_T 1
def s7_d_2 : List (List Nat) := []
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := LevelN_nil true s7_T 2
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 0 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := s7_x_2) (decHints s7_P 1 [46]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 8813678956832127568
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(52428,4,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,6,9,11,12,13,14],[0,1,2,3,5,7,8,10,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 511 7 9 18049651735527937 9223372036854775807 s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_0 : List (List Nat) := []
theorem s8_l_0 : LevelN true s8_T 0 s8_d_0 := LevelN_nil true s8_T 0
def s8_d_1 : List (List Nat) := []
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := LevelN_nil true s8_T 1
def s8_d_2 : List (List Nat) := []
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := LevelN_nil true s8_T 2
def s8_d_3 : List (List Nat) := []
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := LevelN_nil true s8_T 3
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 0 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := s8_x_3) (decHints s8_P 1 [110]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 7947848716949155404
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s9_B s7_B s7_L (by decide +kernel)
def s9_Z : List SliceD := [(61680,4,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,6,9,10,11,13,14],[0,1,4,5,7,8,12,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 255 8 8 72340172838076673 18446744073709551615 s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_0 : List (List Nat) := []
theorem s9_l_0 : LevelN true s9_T 0 s9_d_0 := LevelN_nil true s9_T 0
def s9_d_1 : List (List Nat) := []
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := LevelN_nil true s9_T 1
def s9_d_2 : List (List Nat) := []
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := LevelN_nil true s9_T 2
def s9_d_3 : List (List Nat) := []
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := LevelN_nil true s9_T 3
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 0 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := s9_x_3) (decHints s9_P 1 [110]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 4483964798873779770
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,9,10,11,12,13],[0,2,6,7,8,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 127 9 7 72624976668147841 9223372036854775807 s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_0 : List (List Nat) := []
theorem s10_l_0 : LevelN true s10_T 0 s10_d_0 := LevelN_nil true s10_T 0
def s10_d_1 : List (List Nat) := []
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := LevelN_nil true s10_T 1
def s10_d_2 : List (List Nat) := []
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := LevelN_nil true s10_T 2
def s10_d_3 : List (List Nat) := []
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := LevelN_nil true s10_T 3
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 0 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := s10_x_3) (decHints s10_P 1 [110]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 14037371281847796430
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (43690,4,[1,2,3],true) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(43690,4,[1,2,3],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,6,7,9,14,15],[0,4,5,8,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 255 8 8 72340172838076673 18446744073709551615 s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_0 : List (List Nat) := []
theorem s11_l_0 : LevelN true s11_T 0 s11_d_0 := LevelN_nil true s11_T 0
def s11_d_1 : List (List Nat) := []
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := LevelN_nil true s11_T 1
def s11_d_2 : List (List Nat) := []
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := LevelN_nil true s11_T 2
def s11_d_3 : List (List Nat) := []
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := LevelN_nil true s11_T 3
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 0 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := s11_x_3) (decHints s11_P 1 [110]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 4195730024608447034
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 4369 65535 s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_0 : List (List Nat) := []
theorem s12_l_0 : LevelN true s12_T 0 s12_d_0 := LevelN_nil true s12_T 0
def s12_d_1 : List (List Nat) := []
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := LevelN_nil true s12_T 1
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 0 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := s12_x_1) (decHints s12_P 0 []) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 3575912668229284256
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(13107,3,[0,2,3],false),(61680,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,7,8,12,13],[0,1,2,3,4,6,9,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 2047 5 11 17600780175361 36028797018963967 s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_0 : List (List Nat) := []
theorem s13_l_0 : LevelN true s13_T 0 s13_d_0 := LevelN_nil true s13_T 0
def s13_d_1 : List (List Nat) := []
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := LevelN_nil true s13_T 1
def s13_d_2 : List (List Nat) := []
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := LevelN_nil true s13_T 2
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 0 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w10,w0,w2,w4],[w21,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := s13_x_2) (decHints s13_P 0 []) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 2 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 2) (nx := s13_x_3) (decHints s13_P 4 [8211]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 4541949528852938504
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,8,9,10,11,12,13],[0,1,2,4,5,6,7,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 511 7 9 18049651735527937 9223372036854775807 s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_0 : List (List Nat) := []
theorem s14_l_0 : LevelN true s14_T 0 s14_d_0 := LevelN_nil true s14_T 0
def s14_d_1 : List (List Nat) := []
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := LevelN_nil true s14_T 1
def s14_d_2 : List (List Nat) := []
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := LevelN_nil true s14_T 2
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 0 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := s14_x_2) (decHints s14_P 0 []) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 16493559407081481444
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 15 4 4 4369 65535 s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_0 : List (List Nat) := []
theorem s15_l_0 : LevelN true s15_T 0 s15_d_0 := LevelN_nil true s15_T 0
def s15_d_1 : List (List Nat) := []
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := LevelN_nil true s15_T 1
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 0 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := s15_x_1) (decHints s15_P 0 []) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 3 := lowSearch s15_B s15_l_2 (by decide +kernel)

def s16_T : Nat := 15857416252941196304
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(21845,3,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,10,11,12,14,15],[0,1,2,3,5,6,7,8,9,13])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1127000493261825 1152921504606846975 s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_0 : List (List Nat) := []
theorem s16_l_0 : LevelN true s16_T 0 s16_d_0 := LevelN_nil true s16_T 0
def s16_d_1 : List (List Nat) := []
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := LevelN_nil true s16_T 1
def s16_d_2 : List (List Nat) := []
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := LevelN_nil true s16_T 2
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 0 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := s16_x_2) (decHints s16_P 1 [0]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 4461995895120736672
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (4278255360,5,[0,1,2,4],true) := mkSlice (w := 8) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (252645135,4,[0,1,3,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(4294901760,7,[0,1,2,3],false),(1431655765,5,[1,2,3,4],false),(2863311530,5,[1,2,3,4],false),(4042322160,5,[0,1,3,4],false),(4278255360,5,[0,1,2,4],true),(65535,5,[0,1,2,3],false),(3435973836,4,[0,2,3,4],false),(252645135,4,[0,1,3,4],false),(13107,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(4,[(1,0,1)]),(0,[(0,0,1)]),(3,[(0,1,3)]),(4,[(0,1,3)]),(1,[(0,0,3)]),(0,[(1,0,1)]),(1,[(2,0,1)]),(1,[(0,0,1)]),(0,[(0,0,2),(2,0,1)]),(0,[(0,0,2),(1,0,1)]),(2,[(0,1,2)]),(3,[(2,0,2)]),(0,[(2,0,3),(2,0,1)]),(0,[(2,0,3),(1,0,1)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(2,[(0,0,2)]),(2,[(0,0,2),(0,0,3)]),(0,[(0,1,3)]),(2,[(2,0,2)]),(0,[(2,1,3)]),(0,[(2,0,1),(1,0,1)]),(2,[(0,0,3)]),(0,[(2,0,1)]),(2,[(2,0,3)]),(3,[(2,1,3)]),(0,[(0,2,3)]),(3,[(2,3,2)]),(0,[(1,2,3)]),(2,[(2,1,2)]),(0,[(2,2,3)]),(0,[(2,3,2)]),(4,[(2,0,1)]),(1,[(0,1,2)]),(1,[(2,2,1)]),(1,[(2,0,3)]),(1,[(0,1,3)]),(1,[(2,3,1)]),(0,[(2,0,1),(2,2,0)]),(3,[(1,0,2)]),(0,[(2,0,1),(1,0,3)]),(4,[(2,3,2)]),(0,[(1,1,2)]),(0,[(2,1,0)]),(5,[(2,3,1)]),(3,[(2,3,0)]),(4,[(2,0,2)]),(7,[(2,2,0)]),(0,[(2,3,0),(0,0,2)]),(4,[(2,3,2),(2,0,2)]),(0,[(2,3,0),(0,0,2),(0,2,3)]),(0,[(0,0,2),(0,1,2)]),(5,[(0,0,2)]),(0,[(2,1,2),(0,0,2)]),(0,[(1,1,3)]),(0,[(2,3,1)]),(0,[(0,0,2)]),(0,[(0,0,2),(0,2,3)]),(0,[(2,3,2),(0,0,2)]),(0,[(2,0,3),(1,0,2)]),(4,[(1,0,2)]),(0,[(1,0,2)]),(4,[(2,1,3)]),(0,[(2,0,2),(1,0,3)]),(5,[(2,0,2)]),(0,[(2,0,2),(0,1,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(0,2,3)]),(0,[(2,2,0),(0,0,3)]),(0,[(2,2,0)]),(0,[(0,0,3)]),(0,[(0,1,3),(1,0,3)]),(0,[(1,0,3)]),(0,[(0,2,3),(1,0,3)]),(2,[(1,1,3)]),(4,[(1,2,3)]),(2,[(2,3,1)]),(0,[(2,0,3)]),(0,[(2,3,0),(0,1,3)]),(0,[(2,1,3),(2,3,0)]),(0,[(2,3,0)]),(0,[(2,3,0),(0,2,3)]),(0,[(2,2,3),(2,3,0)]),(0,[(2,2,1)]),(0,[(1,0,1),(2,2,1)]),(0,[(2,0,1),(2,2,1)]),(3,[(1,2,3)]),(0,[(1,0,1),(1,1,2)]),(0,[(2,0,1),(1,1,2)]),(0,[(0,2,3),(2,3,1)]),(0,[(1,0,1),(2,3,1)]),(0,[(2,0,1),(2,3,1)]),(0,[(0,2,3),(1,1,3)]),(0,[(1,0,1),(1,1,3)]),(0,[(2,0,1),(1,1,3)]),(0,[(2,2,3),(1,1,3)]),(0,[(2,2,3),(2,3,1)]),(0,[(0,2,3),(1,0,4)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[5,7,8,12,13,18,19,21,22,23,24,26,27,28,29],[0,1,2,3,4,6,9,10,11,14,15,16,17,20,25,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 107 107 131071 15 17 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[8,1,2,6,3,4,5,7,0,12,13,11,31,25,19,26],[33,48,64,42,17,34,35,53,20,41,9,14,16,27,55,61],[15,73,36,56,44,92,98,107,57,116,51,63,108,110,127,23],[77,124,125,128,129,189,10,28,29,43,52,115,119,121,21,24],[40,69,71,72,109,111,112,126,237,340,400,32,47,49,50,68],[106,113,114,118,120,130,132,133,135,143,190,202,225,229,231,236],[247,263,267,272,274,309,345,38,39,65,117,131,134,137,138,144],[161,162,164,168,172,182,186,188,191,211,217,218,221,222,224,226],[227,228,232,233,234,243,246,253,254,261,262,266,273,290,301,302],[303,305,310,428,437,447,37,75,79,89,95,122,123,136,140,141],[142,146,147,155,156,160,166,169,170,173,174,175,183,185,187,192],[195,196,197,200,201,206,208,210,215,216,219,220,235,238,241,242],[244,248,251,256,257,264,265,268,269,270,275,277,280,281,284,286],[287,289,306,307,308,311,312,314,324,329,334,337,346,348,349,350],[369,379,431,433,438,450,58,70,78,81,86,139,145,151,152,163],[165,171,177,179,181,184,193,194,198,199,203,205,207,212,213,223],[230,239,240,252,255,258,271,276,278,279,285]]
def s17_d_0 : List (List Nat) := []
theorem s17_l_0 : LevelN true s17_T 0 s17_d_0 := LevelN_nil true s17_T 0
def s17_x_0 := toC16 s17_d_0
theorem s17_n_0 : 0 = s17_d_0.length := rfl
def s17_d_1 : List (List Nat) := [[w22,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := s17_x_0) (decHints s17_P 0 []) s17_cfg s17_l_0 s17_n_0 rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 1 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w23,w10,w24],[w10,w25,w7],[w1,w26,w27],[w1,w26,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 1) (nx := s17_x_1) (decHints s17_P 1 [204]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 4 = s17_d_2.length := rfl
def s17_d_3_0 : List (List Nat) := [[w29,w1,w30,w31],[w29,w1,w31,w32],[w33,w34,w10,w35],[w36,w37,w38,w4],[w36,w1,w38,w28],[w39,w0,w40,w41],[w6,w42,w10,w2],[w6,w35,w2,w43],[w34,w44,w38,w4],[w34,w1,w26,w4],[w45,w1,w26,w4],[w23,w10,w35,w2],[w23,w1,w24,w4],[w46,w1,w30,w31],[w47,w21,w1,w30],[w48,w21,w1,w30],[w10,w49,w35,w7],[w10,w0,w26,w7],[w10,w35,w50,w51],[w10,w25,w2,w4],[w10,w38,w7,w24],[w52,w0,w35,w7],[w53,w20,w26,w2],[w53,w1,w26,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3_0 : LevelN true s17_T 3 s17_d_3_0 := levelStep_fast (nl := 4) (nx := s17_x_2) (decHints s17_P 9 [15122186812718394699,3265]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3_1 : List (List Nat) := [[w21,w0,w40,w41],[w21,w1,w54,w55],[w0,w1,w26,w41],[w19,w26,w12,w4],[w20,w35,w2,w56],[w35,w1,w30,w50],[w35,w1,w30,w31],[w35,w1,w50,w28],[w35,w1,w50,w32],[w35,w1,w31,w32],[w35,w57,w2,w58],[w35,w59,w2,w4],[w35,w60,w50,w4],[w35,w60,w31,w4],[w61,w12,w31,w4],[w1,w30,w31,w62],[w1,w38,w28,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3_1 : LevelN true s17_T 3 s17_d_3_1 := levelStep_fast (nl := 4) (nx := s17_x_2) (decHints s17_P 2 [11565]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3 : List (List Nat) := (s17_d_3_0 ++ s17_d_3_1)
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := (LevelN_append s17_l_3_0 s17_l_3_1)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 41 = s17_d_3.length := by decide +kernel
def s17_d_4_0 : List (List Nat) := [[w63,w0,w1,w31,w4],[w64,w6,w1,w2,w4],[w64,w1,w2,w18,w4],[w29,w65,w45,w1,w4],[w29,w39,w1,w31,w4],[w29,w6,w35,w2,w4],[w29,w6,w1,w2,w43],[w29,w6,w1,w2,w66],[w29,w45,w0,w35,w4],[w29,w67,w0,w35,w4],[w29,w8,w1,w31,w4],[w29,w68,w1,w30,w2],[w29,w69,w35,w2,w4],[w29,w21,w0,w1,w41],[w29,w70,w35,w2,w4],[w29,w70,w1,w71,w4],[w29,w72,w1,w31,w4],[w29,w0,w35,w30,w2],[w29,w0,w35,w73,w4],[w29,w0,w35,w31,w4],[w29,w0,w35,w2,w32],[w29,w0,w35,w2,w74],[w29,w0,w35,w2,w75],[w29,w0,w1,w71,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 5 [224418248204061]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w29,w35,w2,w18,w4],[w29,w1,w30,w2,w58],[w29,w1,w2,w32,w58],[w29,w1,w2,w56,w4],[w29,w1,w2,w76,w4],[w77,w0,w1,w2,w41],[w77,w0,w1,w2,w78],[w79,w6,w1,w2,w4],[w79,w1,w2,w18,w4],[w80,w0,w1,w31,w4],[w81,w82,w1,w2,w4],[w81,w0,w1,w31,w4],[w81,w1,w83,w2,w4],[w84,w0,w1,w2,w32],[w85,w86,w1,w2,w4],[w85,w0,w1,w2,w41],[w85,w0,w1,w2,w32],[w85,w87,w1,w2,w4],[w88,w0,w35,w2,w4],[w89,w0,w35,w2,w4],[w65,w34,w35,w1,w4],[w65,w45,w35,w1,w4],[w33,w34,w35,w1,w4],[w33,w10,w35,w38,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 5 [159380751195596]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_2 : List (List Nat) := [[w90,w91,w10,w35,w2],[w90,w10,w35,w38,w2],[w36,w34,w1,w38,w4],[w92,w0,w35,w2,w4],[w93,w1,w2,w94,w4],[w39,w6,w47,w1,w4],[w39,w47,w1,w18,w4],[w39,w10,w0,w35,w7],[w39,w0,w95,w1,w4],[w39,w20,w35,w2,w58],[w39,w35,w1,w50,w4],[w39,w35,w1,w31,w4],[w39,w1,w18,w4,w96],[w6,w42,w1,w2,w4],[w6,w97,w10,w2,w55],[w6,w47,w10,w1,w2],[w6,w47,w1,w2,w32],[w6,w47,w1,w2,w58],[w6,w47,w1,w2,w98],[w6,w10,w35,w7,w2],[w6,w10,w35,w2,w4],[w6,w95,w1,w2,w4],[w6,w20,w35,w2,w4],[w6,w40,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_2 : LevelN true s17_T 4 s17_d_4_2 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 17 [17932119447110074383,8017516468570496838,24477463351288307]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_3 : List (List Nat) := [[w6,w1,w99,w2,w4],[w6,w1,w100,w2,w4],[w6,w1,w2,w32,w96],[w6,w1,w2,w101,w4],[w6,w1,w2,w94,w4],[w6,w1,w2,w43,w55],[w6,w1,w2,w4,w102],[w6,w1,w2,w58,w96],[w103,w0,w1,w26,w4],[w104,w0,w1,w31,w4],[w42,w10,w0,w7,w2],[w42,w1,w2,w18,w4],[w97,w105,w0,w2,w55],[w97,w53,w21,w1,w55],[w106,w21,w0,w1,w41],[w107,w82,w1,w4,w55],[w107,w0,w20,w35,w4],[w107,w20,w35,w83,w4],[w34,w10,w0,w35,w4],[w34,w10,w35,w38,w4],[w34,w0,w20,w35,w4],[w34,w37,w35,w38,w4],[w34,w20,w35,w38,w4],[w34,w35,w1,w50,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_3 : LevelN true s17_T 4 s17_d_4_3 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 13 [10445172130088875807,14069212201970773323,14]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_4 : List (List Nat) := [[w34,w35,w1,w38,w28],[w34,w35,w1,w38,w108],[w34,w35,w60,w38,w4],[w34,w1,w38,w24,w4],[w45,w91,w35,w1,w4],[w45,w0,w20,w35,w4],[w45,w0,w109,w4,w55],[w23,w35,w1,w2,w4],[w3,w21,w1,w4,w55],[w110,w0,w1,w26,w4],[w110,w1,w38,w24,w4],[w111,w91,w35,w1,w4],[w67,w91,w35,w1,w4],[w46,w8,w1,w31,w4],[w46,w0,w1,w4,w62],[w112,w1,w2,w18,w55],[w47,w8,w21,w1,w4],[w47,w53,w21,w1,w4],[w47,w21,w113,w1,w4],[w47,w21,w1,w12,w4],[w47,w0,w1,w30,w2],[w8,w21,w1,w41,w55],[w8,w35,w1,w50,w4],[w8,w35,w1,w31,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_4 : LevelN true s17_T 4 s17_d_4_4 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 19 [13747078494015453711,12619360068641427700,4565285484118352123,2]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_5 : List (List Nat) := [[w8,w1,w31,w4,w62],[w91,w10,w35,w7,w2],[w91,w10,w38,w2,w4],[w91,w10,w2,w4,w114],[w91,w105,w35,w2,w4],[w91,w115,w35,w2,w4],[w91,w53,w20,w35,w2],[w91,w20,w35,w116,w2],[w91,w20,w35,w2,w117],[w91,w20,w35,w2,w58],[w91,w20,w38,w2,w4],[w91,w35,w1,w73,w4],[w91,w35,w1,w118,w4],[w91,w35,w1,w31,w4],[w91,w35,w119,w2,w4],[w91,w1,w2,w94,w4],[w82,w10,w35,w2,w4],[w82,w53,w20,w35,w2],[w82,w20,w35,w30,w2],[w82,w20,w35,w2,w58],[w82,w35,w83,w2,w4],[w82,w1,w120,w4,w55],[w82,w1,w2,w4,w121],[w82,w1,w2,w4,w102]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_5 : LevelN true s17_T 4 s17_d_4_5 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 5 [185946801775]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_6 : List (List Nat) := [[w82,w1,w2,w4,w96],[w48,w0,w1,w30,w2],[w122,w0,w1,w2,w4],[w9,w35,w83,w2,w4],[w123,w10,w0,w35,w7],[w13,w10,w0,w35,w2],[w13,w35,w83,w2,w4],[w124,w0,w35,w2,w32],[w125,w35,w1,w2,w4],[w126,w1,w2,w4,w55],[w10,w127,w0,w35,w2],[w10,w128,w35,w2,w4],[w10,w21,w0,w35,w7],[w10,w49,w35,w2,w4],[w10,w49,w1,w7,w55],[w10,w86,w35,w2,w4],[w10,w0,w15,w35,w7],[w10,w0,w35,w50,w4],[w10,w0,w35,w51,w2],[w10,w0,w35,w7,w129],[w10,w0,w35,w7,w24],[w10,w0,w35,w2,w41],[w10,w0,w35,w2,w32],[w10,w0,w35,w2,w130]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_6 : LevelN true s17_T 4 s17_d_4_6 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 7 [1015275909209452655,61]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_7 : List (List Nat) := [[w10,w0,w35,w2,w131],[w10,w0,w26,w2,w4],[w10,w0,w7,w2,w101],[w10,w0,w7,w2,w94],[w10,w0,w7,w2,w114],[w10,w0,w2,w94,w4],[w10,w87,w35,w2,w4],[w10,w35,w50,w38,w4],[w10,w35,w51,w38,w2],[w10,w35,w83,w2,w4],[w10,w35,w38,w7,w2],[w10,w35,w7,w2,w18],[w10,w35,w2,w18,w4],[w10,w38,w2,w24,w4],[w10,w38,w2,w4,w114],[w105,w0,w35,w7,w2],[w132,w0,w20,w35,w2],[w115,w35,w38,w2,w4],[w133,w83,w2,w4,w55],[w134,w0,w2,w32,w55],[w135,w86,w2,w4,w55],[w135,w0,w2,w41,w55],[w135,w0,w2,w41,w136],[w135,w0,w2,w32,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_7 : LevelN true s17_T 4 s17_d_4_7 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 8 [338852025670139245]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_8 : List (List Nat) := [[w135,w87,w2,w4,w55],[w137,w0,w20,w35,w2],[w138,w0,w35,w2,w4],[w52,w0,w35,w2,w4],[w52,w0,w1,w7,w55],[w139,w0,w1,w2,w4],[w68,w35,w1,w30,w2],[w140,w21,w1,w41,w55],[w128,w1,w99,w2,w4],[w128,w1,w2,w4,w102],[w53,w21,w20,w35,w2],[w53,w21,w35,w1,w7],[w53,w21,w1,w41,w55],[w53,w0,w141,w35,w2],[w53,w1,w26,w2,w4],[w142,w0,w20,w35,w2],[w143,w21,w0,w1,w41],[w144,w0,w1,w2,w4],[w145,w0,w1,w2,w4],[w21,w146,w1,w41,w55],[w21,w113,w1,w41,w55],[w21,w0,w95,w1,w4],[w21,w0,w35,w1,w41],[w21,w0,w1,w41,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_8 : LevelN true s17_T 4 s17_d_4_8 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 10 [11671603036325514571,3254394781]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_9 : List (List Nat) := [[w21,w0,w1,w41,w136],[w21,w19,w35,w12,w4],[w21,w1,w148,w7,w55],[w21,w1,w12,w41,w55],[w149,w0,w1,w41,w55],[w49,w1,w99,w2,w4],[w49,w1,w2,w4,w102],[w86,w1,w2,w4,w102],[w113,w35,w1,w50,w4],[w70,w1,w71,w4,w55],[w0,w150,w1,w2,w4],[w0,w95,w2,w17,w4],[w0,w151,w1,w31,w4],[w0,w19,w1,w26,w4],[w0,w15,w1,w32,w55],[w0,w152,w35,w2,w32],[w0,w20,w35,w116,w2],[w0,w20,w35,w30,w2],[w0,w20,w35,w153,w2],[w0,w20,w35,w120,w4],[w0,w20,w35,w50,w4],[w0,w20,w35,w73,w4],[w0,w20,w35,w2,w32],[w0,w20,w26,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_9 : LevelN true s17_T 4 s17_d_4_9 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 6 [707598066392494143]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_10 : List (List Nat) := [[w0,w20,w2,w94,w4],[w0,w20,w2,w24,w154],[w0,w35,w155,w2,w4],[w0,w35,w57,w2,w4],[w0,w35,w2,w4,w156],[w0,w35,w2,w4,w157],[w0,w40,w2,w41],[w0,w40,w2,w41,w4],[w0,w40,w2,w41,w136],[w0,w40,w2,w17,w4],[w0,w61,w1,w31,w4],[w0,w158,w2,w32,w55],[w0,w109,w30,w2,w55],[w0,w109,w73,w4,w55],[w0,w109,w2,w32,w55],[w0,w1,w99,w2,w32],[w0,w1,w159,w2,w32],[w0,w1,w54,w2,w55],[w0,w1,w30,w160,w55],[w0,w1,w30,w2,w161],[w0,w1,w30,w2,w96],[w0,w1,w30,w162,w55],[w0,w1,w163,w2,w55],[w0,w1,w164,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_10 : LevelN true s17_T 4 s17_d_4_10 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 9 [2013121192553088111,2847]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_11 : List (List Nat) := [[w0,w1,w50,w26,w4],[w0,w1,w73,w41,w55],[w0,w1,w73,w78,w55],[w0,w1,w26,w7,w4],[w0,w1,w165,w2,w4],[w0,w1,w7,w24,w154],[w0,w1,w166,w2,w4],[w0,w1,w31,w167,w4],[w0,w1,w31,w41,w55],[w0,w1,w31,w168,w4],[w0,w1,w31,w169,w4],[w0,w1,w31,w170,w4],[w0,w1,w167,w2,w4],[w0,w1,w171,w32,w55],[w0,w1,w71,w74,w55],[w0,w1,w172,w41,w55],[w0,w1,w172,w78,w55],[w0,w1,w2,w41,w173],[w0,w1,w2,w41,w174],[w0,w1,w2,w41,w175],[w0,w1,w2,w41,w102],[w0,w1,w2,w41,w176],[w0,w1,w2,w41,w177],[w0,w1,w2,w173,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_11 : LevelN true s17_T 4 s17_d_4_11 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 3 [449055]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_12 : List (List Nat) := [[w0,w1,w2,w178,w55],[w0,w1,w2,w32,w179],[w0,w1,w2,w32,w180],[w0,w1,w2,w32,w181],[w0,w1,w2,w32,w102],[w0,w1,w2,w94,w4],[w0,w1,w2,w169,w4],[w0,w1,w2,w182,w4],[w0,w1,w2,w183,w4],[w0,w1,w2,w4,w184],[w0,w1,w2,w78,w175],[w87,w1,w2,w4,w102],[w95,w1,w2,w18,w4],[w19,w1,w56,w4,w55],[w20,w35,w120,w83,w4],[w20,w35,w50,w38,w4],[w20,w35,w2,w18,w4],[w20,w1,w2,w56,w55],[w20,w38,w2,w24,w4],[w35,w1,w185,w2,w4],[w35,w1,w30,w38,w2],[w35,w1,w30,w2,w58],[w35,w1,w186,w2,w4],[w35,w1,w187,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_12 : LevelN true s17_T 4 s17_d_4_12 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 5 [632386641414987]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_13 : List (List Nat) := [[w35,w1,w50,w51,w4],[w35,w1,w188,w2,w4],[w35,w1,w189,w2,w4],[w35,w1,w38,w2,w28],[w35,w1,w38,w2,w32],[w35,w1,w38,w2,w74],[w35,w1,w38,w2,w108],[w35,w1,w38,w2,w75],[w35,w1,w2,w190,w4],[w35,w1,w2,w32,w58],[w35,w1,w2,w56,w4],[w35,w1,w2,w76,w4],[w35,w191,w38,w2,w4],[w35,w119,w38,w2,w4],[w35,w60,w38,w2,w4],[w35,w60,w2,w4,w58],[w1,w192,w38,w2,w4],[w1,w99,w2,w18,w4],[w1,w57,w2,w58,w55],[w1,w59,w2,w4,w55],[w1,w60,w31,w4,w55],[w1,w185,w2,w4,w55],[w1,w30,w193,w2,w55],[w1,w30,w31,w2,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_13 : LevelN true s17_T 4 s17_d_4_13 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 11 [2249249767919415165,4896942520371503613]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_14 : List (List Nat) := [[w1,w30,w31,w55],[w1,w187,w2,w4,w55],[w1,w50,w26,w38,w4],[w1,w50,w38,w24,w4],[w1,w26,w38,w2,w4],[w1,w26,w12,w2,w4],[w1,w26,w2,w194,w4],[w1,w83,w2,w4,w121],[w1,w83,w2,w4,w102],[w1,w83,w2,w4,w96],[w1,w189,w2,w4,w55],[w1,w38,w7,w24,w4],[w1,w38,w2,w195,w4],[w1,w38,w2,w94,w4],[w1,w31,w196,w4,w55],[w1,w31,w32,w55],[w1,w197,w56,w4,w55],[w1,w2,w5,w58,w55],[w1,w2,w18,w101,w4],[w1,w2,w18,w94,w4],[w1,w2,w18,w4,w102],[w1,w2,w94,w198,w4],[w119,w38,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_14 : LevelN true s17_T 4 s17_d_4_14 := levelStep_fast (nl := 41) (nx := s17_x_3) (decHints s17_P 15 [18360833867545100863,2105134923593494291,35980]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4 : List (List Nat) := (s17_d_4_0 ++ (s17_d_4_1 ++ (s17_d_4_2 ++ (s17_d_4_3 ++ (s17_d_4_4 ++ (s17_d_4_5 ++ (s17_d_4_6 ++ (s17_d_4_7 ++ (s17_d_4_8 ++ (s17_d_4_9 ++ (s17_d_4_10 ++ (s17_d_4_11 ++ (s17_d_4_12 ++ (s17_d_4_13 ++ s17_d_4_14))))))))))))))
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append s17_l_4_0 (LevelN_append s17_l_4_1 (LevelN_append s17_l_4_2 (LevelN_append s17_l_4_3 (LevelN_append s17_l_4_4 (LevelN_append s17_l_4_5 (LevelN_append s17_l_4_6 (LevelN_append s17_l_4_7 (LevelN_append s17_l_4_8 (LevelN_append s17_l_4_9 (LevelN_append s17_l_4_10 (LevelN_append s17_l_4_11 (LevelN_append s17_l_4_12 (LevelN_append s17_l_4_13 s17_l_4_14))))))))))))))
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 359 = s17_d_4.length := by decide +kernel
def s17_d_5_0 : List (List Nat) := [[w199,w0,w1,w2,w41,w55],[w199,w0,w1,w2,w78,w55],[w29,w6,w1,w7,w2,w4],[w29,w6,w1,w2,w4],[w29,w6,w1,w2,w4,w55],[w29,w45,w0,w1,w4],[w29,w45,w0,w1,w4,w55],[w29,w67,w0,w1,w4],[w29,w67,w0,w1,w4,w55],[w29,w82,w1,w2,w4],[w29,w13,w0,w1,w2,w4],[w29,w14,w0,w1,w2,w4],[w29,w200,w0,w1,w2,w4],[w29,w69,w1,w2,w4],[w29,w69,w1,w2,w4,w55],[w29,w142,w0,w1,w2,w4],[w29,w201,w0,w1,w2,w4],[w29,w202,w0,w1,w2,w4],[w29,w149,w0,w1,w2,w4],[w29,w86,w1,w2,w4],[w29,w70,w1,w2,w4],[w29,w70,w1,w2,w4,w55],[w29,w0,w203,w1,w2,w4],[w29,w0,w204,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 48 [8213071439760503007,18090867291721418271,68351900192715520,14538148379225689068,702860246829961465,13190769507367522094,10178661965598154570]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w29,w0,w205,w1,w2,w4],[w29,w0,w15,w1,w2,w4],[w29,w0,w1,w16,w2,w4],[w29,w0,w1,w206,w2,w4],[w29,w0,w1,w30,w2],[w29,w0,w1,w30,w2,w4],[w29,w0,w1,w30,w2,w55],[w29,w0,w1,w73,w2,w4],[w29,w0,w1,w73,w4],[w29,w0,w1,w73,w4,w55],[w29,w0,w1,w207,w2,w4],[w29,w0,w1,w208,w2,w4],[w29,w0,w1,w209,w2,w4],[w29,w0,w1,w31,w2,w4],[w29,w0,w1,w31,w4],[w29,w0,w1,w31,w4,w55],[w29,w0,w1,w210,w2,w4],[w29,w0,w1,w2,w41],[w29,w0,w1,w2,w41,w4],[w29,w0,w1,w2,w32],[w29,w0,w1,w2,w32,w4],[w29,w0,w1,w2,w32,w55],[w29,w0,w1,w2,w130,w4],[w29,w0,w1,w2,w211,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 57 [2236071972493718381,14454054447799064283,6602547214566235641,6614845699886477679,10026621423163129647,12362926644639304719,2282105700958765535,6582923023810677196,156]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w29,w0,w1,w2,w74],[w29,w0,w1,w2,w74,w55],[w29,w0,w1,w2,w78],[w29,w0,w1,w2,w75],[w29,w0,w1,w2,w75,w55],[w29,w87,w1,w2,w4],[w29,w1,w83,w2,w4],[w212,w0,w1,w30,w2,w55],[w213,w82,w1,w2,w4,w55],[w213,w0,w1,w30,w2,w55],[w213,w0,w1,w2,w75,w55],[w213,w1,w83,w2,w4,w55],[w214,w0,w1,w2,w41,w55],[w215,w0,w1,w2,w32,w55],[w216,w6,w1,w2,w4,w55],[w216,w45,w0,w1,w4,w55],[w216,w82,w1,w2,w4,w55],[w216,w86,w1,w2,w4,w55],[w216,w0,w1,w30,w2,w55],[w216,w0,w1,w73,w4,w55],[w216,w0,w1,w2,w41,w55],[w216,w0,w1,w2,w32,w55],[w216,w87,w1,w2,w4,w55],[w216,w1,w83,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 42 [17630309385847376781,44255144921864221,2157553367855946587,16087205271648198407,1419780354389946497,1081823]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w65,w45,w1,w4,w55],[w65,w217,w1,w2,w4,w55],[w65,w0,w1,w218,w2,w4],[w65,w0,w1,w2,w41,w55],[w65,w0,w1,w2,w170,w4],[w65,w35,w1,w38,w2,w4],[w65,w35,w1,w12,w2,w4],[w65,w35,w1,w2,w194,w4],[w219,w45,w0,w1,w4,w55],[w219,w53,w21,w1,w2,w55],[w219,w53,w0,w35,w1,w2],[w219,w142,w0,w1,w2,w55],[w219,w0,w1,w30,w2,w55],[w219,w0,w1,w73,w4,w55],[w219,w0,w1,w2,w32,w55],[w33,w35,w1,w38,w2,w4],[w90,w91,w35,w1,w2,w4],[w90,w10,w0,w35,w1,w2],[w90,w10,w0,w35,w2],[w90,w10,w0,w1,w99,w2],[w90,w220,w0,w35,w1,w2],[w90,w53,w0,w35,w1,w2],[w90,w202,w0,w1,w2,w55],[w90,w0,w205,w1,w2,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 43 [12885853909832326363,13776775331635195965,12631256155338448371,256591989100830471,1133955270864472175,17945022596110487031,185]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 : List (List Nat) := [[w90,w0,w1,w30,w2,w55],[w90,w0,w1,w148,w2,w55],[w90,w0,w1,w221,w2,w4],[w90,w0,w1,w222,w2,w4],[w90,w35,w1,w38,w2,w4],[w223,w45,w0,w1,w4,w55],[w223,w0,w1,w30,w2,w55],[w223,w0,w1,w73,w4,w55],[w223,w0,w1,w2,w32,w55],[w224,w1,w2,w211,w4,w55],[w225,w0,w1,w2,w41,w55],[w226,w0,w1,w2,w32,w55],[w39,w97,w0,w1,w4,w55],[w39,w47,w0,w1,w7,w4],[w39,w47,w0,w1,w4],[w39,w10,w0,w35,w2,w4],[w39,w10,w0,w1,w7,w55],[w39,w14,w0,w1,w4,w55],[w39,w0,w227,w1,w4,w55],[w39,w0,w19,w35,w1,w4],[w39,w0,w15,w1,w4,w55],[w39,w0,w20,w35,w2,w4],[w39,w0,w35,w1,w7,w4],[w39,w0,w1,w99,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 50 [2158978071140871979,17781578166810636299,7817259906552381233,6886925202466993343,7792985765249508337,10898626405855070963,2922362693446683]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 : List (List Nat) := [[w39,w0,w1,w7,w98,w55],[w39,w0,w1,w208,w4,w55],[w39,w0,w1,w210,w4,w55],[w39,w0,w1,w2,w4,w180],[w39,w19,w1,w4,w58,w55],[w39,w20,w1,w2,w58,w55],[w39,w35,w1,w38,w2,w4],[w39,w35,w1,w2,w4,w58],[w39,w1,w7,w18,w4,w55],[w39,w1,w31,w4,w55],[w6,w97,w1,w2,w4,w55],[w6,w47,w0,w1,w2,w4],[w6,w47,w1,w2,w4],[w6,w47,w1,w2,w4,w55],[w6,w10,w1,w7,w2,w55],[w6,w10,w1,w2,w4,w55],[w6,w228,w1,w2,w4,w55],[w6,w53,w1,w7,w2,w55],[w6,w0,w1,w2,w4,w96],[w6,w20,w1,w2,w4,w55],[w6,w35,w1,w7,w2,w4],[w6,w35,w1,w2,w4],[w6,w35,w1,w2,w4,w55],[w6,w1,w7,w2,w32,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 90 [17911343312337721029,17332941491954376597,16094729030613305885,8031041432213385905,12817055387540742395,12402336958711474359,17426748969947560815,8032521396741242054,17343607922877240314,8054403949156724710,574419130872747775,8931089939952955738,16797863039581912859,16071086197634560746,13806902533455550641,6]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_6 : List (List Nat) := [[w6,w1,w7,w2,w58,w55],[w6,w1,w7,w2,w98,w55],[w6,w1,w2,w18,w4,w55],[w6,w1,w2,w17,w4,w55],[w6,w1,w2,w229,w4,w55],[w6,w1,w2,w4,w55,w230],[w6,w1,w2,w4,w55,w96],[w6,w1,w2,w4,w96],[w231,w0,w1,w2,w4,w55],[w232,w0,w1,w2,w32,w55],[w103,w10,w0,w35,w2,w4],[w103,w53,w21,w1,w4,w55],[w103,w21,w0,w35,w1,w4],[w103,w21,w1,w12,w4,w55],[w103,w149,w0,w1,w4,w55],[w103,w0,w1,w30,w2,w55],[w103,w0,w1,w73,w4,w55],[w103,w0,w1,w31,w4,w55],[w103,w0,w1,w2,w75,w55],[w103,w0,w191,w2,w4,w55],[w233,w0,w1,w31,w4,w55],[w234,w0,w1,w2,w4,w55],[w42,w0,w1,w7,w2,w4],[w97,w10,w0,w7,w2,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_6 : LevelN true s17_T 5 s17_d_5_6 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 64 [1673982744458427199,16112748342470244927,17944015056049132208,17384421345490236034,13205080937833897015,17420588314598420242,7707219325960017693,17693276361128366541,18383677135463923562,53413260675]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_7 : List (List Nat) := [[w97,w10,w0,w2,w4,w55],[w97,w53,w0,w1,w2,w55],[w97,w21,w0,w1,w4,w55],[w97,w0,w1,w2,w4,w96],[w97,w0,w1,w2,w58,w55],[w97,w1,w2,w18,w4,w55],[w106,w0,w1,w2,w41],[w106,w0,w1,w2,w41,w4],[w235,w0,w1,w30,w2,w55],[w107,w0,w20,w1,w4,w55],[w107,w20,w1,w83,w4,w55],[w34,w0,w35,w1,w4],[w34,w35,w1,w38,w2,w4],[w34,w35,w1,w38,w4],[w45,w0,w20,w1,w4,w55],[w45,w0,w35,w1,w4],[w45,w0,w35,w1,w4,w55],[w45,w0,w1,w229,w4,w55],[w45,w0,w1,w4,w55,w236],[w3,w0,w1,w2,w4,w55],[w110,w91,w35,w1,w2,w4],[w110,w82,w1,w2,w4,w55],[w110,w123,w0,w35,w1,w4],[w110,w13,w0,w1,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_7 : LevelN true s17_T 5 s17_d_5_7 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 97 [8025212177585831883,18383530762151517960,3136699690812235920,18212372118169923281,13770719149876259687,10014430520528975554,7829497652308483568,9795557720679956527,13172958318210166831,1004792822465935045,12901418442211836569,68608542511313120,16094774418657753075,16857679597220304]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_8 : List (List Nat) := [[w110,w10,w0,w35,w2,w4],[w110,w200,w0,w1,w4,w55],[w110,w53,w21,w1,w4,w55],[w110,w21,w0,w35,w1,w4],[w110,w21,w1,w12,w4,w55],[w110,w149,w0,w1,w4,w55],[w110,w0,w204,w1,w4,w55],[w110,w0,w15,w1,w4,w55],[w110,w0,w20,w35,w2,w4],[w110,w0,w1,w99,w2,w4],[w110,w0,w1,w30,w2,w55],[w110,w0,w1,w221,w2,w4],[w110,w0,w1,w73,w4,w55],[w110,w0,w1,w222,w2,w4],[w110,w35,w1,w38,w2,w4],[w110,w1,w83,w2,w4,w55],[w67,w228,w0,w1,w4,w55],[w67,w0,w35,w1,w4],[w67,w0,w35,w1,w4,w55],[w67,w0,w1,w4,w55,w230],[w237,w149,w0,w1,w4,w55],[w237,w0,w1,w30,w2,w55],[w237,w0,w1,w73,w4,w55],[w237,w0,w1,w31,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_8 : LevelN true s17_T 5 s17_d_5_8 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 26 [17082482427540749244,6623906585009763279,2368632500819776153,142]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_9 : List (List Nat) := [[w237,w0,w1,w2,w75,w55],[w46,w0,w1,w31,w4],[w46,w0,w1,w31,w4,w55],[w238,w0,w1,w7,w2,w55],[w112,w0,w1,w7,w2,w55],[w47,w8,w0,w1,w2,w4],[w47,w10,w0,w1,w7,w2],[w47,w10,w0,w1,w2,w4],[w47,w53,w0,w1,w7,w2],[w47,w53,w0,w1,w2,w4],[w47,w21,w0,w1,w4],[w47,w113,w0,w1,w2,w4],[w47,w0,w1,w12,w2,w4],[w47,w0,w1,w7,w2,w58],[w47,w0,w1,w7,w2,w98],[w47,w0,w1,w2,w18,w4],[w47,w0,w1,w2,w17,w4],[w47,w1,w2,w18,w4],[w239,w0,w1,w73,w4,w55],[w239,w0,w1,w2,w4,w55],[w240,w0,w1,w73,w4,w55],[w241,w0,w1,w30,w2,w55],[w8,w68,w35,w1,w2,w4],[w8,w0,w20,w35,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_9 : LevelN true s17_T 5 s17_d_5_9 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 69 [5827516355495984191,17518776014240999413,17518840162135815411,224614209804009292,14371144155571670198,18410474448328334836,5703560395838492436,8448725377878031474,8727412164667613052,1123190002244801527,446]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_10 : List (List Nat) := [[w8,w0,w1,w2,w41,w55],[w8,w0,w1,w2,w78,w55],[w8,w204,w1,w2,w4,w55],[w8,w20,w1,w2,w58,w55],[w8,w35,w1,w38,w2,w4],[w8,w35,w1,w2,w4,w58],[w8,w1,w7,w2,w58,w55],[w8,w1,w31,w2,w4,w55],[w8,w1,w31,w4,w55],[w91,w9,w35,w1,w2,w4],[w91,w10,w0,w35,w2,w4],[w91,w10,w35,w1,w2,w4],[w91,w10,w35,w2,w4],[w91,w68,w35,w1,w2,w4],[w91,w53,w35,w1,w2,w4],[w91,w0,w20,w35,w2,w4],[w91,w20,w35,w2,w4],[w91,w35,w1,w242,w2,w4],[w91,w35,w1,w116,w2,w4],[w91,w35,w1,w12,w2,w4],[w91,w35,w1,w7,w2,w4],[w91,w35,w1,w2,w195,w4],[w91,w35,w1,w2,w194,w4],[w91,w35,w1,w2,w243,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_10 : LevelN true s17_T 5 s17_d_5_10 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 82 [468901878222782943,13380292478128575311,1008685231372103887,4967481512782016481,12330284818443846111,13744626220742419099,17604442900670578360,2517900181462405106,14653865129780142303,5899601504212766464,940971418176180467,10732091865845526927,2157733471382802655,17852796022595058362,58637]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_11 : List (List Nat) := [[w91,w35,w1,w2,w4,w117],[w91,w35,w1,w2,w4,w58],[w91,w35,w1,w2,w4,w98],[w91,w35,w1,w2,w4,w244],[w91,w1,w38,w2,w4],[w82,w9,w1,w2,w4,w55],[w82,w13,w1,w2,w4,w55],[w82,w10,w1,w2,w4,w55],[w82,w53,w20,w1,w2,w55],[w82,w0,w20,w35,w2,w4],[w82,w20,w35,w2,w4],[w82,w20,w1,w30,w2,w55],[w82,w20,w1,w2,w58,w55],[w82,w35,w1,w2,w4],[w82,w1,w83,w2,w4,w55],[w82,w1,w7,w2,w4,w55],[w82,w1,w2,w245,w4,w55],[w82,w1,w2,w243,w4,w55],[w82,w1,w2,w4,w55,w246],[w247,w0,w1,w2,w4,w55],[w248,w0,w1,w2,w4,w55],[w249,w0,w1,w30,w2,w55],[w250,w0,w1,w2,w4,w55],[w251,w0,w1,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_11 : LevelN true s17_T 5 s17_d_5_11 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 84 [17784960587515494799,6980535406780674114,6919586220907408564,12839710792043208182,17343096017138872753,13039380939423674788,17356790435557864847,6849397446201511429,13424964453022042959,10310623886484394738,2516123693487681543,1556487669]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_12 : List (List Nat) := [[w252,w0,w1,w2,w4,w55],[w253,w0,w35,w1,w2,w4],[w9,w254,w0,w35,w2,w4],[w9,w0,w20,w35,w2,w4],[w9,w35,w1,w38,w2,w4],[w9,w1,w83,w2,w4,w55],[w123,w10,w0,w35,w2,w4],[w123,w0,w20,w35,w2,w4],[w123,w0,w35,w1,w7,w4],[w255,w0,w1,w2,w4,w55],[w13,w10,w0,w1,w2,w55],[w13,w53,w0,w1,w2,w55],[w13,w0,w20,w35,w2,w4],[w13,w0,w35,w1,w2,w4],[w13,w0,w1,w2,w58,w55],[w13,w0,w1,w2,w98,w55],[w13,w1,w83,w2,w4,w55],[w256,w0,w1,w2,w4,w55],[w124,w0,w1,w2,w32,w55],[w257,w0,w35,w1,w2,w4],[w258,w0,w1,w2,w4,w55],[w10,w127,w0,w1,w2,w55],[w10,w254,w0,w35,w2,w4],[w10,w259,w0,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_12 : LevelN true s17_T 5 s17_d_5_12 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 31 [17321090272772202929,10348416978109395114,4294455537905408248,18114005364288565057,15733187786412]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_13 : List (List Nat) := [[w10,w260,w0,w2,w4,w55],[w10,w68,w0,w35,w2,w4],[w10,w128,w1,w2,w4,w55],[w10,w53,w0,w35,w2,w4],[w10,w143,w0,w1,w2,w4],[w10,w261,w0,w35,w2,w4],[w10,w262,w0,w35,w2,w4],[w10,w263,w0,w2,w4,w55],[w10,w21,w0,w35,w2,w4],[w10,w21,w0,w1,w7,w55],[w10,w49,w1,w2,w4,w55],[w10,w86,w1,w2,w4,w55],[w10,w113,w0,w35,w2,w4],[w10,w0,w264,w35,w2,w4],[w10,w0,w19,w35,w2,w4],[w10,w0,w265,w2,w4,w55],[w10,w0,w15,w35,w2,w4],[w10,w0,w15,w1,w7,w55],[w10,w0,w20,w35,w2],[w10,w0,w20,w35,w2,w4],[w10,w0,w35,w1,w7,w2],[w10,w0,w35,w38,w2,w4],[w10,w0,w35,w7,w2],[w10,w0,w35,w7,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_13 : LevelN true s17_T 5 s17_d_5_13 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 69 [2158560469755469771,4879139798666491587,10351796705324299823,17942423404328263163,10321690708283961202,387555467508805880,14960271282695774960,8286217629724970494,17739668987742322639,17985634997450428259,10767918202713]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_14 : List (List Nat) := [[w10,w0,w35,w2,w129,w4],[w10,w0,w35,w2,w194,w4],[w10,w0,w35,w2,w24,w4],[w10,w0,w35,w2,w4,w114],[w10,w0,w1,w99,w7,w2],[w10,w0,w1,w7,w129,w55],[w10,w0,w1,w208,w2,w55],[w10,w0,w1,w2,w41,w55],[w10,w0,w1,w2,w32,w55],[w10,w0,w1,w2,w130,w55],[w10,w0,w7,w2,w17,w55],[w10,w0,w2,w4,w114],[w10,w87,w1,w2,w4,w55],[w10,w35,w1,w38,w2,w4],[w10,w35,w38,w2,w4],[w10,w1,w83,w2,w4,w55],[w10,w1,w7,w2,w18,w55],[w10,w1,w2,w18,w4,w55],[w220,w0,w20,w35,w2],[w220,w0,w20,w35,w2,w4],[w220,w0,w35,w1,w7,w2],[w105,w0,w35,w2,w4],[w105,w0,w35,w2,w4,w55],[w105,w0,w1,w7,w2,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_14 : LevelN true s17_T 5 s17_d_5_14 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 92 [10590640028586932879,11459964487214439929,2161322895844859126,2157517727689011320,11498518974839250936,16100648836270591792,7633713578484106897,14628287465673916619,1007418594813415903,11458215043015888809,5412763535309141683,10629867942544979359,12686146821219073033,18123011740862984945,155603]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_15 : List (List Nat) := [[w132,w0,w35,w1,w2,w4],[w115,w0,w35,w2,w4],[w115,w0,w35,w2,w4,w55],[w266,w0,w35,w1,w2,w4],[w228,w69,w1,w2,w4,w55],[w228,w70,w1,w2,w4,w55],[w228,w0,w1,w31,w4,w55],[w228,w0,w1,w2,w32,w55],[w228,w0,w1,w2,w74,w55],[w137,w0,w20,w1,w2,w55],[w267,w0,w1,w2,w55],[w268,w0,w1,w2,w4,w55],[w138,w0,w1,w2,w4,w55],[w52,w0,w1,w2,w4,w55],[w269,w0,w1,w4,w55],[w14,w21,w0,w1,w4,w55],[w14,w0,w35,w1,w2,w4],[w14,w0,w1,w2,w4,w55],[w270,w0,w1,w2,w4,w55],[w271,w0,w1,w2,w4,w55],[w254,w0,w119,w2,w4,w55],[w272,w0,w1,w2,w4,w55],[w273,w0,w1,w2,w4,w55],[w274,w0,w1,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_15 : LevelN true s17_T 5 s17_d_5_15 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 37 [440775735128470406,12108784620055682819,17487671661880358939,6193679924347519517,19136739]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_16 : List (List Nat) := [[w68,w113,w35,w1,w2,w4],[w68,w0,w20,w35,w2,w4],[w68,w0,w1,w99,w2,w4],[w68,w0,w1,w2,w4,w180],[w68,w1,w30,w2,w4,w55],[w68,w1,w30,w2,w55],[w68,w1,w275,w2,w4,w55],[w276,w0,w1,w2,w4,w55],[w200,w0,w35,w1,w2,w4],[w140,w0,w1,w2,w41,w55],[w277,w0,w1,w2,w4,w55],[w53,w21,w19,w1,w4,w55],[w53,w21,w20,w1,w2,w55],[w53,w21,w35,w1,w2,w4],[w53,w21,w1,w7,w4,w55],[w53,w21,w1,w7,w55],[w53,w0,w227,w1,w2,w55],[w53,w0,w20,w35,w1,w2],[w53,w0,w20,w35,w2],[w53,w0,w20,w35,w2,w4],[w53,w0,w141,w1,w2,w55],[w53,w0,w35,w1,w7,w2],[w53,w0,w1,w99,w2,w4],[w53,w0,w1,w16,w2,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_16 : LevelN true s17_T 5 s17_d_5_16 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 67 [11177356751093539295,8367112521745633579,10126658186481533407,15716993356713988575,17664181377047278047,6071896017153506056,1006377804461815989,16211150205671476403,17633157469588233715,844976539571990404,5983]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_17 : List (List Nat) := [[w53,w0,w1,w218,w2,w4],[w53,w0,w1,w208,w2,w55],[w53,w0,w1,w2,w41,w55],[w53,w0,w1,w2,w211,w55],[w53,w0,w1,w2,w170,w4],[w69,w35,w1,w2,w4],[w69,w35,w1,w2,w4,w55],[w69,w1,w2,w4,w55,w230],[w278,w0,w1,w2,w4,w55],[w142,w0,w20,w1,w2,w55],[w142,w0,w35,w1,w2,w4],[w279,w0,w1,w2,w4,w55],[w143,w0,w1,w2,w4,w98],[w280,w1,w2,w4,w55],[w201,w0,w35,w1,w2,w4],[w201,w1,w12,w2,w4,w55],[w281,w0,w1,w2,w4,w55],[w282,w0,w1,w2,w4,w55],[w283,w0,w1,w2,w4,w55],[w284,w0,w1,w2,w4,w55],[w202,w0,w35,w1,w2,w4],[w202,w0,w1,w7,w2,w55],[w285,w0,w1,w2,w4,w55],[w286,w0,w1,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_17 : LevelN true s17_T 5 s17_d_5_17 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 36 [2157692550987510924,17343566217575602986,14551483730392959773,2775129079801212063,8451]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_18 : List (List Nat) := [[w287,w0,w1,w2,w4],[w262,w0,w1,w99,w2,w4],[w262,w0,w1,w2,w4,w102],[w288,w0,w1,w2,w4,w55],[w289,w0,w1,w218,w2,w4],[w289,w0,w1,w2,w4,w121],[w290,w0,w1,w2,w4,w55],[w291,w0,w1,w2,w4,w55],[w21,w0,w19,w35,w1,w4],[w21,w0,w265,w1,w4,w55],[w21,w0,w20,w35,w2,w4],[w21,w0,w35,w1,w7,w4],[w21,w0,w1,w99,w2,w4],[w21,w0,w1,w7,w98,w55],[w21,w0,w1,w2,w4,w180],[w21,w0,w1,w41,w4,w55],[w21,w0,w1,w41,w55],[w21,w19,w1,w12,w4,w55],[w21,w35,w1,w38,w2,w4],[w21,w35,w1,w12,w2,w4],[w21,w1,w148,w2,w4,w55],[w21,w1,w207,w2,w4,w55],[w21,w1,w12,w7,w4,w55],[w292,w0,w1,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_18 : LevelN true s17_T 5 s17_d_5_18 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 54 [10383890750283576166,14366366752162643103,10511185370784162548,17601416031998177892,5720730391378076701,2239447864086568435,6906821758984396281,853988141925600106,13708716455411064305,9459]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_19 : List (List Nat) := [[w149,w0,w35,w1,w2,w4],[w146,w0,w1,w2,w41,w55],[w86,w35,w1,w2,w4],[w86,w1,w2,w4,w98,w55],[w86,w1,w2,w4,w55,w236],[w293,w0,w1,w2,w4,w55],[w113,w0,w20,w35,w2,w4],[w113,w0,w1,w99,w2,w4],[w113,w0,w1,w218,w2,w4],[w113,w0,w1,w2,w41,w55],[w113,w0,w1,w2,w170,w4],[w113,w35,w1,w38,w2,w4],[w70,w35,w1,w2,w4],[w70,w35,w1,w2,w4,w55],[w70,w1,w2,w4,w55,w230],[w0,w294,w1,w2,w4,w55],[w0,w203,w35,w1,w2,w4],[w0,w295,w1,w2,w4,w55],[w0,w204,w35,w1,w2,w4],[w0,w296,w1,w2,w4,w55],[w0,w297,w1,w2,w4,w55],[w0,w298,w1,w2,w4,w55],[w0,w299,w1,w2,w4,w55],[w0,w300,w1,w218,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_19 : LevelN true s17_T 5 s17_d_5_19 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 38 [54234724747018719,13196073581764697902,11664239600841383716,13969896726479376293,7525449402491735829,1665]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_20 : List (List Nat) := [[w0,w300,w1,w2,w4,w121],[w0,w205,w35,w1,w2,w4],[w0,w205,w1,w7,w2,w55],[w0,w301,w1,w2,w4,w55],[w0,w264,w1,w99,w2,w4],[w0,w264,w1,w2,w4,w102],[w0,w302,w1,w2,w4,w55],[w0,w227,w1,w2,w58,w55],[w0,w95,w1,w7,w2,w4],[w0,w95,w1,w2,w4],[w0,w19,w303,w1,w4,w55],[w0,w19,w35,w12,w2,w4],[w0,w19,w1,w304,w2,w55],[w0,w19,w1,w30,w2,w55],[w0,w19,w1,w2,w75,w55],[w0,w19,w1,w2,w305,w55],[w0,w306,w1,w2,w4,w55],[w0,w307,w35,w1,w2,w4],[w0,w15,w35,w1,w2,w4],[w0,w15,w1,w99,w2,w4],[w0,w15,w1,w2,w4,w102],[w0,w152,w1,w2,w32,w55],[w0,w308,w35,w2,w4],[w0,w309,w1,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_20 : LevelN true s17_T 5 s17_d_5_20 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 32 [796564914999198211,7259525650988005563,1419481726816344566,948915042144735]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_21 : List (List Nat) := [[w0,w20,w35,w1,w2,w58],[w0,w20,w35,w83,w2,w4],[w0,w20,w35,w38,w2,w4],[w0,w20,w35,w12,w2,w4],[w0,w20,w35,w7,w2,w4],[w0,w20,w35,w2,w194,w4],[w0,w20,w35,w2,w245,w4],[w0,w20,w35,w2,w24,w4],[w0,w20,w35,w2,w243,w4],[w0,w20,w35,w2,w58],[w0,w20,w35,w2,w154],[w0,w20,w1,w30,w2,w55],[w0,w20,w1,w120,w4,w55],[w0,w20,w1,w73,w4,w55],[w0,w20,w1,w2,w32,w55],[w0,w20,w310,w2,w4,w55],[w0,w20,w148,w2,w4,w55],[w0,w20,w311,w2,w4,w55],[w0,w20,w275,w2,w4,w55],[w0,w20,w2,w17,w4,w55],[w0,w141,w35,w2,w4],[w0,w141,w12,w2,w4,w55],[w0,w312,w35,w2,w4],[w0,w312,w2,w243,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_21 : LevelN true s17_T 5 s17_d_5_21 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 98 [7286248829126390970,5899516825878893951,17893328310498880503,2160540072512713655,12875787869116215477,5436958229891101940,689932412158877177,1349109747940636958,14007635144287923727,147263163879202289,3521965240935645441,218576945363792128]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_22 : List (List Nat) := [[w0,w313,w35,w2,w4],[w0,w314,w35,w2,w4],[w0,w35,w1,w315,w2,w4],[w0,w35,w1,w192,w2,w4],[w0,w35,w1,w316,w2,w4],[w0,w35,w1,w317,w2,w4],[w0,w35,w1,w16,w2,w4],[w0,w35,w1,w318,w2,w4],[w0,w35,w1,w242,w2,w4],[w0,w35,w1,w206,w2,w4],[w0,w35,w1,w319,w2,w4],[w0,w35,w1,w116,w2,w4],[w0,w35,w1,w30,w2],[w0,w35,w1,w30,w2,w4],[w0,w35,w1,w30,w2,w55],[w0,w35,w1,w153,w2,w4],[w0,w35,w1,w50,w2,w4],[w0,w35,w1,w50,w4],[w0,w35,w1,w73,w2,w4],[w0,w35,w1,w73,w4],[w0,w35,w1,w73,w4,w55],[w0,w35,w1,w26,w2,w4],[w0,w35,w1,w51,w2,w4],[w0,w35,w1,w207,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_22 : LevelN true s17_T 5 s17_d_5_22 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 91 [3936999845151670752,3462005232055819768,12651138247489380790,17540788250789142435,3115944487577125856,11943376139124324049,6625271342718262092,3971600603103838687,15172376219591237452,11959257967604391735,845356772052074]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_23 : List (List Nat) := [[w0,w35,w1,w320,w2,w4],[w0,w35,w1,w7,w2,w58],[w0,w35,w1,w7,w2,w154],[w0,w35,w1,w7,w2,w98],[w0,w35,w1,w7,w24,w4],[w0,w35,w1,w208,w2,w4],[w0,w35,w1,w209,w2,w4],[w0,w35,w1,w31,w2,w4],[w0,w35,w1,w31,w4],[w0,w35,w1,w31,w4,w55],[w0,w35,w1,w321,w2,w4],[w0,w35,w1,w210,w2,w4],[w0,w35,w1,w2,w41],[w0,w35,w1,w2,w41,w4],[w0,w35,w1,w2,w32],[w0,w35,w1,w2,w32,w4],[w0,w35,w1,w2,w32,w55],[w0,w35,w1,w2,w130,w4],[w0,w35,w1,w2,w131,w4],[w0,w35,w1,w2,w211,w4],[w0,w35,w1,w2,w94,w4],[w0,w35,w1,w2,w74],[w0,w35,w1,w2,w74,w55],[w0,w35,w1,w2,w78]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_23 : LevelN true s17_T 5 s17_d_5_23 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 105 [13584859743572589162,13616758677670321934,1809879079887546108,13182515836146741686,11258954117126295449,17298061881072651049,24802722633683997,16105699332375900171,12339203680225699745,17512957412673475039,13343914170059415474,2158079761698459553,10207586537297973132,3317131760750356907,9]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_24 : List (List Nat) := [[w0,w35,w1,w2,w75],[w0,w35,w1,w2,w75,w55],[w0,w35,w191,w2,w4],[w0,w35,w191,w2,w4,w55],[w0,w35,w119,w2,w4],[w0,w35,w119,w2,w4,w55],[w0,w35,w60,w2,w4],[w0,w35,w60,w2,w4,w55],[w0,w1,w99,w7,w2,w4],[w0,w1,w99,w2,w129,w4],[w0,w1,w99,w2,w194,w4],[w0,w1,w322,w2,w4,w55],[w0,w1,w155,w2,w4,w55],[w0,w1,w57,w2,w4,w55],[w0,w1,w16,w218,w2,w4],[w0,w1,w16,w2,w4,w55],[w0,w1,w16,w2,w4,w121],[w0,w1,w16,w2,w58,w55],[w0,w1,w323,w2,w4,w55],[w0,w1,w218,w2,w4,w324],[w0,w1,w218,w2,w4,w58],[w0,w1,w325,w30,w2,w55],[w0,w1,w326,w2,w4,w55],[w0,w1,w327,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_24 : LevelN true s17_T 5 s17_d_5_24 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 66 [11321156194261443039,16105206749075580847,16082414265188282545,12816975209222341073,9309977330419031970,4746634988432437727,10804763267794242040,17920151720448566447,77725689373]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_25 : List (List Nat) := [[w0,w1,w328,w2,w4,w55],[w0,w1,w329,w30,w2,w55],[w0,w1,w30,w7,w2,w55],[w0,w1,w30,w197,w2,w55],[w0,w1,w30,w2,w330,w55],[w0,w1,w30,w2,w229,w55],[w0,w1,w30,w2,w244,w55],[w0,w1,w30,w2,w55,w331],[w0,w1,w30,w2,w55,w246],[w0,w1,w30,w2,w55,w236],[w0,w1,w148,w7,w2,w55],[w0,w1,w332,w2,w4,w55],[w0,w1,w221,w7,w2,w4],[w0,w1,w221,w2,w4,w244],[w0,w1,w73,w229,w4,w55],[w0,w1,w73,w4,w333,w55],[w0,w1,w73,w4,w244,w55],[w0,w1,w73,w4,w55,w334],[w0,w1,w73,w4,w55,w246],[w0,w1,w73,w4,w55,w236],[w0,w1,w335,w2,w4,w55],[w0,w1,w336,w2,w4,w55],[w0,w1,w337,w2,w4,w55],[w0,w1,w338,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_25 : LevelN true s17_T 5 s17_d_5_25 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 42 [14985197733381083825,17487902532055469556,16084432205305312797,12781939079691445569,13917114736679068097,4641]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_26 : List (List Nat) := [[w0,w1,w339,w2,w4,w55],[w0,w1,w26,w2,w4],[w0,w1,w340,w2,w4,w55],[w0,w1,w341,w2,w4,w55],[w0,w1,w342,w2,w4,w55],[w0,w1,w222,w7,w2,w4],[w0,w1,w222,w2,w4,w244],[w0,w1,w38,w2,w24,w4],[w0,w1,w12,w2,w41,w55],[w0,w1,w12,w2,w78,w55],[w0,w1,w7,w2,w101,w4],[w0,w1,w7,w2,w94,w4],[w0,w1,w7,w343,w4,w55],[w0,w1,w208,w4,w55,w246],[w0,w1,w31,w344,w4,w55],[w0,w1,w31,w243,w4,w55],[w0,w1,w31,w4,w55,w230],[w0,w1,w31,w4,w55,w62],[w0,w1,w31,w4,w55,w246],[w0,w1,w31,w4,w62],[w0,w1,w197,w2,w75,w55],[w0,w1,w2,w5,w4,w55],[w0,w1,w2,w41,w345,w55],[w0,w1,w2,w41,w4,w136]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_26 : LevelN true s17_T 5 s17_d_5_26 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 91 [13970071896822243106,17316867819893029537,17637065771743031095,2283961607418504989,16116740823636222497,2157909235627587137,18032373454191133783,14922675998946168585,8054439412557450093,4565338298102287139,5827507649583832943,4574748345648877044,17777539292767329503,26409301098]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_27 : List (List Nat) := [[w0,w1,w2,w41,w58,w55],[w0,w1,w2,w41,w98,w55],[w0,w1,w2,w41,w55,w346],[w0,w1,w2,w41,w55,w136],[w0,w1,w2,w41,w55,w236],[w0,w1,w2,w41,w136],[w0,w1,w2,w347,w4,w55],[w0,w1,w2,w348,w4,w55],[w0,w1,w2,w129,w4,w102],[w0,w1,w2,w349,w4,w55],[w0,w1,w2,w350,w32,w55],[w0,w1,w2,w32,w351,w55],[w0,w1,w2,w32,w229,w55],[w0,w1,w2,w32,w98,w55],[w0,w1,w2,w32,w55,w230],[w0,w1,w2,w32,w55,w352],[w0,w1,w2,w32,w55,w236],[w0,w1,w2,w353,w4,w55],[w0,w1,w2,w354,w4,w55],[w0,w1,w2,w130,w98,w55],[w0,w1,w2,w355,w4,w55],[w0,w1,w2,w18,w4,w96],[w0,w1,w2,w356,w4,w55],[w0,w1,w2,w194,w4,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_27 : LevelN true s17_T 5 s17_d_5_27 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 51 [17312542714070320815,4746627026956354077,99606090302420467,17611399008042426847,16074386624472522729,18267127309729528961,16096460962216782710,11592209510212434273,119]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_28 : List (List Nat) := [[w0,w1,w2,w211,w58,w55],[w0,w1,w2,w357,w4,w55],[w0,w1,w2,w358,w4,w55],[w0,w1,w2,w359,w4,w55],[w0,w1,w2,w94,w4],[w0,w1,w2,w17,w4,w96],[w0,w1,w2,w170,w4,w58],[w0,w1,w2,w24,w4,w154],[w0,w1,w2,w4,w324,w121],[w0,w1,w2,w74,w55,w230],[w0,w1,w2,w78,w55,w346],[w0,w1,w2,w75,w55,w246],[w87,w35,w1,w2,w4],[w87,w1,w2,w4,w98,w55],[w87,w1,w2,w4,w55,w236],[w20,w35,w83,w2,w4],[w20,w35,w38,w2,w4],[w20,w1,w120,w83,w4,w55],[w20,w1,w2,w18,w4,w55],[w35,w1,w50,w38,w2,w4],[w35,w1,w50,w38,w4],[w35,w1,w51,w38,w2,w4],[w35,w1,w83,w2,w4],[w35,w1,w38,w7,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_28 : LevelN true s17_T 5 s17_d_5_28 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 103 [10345013591500005697,1100600082542435832,2161660404352278415,12683324151994191751,1004348827857977521,17317168365044625481,9194413038939795608,16127655021054833846,5447097778747346321,2157835108096577355,16941968565988351808,5538053107918843724,16116445663236660044,17416442163574798865,17301472986609463581,7548559757963555028,3517457905402335]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_29 : List (List Nat) := [[w35,w1,w38,w2,w243,w4],[w35,w1,w38,w2,w4,w98],[w35,w1,w38,w2,w4,w244],[w35,w1,w7,w2,w18,w4],[w35,w1,w2,w18,w4],[w1,w60,w2,w4,w58,w55],[w1,w30,w2,w58,w55],[w1,w83,w7,w2,w4,w55],[w1,w83,w2,w245,w4,w55],[w1,w83,w2,w243,w4,w55],[w1,w83,w2,w4,w55,w246],[w1,w38,w2,w24,w4],[w1,w12,w209,w2,w4,w55],[w1,w7,w2,w18,w98,w55],[w1,w2,w32,w58,w55],[w1,w2,w56,w4,w55],[w1,w2,w76,w4,w55],[w1,w2,w18,w17,w4,w55],[w1,w2,w211,w360,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_29 : LevelN true s17_T 5 s17_d_5_29 := levelStep_fast (nl := 359) (nx := s17_x_4) (decHints s17_P 83 [2157447654533845215,2300246433634312002,134856591567112703,2157701090114084339,12821926120339141163,3151145292627304209,1017532367729701419,2161043783675093471,7397830513046707970,9651301804494209503,4268194316506545183,4380065058090245905,7727168854769377759,16869904859141365611,18416217750815]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 : List (List Nat) := (s17_d_5_0 ++ (s17_d_5_1 ++ (s17_d_5_2 ++ (s17_d_5_3 ++ (s17_d_5_4 ++ (s17_d_5_5 ++ (s17_d_5_6 ++ (s17_d_5_7 ++ (s17_d_5_8 ++ (s17_d_5_9 ++ (s17_d_5_10 ++ (s17_d_5_11 ++ (s17_d_5_12 ++ (s17_d_5_13 ++ (s17_d_5_14 ++ (s17_d_5_15 ++ (s17_d_5_16 ++ (s17_d_5_17 ++ (s17_d_5_18 ++ (s17_d_5_19 ++ (s17_d_5_20 ++ (s17_d_5_21 ++ (s17_d_5_22 ++ (s17_d_5_23 ++ (s17_d_5_24 ++ (s17_d_5_25 ++ (s17_d_5_26 ++ (s17_d_5_27 ++ (s17_d_5_28 ++ s17_d_5_29)))))))))))))))))))))))))))))
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append s17_l_5_0 (LevelN_append s17_l_5_1 (LevelN_append s17_l_5_2 (LevelN_append s17_l_5_3 (LevelN_append s17_l_5_4 (LevelN_append s17_l_5_5 (LevelN_append s17_l_5_6 (LevelN_append s17_l_5_7 (LevelN_append s17_l_5_8 (LevelN_append s17_l_5_9 (LevelN_append s17_l_5_10 (LevelN_append s17_l_5_11 (LevelN_append s17_l_5_12 (LevelN_append s17_l_5_13 (LevelN_append s17_l_5_14 (LevelN_append s17_l_5_15 (LevelN_append s17_l_5_16 (LevelN_append s17_l_5_17 (LevelN_append s17_l_5_18 (LevelN_append s17_l_5_19 (LevelN_append s17_l_5_20 (LevelN_append s17_l_5_21 (LevelN_append s17_l_5_22 (LevelN_append s17_l_5_23 (LevelN_append s17_l_5_24 (LevelN_append s17_l_5_25 (LevelN_append s17_l_5_26 (LevelN_append s17_l_5_27 (LevelN_append s17_l_5_28 s17_l_5_29)))))))))))))))))))))))))))))
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 715 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w65,w103,w0,w1,w2,w4,w55],[w65,w9,w0,w1,w2,w4,w55],[w65,w0,w19,w1,w2,w4,w55],[w65,w0,w35,w1,w2,w4],[w65,w0,w1,w2,w243,w4,w55],[w65,w1,w12,w2,w4,w55],[w65,w1,w2,w194,w4,w55],[w219,w39,w0,w1,w2,w4,w55],[w219,w8,w0,w1,w2,w4,w55],[w219,w9,w0,w1,w2,w4,w55],[w219,w10,w0,w1,w2,w55],[w219,w68,w0,w1,w2,w4,w55],[w219,w53,w0,w1,w2,w55],[w219,w21,w0,w1,w2,w4,w55],[w219,w0,w35,w1,w2,w4],[w219,w0,w1,w12,w2,w4,w55],[w219,w0,w1,w2,w194,w4,w55],[w219,w0,w1,w2,w243,w4,w55],[w90,w8,w0,w1,w2,w4,w55],[w90,w10,w0,w1,w2,w55],[w90,w254,w0,w1,w2,w4,w55],[w90,w53,w0,w1,w2,w55],[w90,w261,w0,w1,w2,w4,w55],[w90,w0,w35,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 715) (nx := s17_x_5) (decHints s17_P 319 [11814369051218641649,17514237478756544860,12185634971338011035,15721489675796819446,3310340037269123219,12339760173227678105,3311158586562812569,17401648170784604583,874246150538985776,15784595597885436129,3737742985193830591,1450075468557394451,5710937069985095921,17663513691377352534,5827034623551528403,14779721016131001843,1307503072483620179,4624621958772610509,9587595008236532565,17434969153447603697,470742716553359581,14506054206030528,17090582350987659993,2476364297114255355,2148428394723214303,15204081226225254879,13569434333434785999,17969607997797891119,1006413324196675547,17462955903717269398,5862612836367236637,13897920688589758289,16107119873460847356,11060648674330614608,17550644189492324635,13526973994977458733,15202040822248566960,8645055281522253103,9482425]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w90,w0,w1,w12,w2,w4,w55],[w39,w10,w0,w1,w2,w4,w55],[w39,w0,w19,w1,w4,w55],[w39,w0,w20,w1,w2,w4,w55],[w39,w0,w35,w1,w2,w4],[w39,w0,w1,w7,w4,w55],[w39,w0,w1,w2,w4,w98,w55],[w39,w1,w2,w4,w58,w55],[w6,w0,w1,w7,w2,w4,w55],[w6,w1,w7,w2,w4,w55],[w6,w1,w2,w4,w55],[w103,w8,w0,w1,w2,w4,w55],[w103,w9,w0,w1,w4,w55],[w103,w10,w0,w1,w2,w4,w55],[w103,w53,w0,w1,w2,w4,w55],[w103,w21,w0,w1,w4,w55],[w103,w113,w0,w1,w2,w4,w55],[w103,w0,w35,w1,w2,w4],[w103,w0,w1,w12,w2,w4,w55],[w103,w0,w1,w2,w4,w58,w55],[w103,w0,w1,w2,w4,w98,w55],[w97,w0,w1,w7,w2,w4,w55],[w97,w0,w1,w2,w4,w55],[w45,w0,w1,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 715) (nx := s17_x_5) (decHints s17_P 458 [15937660899329700641,17425265334888515579,17587185594200559133,8428469450897362764,14064497605955890676,2663534759972762689,16091388625121067231,12920617665469423986,17513098224421697184,16190830845302610733,3039349965347544977,837863845831746271,2661828361563646287,5134298390706999051,12833273513494700767,15560305304699419432,4955100819557446991,6863324100761280364,6121522050169308127,1739479626067952175,16078153301492818209,10733141480868868659,4824048677939492879,17385377944951066402,17356689309197629380,17838629972865919221,17928686148536217357,17833604608072953656,4356897825162448792,13040132981598970231,17766593937286315068,15815999385471946632,4379455735765630391,4274442896878961119,17529628509752776948,3766631361010736669,11664178028033990430,3310960396604190558,13327365355611497648,1028865867407707983,3766351457943167711,18397024555873191363,2396551477766184802,4463542244648083281,29421089389674609,11736099884866535475,3314849638740733424,17929638338758708019,5129504266035088941,17448140322957836528,17875876865880334125,788938415909724973,1088177524212839439,8579956583295022973,605175874278675525,8993667554384410248,3234761147593723399,3710744675278700382,4255727869830046175,13257875276529148383]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w110,w8,w0,w1,w2,w4,w55],[w110,w10,w0,w1,w2,w4,w55],[w110,w254,w0,w1,w2,w4,w55],[w110,w53,w0,w1,w2,w4,w55],[w110,w261,w0,w1,w2,w4,w55],[w110,w21,w0,w1,w4,w55],[w110,w113,w0,w1,w2,w4,w55],[w110,w0,w20,w1,w2,w4,w55],[w110,w0,w35,w1,w2,w4],[w110,w0,w1,w12,w2,w4,w55],[w67,w0,w1,w4,w55],[w47,w0,w1,w7,w2,w4],[w47,w0,w1,w2,w4],[w8,w254,w1,w2,w4,w55],[w8,w68,w1,w2,w4,w55],[w8,w0,w19,w1,w2,w4,w55],[w8,w0,w20,w1,w2,w4,w55],[w8,w0,w35,w1,w2,w4],[w8,w0,w1,w7,w2,w4,w55],[w8,w0,w1,w2,w4,w244,w55],[w8,w1,w2,w4,w58,w55],[w91,w0,w35,w1,w2,w4],[w91,w35,w1,w2,w4],[w82,w0,w20,w1,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 715) (nx := s17_x_5) (decHints s17_P 423 [1126732314801872369,17524717940575663605,11093790273568516893,6864131116038300127,17307860324789129510,4777989437624545589,6144119660609724226,6860669840384847341,2158369990493081076,8277462918689516994,11681761848154955522,2895241305505446047,2160514925329581579,13046659040642457491,12834687877310705850,17857580810692529675,4747445998841405269,2160938230564381374,2159228635472584643,8913559205595702707,17809764068732559224,4746518158653749100,9124023426104811387,3312087975591377934,9520045845710759493,17866896584223088496,8970116984686714873,8631047659369656432,17455409065980010876,16231555880649419578,1162228809869434353,3310462054528921265,5585921461683438477,16586183401702277648,878256556283600940,10607246917470577420,9430405875672785631,18099865348889452023,3310481829751555613,14042148167746941199,4746683051566215471,18357480308540104536,2168116061286883253,16954628807223140331,12781742554314039072,1234608750097473022,795914698416875954,7666959312511795935,11578299302529167839,11849498008878032303,2160146584290550239,12565569654201644630,16117364779549581216,6803169293029581681,2157301315907558896,2159020681867681718,17689971239870914422,9358231960701530653,896743451468619521]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w82,w20,w1,w2,w4,w55],[w82,w1,w2,w4,w55],[w361,w0,w19,w1,w2,w4,w55],[w11,w0,w1,w2,w4,w55],[w9,w254,w0,w1,w2,w4,w55],[w9,w53,w0,w1,w2,w4,w55],[w9,w261,w0,w1,w2,w4,w55],[w9,w289,w0,w1,w2,w4,w55],[w9,w113,w0,w1,w2,w4,w55],[w9,w0,w300,w1,w2,w4,w55],[w9,w0,w19,w1,w4,w55],[w9,w0,w20,w1,w2,w4,w55],[w9,w0,w35,w1,w2,w4],[w9,w0,w1,w16,w2,w4,w55],[w9,w0,w1,w218,w2,w4],[w9,w0,w1,w2,w4,w324,w55],[w9,w0,w1,w2,w4,w58,w55],[w123,w0,w35,w1,w2,w4],[w13,w0,w20,w1,w2,w4,w55],[w13,w0,w1,w2,w4,w55],[w217,w0,w1,w2,w4,w55],[w10,w254,w0,w1,w2,w4,w55],[w10,w68,w0,w1,w2,w4,w55],[w10,w53,w0,w1,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 715) (nx := s17_x_5) (decHints s17_P 313 [8205548754078630367,680570224866430478,2157752997181551071,324785839506784471,17340861810785939935,16944826518570272797,5473423717052833771,11902437885908871936,1238738599606178527,3524126817255649507,9358215958518248294,13979981737498959661,1300370699150437885,16077589943759532483,17375928797304535362,5207318105702773805,17306418840383800116,3581461344109584368,3311151783081737274,2158145741095296792,6046115419358735576,3311160772846083891,8325678946384212900,8278631161705213427,12889074800826441555,12889058302652010798,1953335731764011517,11277540573293600954,7353088193338027513,10511147671720419072,8205480584400739827,2456592510212763769,7688452997956060241,17327197005887174280,3425301932143520029,4765127334898556799,1045792456917201937,3766329660787533411,17445289027456544243,16005213766746849581,18285372196952252895,477908957217886253]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4 : List (List Nat) := [[w10,w261,w0,w1,w2,w4,w55],[w10,w262,w0,w1,w2,w4,w55],[w10,w21,w0,w1,w2,w4,w55],[w10,w113,w0,w1,w2,w4,w55],[w10,w0,w264,w1,w2,w4,w55],[w10,w0,w19,w1,w2,w4,w55],[w10,w0,w15,w1,w2,w4,w55],[w10,w0,w20,w1,w2,w4,w55],[w10,w0,w20,w1,w2,w55],[w10,w0,w35,w1,w2,w4],[w10,w0,w35,w2,w4],[w10,w0,w1,w99,w2,w4],[w10,w0,w1,w7,w2,w4,w55],[w10,w0,w1,w7,w2,w55],[w10,w0,w1,w2,w129,w4,w55],[w10,w0,w1,w2,w194,w4,w55],[w220,w0,w35,w1,w2,w4],[w105,w0,w1,w2,w4,w55],[w115,w0,w1,w2,w4,w55],[w14,w0,w19,w1,w2,w4,w55],[w14,w0,w1,w2,w4,w55],[w254,w0,w35,w1,w2,w4],[w254,w0,w1,w7,w2,w4,w55],[w254,w0,w1,w2,w243,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelN true s17_T 6 s17_d_6_4 := levelStep_fast (nl := 715) (nx := s17_x_5) (decHints s17_P 415 [3542259086275789535,1847003342991856351,3312880495292269279,17843788918967628658,17712975239746402845,1312710411827782445,12817231542662389547,3786107818410454512,2158647345501515251,12402333022038384443,6139173403570631135,3860111569543443800,940471882285815280,2157291647651590371,16083350555562467212,17527533904648974753,7491652078959943578,12817132517942042099,17562664101600828926,16126031913380952861,2158739209418832049,5749722315858365302,7646542172221218288,14634761435468652491,11068473471756368793,17578725770222499711,5417253690910425389,3330337926514290163,18138044382677280249,17938761991168408365,4276803224250031605,873117846952957243,13970067069881933636,6637726373628557563,11177366685304722160,16101563423536823484,2161061376618789874,6534454907254202202,3311305874864218898,1992082101858590555,9778294698676754971,16628747710915969503,2161378034813855666,2458613536146305244,3914487985936282145,2158084396662796520,1525908779081785117,7137786915909943586,5556867796986844230,3770991877670913075,10317216741039597380,7149315009055420416,10399987948506187400,17356936945489686000,14928854533788456989,17365056440723928178,265323565]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5 : List (List Nat) := [[w254,w0,w1,w2,w4,w98,w55],[w254,w0,w1,w2,w4,w244,w55],[w259,w0,w1,w2,w4,w55],[w260,w0,w1,w2,w4,w55],[w68,w113,w1,w2,w4,w55],[w68,w0,w20,w1,w2,w4,w55],[w68,w0,w35,w1,w2,w4],[w68,w0,w1,w2,w4,w98,w55],[w200,w0,w1,w2,w4,w55],[w53,w21,w1,w2,w4,w55],[w53,w0,w19,w1,w2,w4,w55],[w53,w0,w20,w1,w2,w4,w55],[w53,w0,w20,w1,w2,w55],[w53,w0,w35,w1,w2,w4],[w53,w0,w1,w7,w2,w4,w55],[w53,w0,w1,w7,w2,w55],[w53,w0,w1,w2,w243,w4,w55],[w69,w1,w2,w4,w55],[w142,w0,w1,w2,w4,w55],[w143,w0,w1,w2,w4],[w201,w0,w1,w2,w4,w55],[w202,w0,w1,w2,w4,w55],[w261,w0,w35,w1,w2,w4],[w261,w0,w1,w7,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelN true s17_T 6 s17_d_6_5 := levelStep_fast (nl := 715) (nx := s17_x_5) (decHints s17_P 444 [1526142218275799775,9827510964016374049,16213240314401398294,7351636968700265508,11664049742095484936,16079276956376440835,2728022347751887345,14852293988700111583,3676656211336760075,16076500666894367392,16072116418928293985,18222091149553810401,16078207108819077661,2382460767079366369,17578076140923806276,17452538252649953040,1518291495455748653,17866307439963528990,11465593789078429635,17500104376420331999,2159179013404367917,5845732986785441215,3595611867054022133,16098944985288880817,10511330190696822769,16077278171506875894,3312003304002113759,17343557535332178856,2159865107170603821,17428750085991832463,2160283002191420924,8363767833037037418,14131730229817892626,12772561743552311525,10104767982037349443,14969716618932449759,1005809395172388348,1743701352183357349,16347064090140618226,207042634888584781,15122966542563683832,4756698537140780615,18159321913372315940,7053049363337240561,16103149738279493422,11664058064919004720,2167974006944227191,9660834682414113858,1359813369503342440,1676590671254853361,7886134931336104033,16170322018224837343,1359815512705401008,17404756634612506631,13624093857140527165,0]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6 : List (List Nat) := [[w261,w0,w1,w2,w243,w4,w55],[w261,w0,w1,w2,w4,w98,w55],[w261,w0,w1,w2,w4,w244,w55],[w261,w1,w12,w2,w4,w55],[w263,w0,w1,w2,w4,w55],[w362,w0,w1,w2,w4,w55],[w21,w0,w19,w1,w4,w55],[w21,w0,w20,w1,w2,w4,w55],[w21,w0,w35,w1,w2,w4],[w21,w0,w1,w7,w4,w55],[w21,w0,w1,w2,w4,w98,w55],[w21,w1,w12,w2,w4,w55],[w149,w0,w1,w2,w4,w55],[w86,w1,w2,w4,w55],[w113,w0,w19,w1,w2,w4,w55],[w113,w0,w20,w1,w2,w4,w55],[w113,w0,w35,w1,w2,w4],[w113,w0,w1,w7,w2,w4,w55],[w113,w0,w1,w2,w243,w4,w55],[w70,w1,w2,w4,w55],[w0,w203,w1,w2,w4,w55],[w0,w204,w1,w2,w4,w55],[w0,w205,w1,w2,w4,w55],[w0,w227,w1,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelN true s17_T 6 s17_d_6_6 := levelStep_fast (nl := 715) (nx := s17_x_5) (decHints s17_P 478 [13621439300117009119,16078168573011161409,1013344765839609874,1676590447919751731,766138611959095637,6125251812854456848,8134066241504744159,1041236562972786695,2157718778989717362,14055161789536486511,13631817467175314143,3224627863562149633,13052240168241459488,12453261150151925936,3312848444350203498,13451727481080045520,5520176807258267824,17663926304579444556,5927939932975774237,10021404108526023250,18010421830326364018,9653504142608936733,13900153696546071263,999849631759474164,16088971327651644127,13916037164247398690,16116408493247697088,3311342965985508898,1005814627766952451,2320322624171859745,18126832535011935250,2159197973588554541,7146632196421313011,1080955367349427696,1194570124045444108,3310728543634838239,17769395630295396439,17343566687863716141,16116944002967289629,10605407325698763745,15614300653064689583,16078236726895704565,16077377763179617586,15623342111949975618,2386439291712380403,9665310019749424673,2455050558873198440,16092894330679862191,3310275911114779105,16290100902746529620,470734081851741456,3446430124730494448,17388242129720053760,16072907797773100333,8451288996472033]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_7 : List (List Nat) := [[w0,w19,w35,w1,w2,w4],[w0,w19,w1,w363,w2,w4,w55],[w0,w19,w1,w12,w2,w4,w55],[w0,w19,w1,w2,w4,w58,w55],[w0,w19,w1,w2,w4,w364,w55],[w0,w19,w1,w2,w4,w98,w55],[w0,w19,w1,w243,w4,w55],[w0,w265,w1,w2,w4,w55],[w0,w15,w1,w2,w4,w55],[w0,w308,w1,w2,w4,w55],[w0,w365,w1,w2,w4,w55],[w0,w20,w35,w1,w2,w4],[w0,w20,w35,w2,w4],[w0,w20,w1,w83,w2,w4,w55],[w0,w20,w1,w12,w2,w4,w55],[w0,w20,w1,w7,w2,w4,w55],[w0,w20,w1,w2,w194,w4,w55],[w0,w20,w1,w2,w245,w4,w55],[w0,w20,w1,w2,w243,w4,w55],[w0,w20,w1,w2,w58,w55],[w0,w20,w1,w2,w98,w55],[w0,w141,w1,w2,w4,w55],[w0,w312,w1,w2,w4,w55],[w0,w313,w1,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_7 : LevelN true s17_T 6 s17_d_6_7 := levelStep_fast (nl := 715) (nx := s17_x_5) (decHints s17_P 443 [3310256974106501552,649415575887564594,12610924150870237663,16123500133688111736,17376242267360983425,7934764369195491122,6781846015208019783,3594399443828458704,16447759306819126068,308083591389074804,4958307136661795295,9828228635871622229,1702214560820097846,9726963709640844382,1301541816469832808,7985409170538054882,1314470665251997320,17753998000998440714,9830498027631931418,16155407049982414342,3500396550687174130,1431940369650940335,3310160508854148602,7052538189182132054,17532379406320983819,11268815066710920733,578713510398063071,17991732205865807344,2962788726405626773,2161378034930868112,2157375926590169052,3311380336255087128,7502419396884930550,240554483295609567,1431907315742924588,8277541847409603837,2317966236356632326,12843694815878651378,4465709217378173407,7124634266016800706,3107327470814178315,3310397700925732015,17534146252861726501,16124626026018846253,5959670047051739216,6043019213282598661,8277370928848000307,6157625025200256264,16144937880775885028,1165887018743836144,16098264555409655614,1155581081506089586,8378681162584821986,8277335006956114197,11]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_8 : List (List Nat) := [[w0,w314,w1,w2,w4,w55],[w0,w35,w1,w38,w2,w4],[w0,w35,w1,w12,w2,w4],[w0,w35,w1,w7,w2,w4],[w0,w35,w1,w2,w194,w4],[w0,w35,w1,w2,w24,w4],[w0,w35,w1,w2,w243,w4],[w0,w35,w1,w2,w4,w58],[w0,w35,w1,w2,w4,w154],[w0,w35,w1,w2,w4,w98],[w0,w35,w1,w2,w4,w244],[w0,w1,w191,w2,w4,w55],[w0,w1,w119,w2,w4,w55],[w0,w1,w99,w2,w4],[w0,w1,w60,w2,w4,w55],[w0,w1,w16,w2,w4,w55],[w0,w1,w310,w2,w4,w55],[w0,w1,w218,w2,w4],[w0,w1,w206,w2,w4,w55],[w0,w1,w366,w2,w4,w55],[w0,w1,w30,w2,w4,w55],[w0,w1,w30,w2,w55],[w0,w1,w148,w2,w4,w55],[w0,w1,w221,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_8 : LevelN true s17_T 6 s17_d_6_8 := levelStep_fast (nl := 715) (nx := s17_x_5) (decHints s17_P 753 [4929337256971608353,17772998586047332437,7354186734940616477,3665678879508210399,3313066879868465598,12817057819878721070,12735197743676256696,13371630255572906161,16082369915471655105,140469379076832802,7124472865083294195,12915904679261369142,4464073460728145392,17736265067514683170,3310627927782748733,12682945006025125730,16099856259508825019,3313666222249176835,13969982623021391737,17767509178600063759,11068473471756368669,839269436268023307,6575813179392858894,3310993512159207606,5345192974629330822,16302456904350742795,12747064231383317094,4050988286059940704,10583290740630774495,4463270689132900535,14122192440109686578,4279227916714486842,8205306978636062512,16837075659386646964,15122921959234441648,10419577113655258611,16072535601248432863,13516111286674363538,11125748992765922192,7574599460769849785,4051155612655810825,853764153329711033,11921555164226805945,16398586147343506227,3740571514742634417,13431737352361816075,16071969429460823536,15122912411414558722,806210797365299606,1205027410319561183,16134759138149856094,7364830506660347298,5913815519570855992,18027329534473622389,9477371679437244211,16100982134772281448,11758333348689540530,218009414836346777,17983914409451520771,4831825992563876249,1022795261961696014,7148716409281979428,18208861576799748998,17402717321411502125,2411511051078354881,2179991977061377057,7531010762548622047,17801334535930196036,207055630402302765,7134549548093302883,3621531684197939038,16092893162368413171,8134083746149722753,3698911244787650787,16081825065322690662,5828100187757813729,3311223195539731026,17764555482723413896,18027904883522231341,15051002452971064365,17428752545016135185,16086082981216591376,3312822896008575058,17348674168193020792,16106312606534302765,9808266316814873794,2159264623804990175,12839519404385444356,3767012819638104622,17764510741728284947,10238439096089304109,16586810411134248582,6849113921815326197,7]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_9 : List (List Nat) := [[w0,w1,w73,w2,w4,w55],[w0,w1,w73,w4,w55],[w0,w1,w311,w2,w4,w55],[w0,w1,w207,w2,w4,w55],[w0,w1,w275,w2,w4,w55],[w0,w1,w222,w2,w4],[w0,w1,w12,w7,w2,w4,w55],[w0,w1,w12,w2,w4,w244,w55],[w0,w1,w7,w2,w18,w4,w55],[w0,w1,w7,w2,w17,w4,w55],[w0,w1,w7,w2,w58,w55],[w0,w1,w7,w2,w98,w55],[w0,w1,w208,w2,w4,w55],[w0,w1,w209,w2,w4,w55],[w0,w1,w31,w2,w4,w55],[w0,w1,w31,w4,w55],[w0,w1,w210,w2,w4,w55],[w0,w1,w2,w41,w4,w55],[w0,w1,w2,w41,w55],[w0,w1,w2,w32,w4,w55],[w0,w1,w2,w32,w55],[w0,w1,w2,w130,w4,w55],[w0,w1,w2,w194,w4,w98,w55],[w0,w1,w2,w211,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_9 : LevelN true s17_T 6 s17_d_6_9 := levelStep_fast (nl := 715) (nx := s17_x_5) (decHints s17_P 630 [3976457555368878369,2158727400806777567,12247324979290998373,9070834718414286327,17530247286724195059,861154268032268333,16101866062879055731,16077056785036309714,3707410394755036882,16079033890759799519,2407318614042827474,18090432156058759438,8389969908144886098,17428734941631489860,5120088593851621297,16314434263361868340,217024381390873189,2174659052290597635,8336500318912772735,16347850406260514290,15194901000129399728,17429738854391406403,1419673537215788981,16088341269569864671,16070464009800053811,13106283353938456595,1697597235843167163,14926387071276486203,5827456904536907614,16079273392194057554,10155674193753296977,6611288330329400031,4746606360361603807,2401900790129155927,4631741307908585249,6266920368433132807,6153730084567340117,1661299551479849695,11037745457931360046,2690487791053250079,17815720129390076383,18078257539290649154,1243596302947579848,3312149407399315300,3899538805943564254,3312219564535902946,16125470457737236382,16076714254621604754,16348011869193001425,1302074491572182910,16802350643665842034,17678467351798175599,16123781608625185325,361824000275641330,16071708774926447327,17359176638155081104,35887157325766941,3311284072289807856,17434242587131241650,920408738541723452,16071850656014467556,17320351899424133010,17328177879139184429,4464127027797115177,16075367916673032467,3039353337552826371,7531726248482063039,17343607563295388383,5625334442723041763,1008510406272872932,11736163123152936813,16098413683546275313,2323292202364455633,1018132658701334591,17510842391528104177,16089723147982430269,17764556638016063888,4463720960145842237,14921080040951390112,6004990312902947346,6794402277075316963,26758]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_10 : List (List Nat) := [[w0,w1,w2,w17,w4,w55],[w0,w1,w2,w170,w4],[w0,w1,w2,w243,w4,w58,w55],[w0,w1,w2,w4,w180],[w0,w1,w2,w74,w55],[w0,w1,w2,w78,w55],[w0,w1,w2,w75,w55],[w87,w1,w2,w4,w55],[w20,w1,w83,w2,w4,w55],[w35,w1,w38,w2,w4],[w1,w83,w2,w4,w55],[w1,w7,w2,w18,w4,w55],[w1,w2,w18,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_10 : LevelN true s17_T 6 s17_d_6_10 := levelStep_fast (nl := 715) (nx := s17_x_5) (decHints s17_P 332 [1024132267615133985,7531010762816636229,18244890362015646512,7053886258996515133,2442743489801651816,4464668385752264177,3675534404802061024,16095014062858055152,4490936560109117153,1289470274121000582,3312858080077800670,2159598715454873482,5633422721991070909,5854099103665095343,766420085838331933,16001823144001736176,3310679253652689631,1008684130006917066,7007037945129358313,71531912390112703,558973054556766692,17320352302649250783,1261534690712457533,2157427759753870832,726169285142175916,14295184704121421296,7936432599535056480,2584801555442090062,4466185304226782979,4465813671387197506,2440768417885839329,17419007581484872112,3593622866859336253,12749955262139342377,17294143484944572175,18428652863463759955,18424238650469249225,17805531105415146253,2261438114392113981,5906319965145730677,8182897652220261663,2840482134667785743,2158929980607946526,2442392948444569548,16315264605233788734,1705694555230709]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := (s17_d_6_0 ++ (s17_d_6_1 ++ (s17_d_6_2 ++ (s17_d_6_3 ++ (s17_d_6_4 ++ (s17_d_6_5 ++ (s17_d_6_6 ++ (s17_d_6_7 ++ (s17_d_6_8 ++ (s17_d_6_9 ++ s17_d_6_10))))))))))
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append s17_l_6_0 (LevelN_append s17_l_6_1 (LevelN_append s17_l_6_2 (LevelN_append s17_l_6_3 (LevelN_append s17_l_6_4 (LevelN_append s17_l_6_5 (LevelN_append s17_l_6_6 (LevelN_append s17_l_6_7 (LevelN_append s17_l_6_8 (LevelN_append s17_l_6_9 s17_l_6_10))))))))))
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 253 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := [[w65,w0,w1,w2,w4,w55],[w219,w0,w1,w2,w4,w55],[w90,w0,w1,w2,w4,w55],[w39,w0,w1,w2,w4,w55],[w103,w0,w1,w2,w4,w55],[w110,w0,w1,w2,w4,w55],[w8,w0,w1,w2,w4,w55],[w9,w0,w1,w2,w4,w55],[w10,w0,w1,w2,w4,w55],[w254,w0,w1,w2,w4,w55],[w68,w0,w1,w2,w4,w55],[w53,w0,w1,w2,w4,w55],[w261,w0,w1,w2,w4,w55],[w21,w0,w1,w2,w4,w55],[w113,w0,w1,w2,w4,w55],[w0,w19,w1,w2,w4,w55],[w0,w20,w1,w2,w4,w55],[w0,w35,w1,w2,w4],[w0,w1,w12,w2,w4,w55],[w0,w1,w7,w2,w4,w55],[w0,w1,w2,w194,w4,w55],[w0,w1,w2,w243,w4,w55],[w0,w1,w2,w4,w58,w55],[w0,w1,w2,w4,w98,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 253) (nx := s17_x_6) (decHints s17_P 1557 [16254086925545501665,1013891579786617152,7057951716118239256,15909545748847482593,17514271295560162897,1094655837044977658,6130847308895877875,16569901868268971308,2233801937653171587,1221290795330377465,17502655040849829328,136530550743565810,5859836573785316829,13067231560717737742,4583931619800583755,3426445843844290512,15203043133802967533,5139139704046942751,1015898025837585735,2256830431051715487,9286832678161735454,5625909702968828289,8210694425545064948,17874647270704937759,5503168132540030917,1496875196642778910,12173586189808169540,2179849831477169476,7243055818887527951,16458110192452177392,17301700323238180593,13764374794474884928,4679245033101344514,2599707348460133952,17358195804969636900,5208428687340642589,10439210857756429814,1005803821366669133,17678386786476560361,4486118557699346326,2513383591389371973,5900229112380866785,2161501180513051103,4746619288390066436,17373883706254507538,8015685018140729607,10660054609260101429,17861117684884830643,12690864447027158918,4549528697987791289,13809148397395960859,12442429589559399260,18172551625286910856,9167067439869932327,1029871991553520085,15274736505619172895,12413969269333347011,2071901170574496542,1005486839290605797,3660933675242086173,7858209295425845174,17352237368098142710,213176061427130116,18194318465785863803,8875741326477420003,9212103913052517327,8886419798385292638,3390687212556324389,2886281103333985832,2387334348897588776,1724954455421559073,18230629499273237744,15049074970758943472,2158317204247941087,2670107782114501347,2456194799278739214,3670786717403760369,17820590099375661586,2271219042712297364,5136152905923891697,16346642913242754887,4675471921563049459,2893578294968643810,2383003592124666390,13809440598846951698,17370196214205623281,18329611847969169154,10439217858703757285,14260083482819356158,5976524374291964253,9331706268745814241,17327864403073110369,11461081591591006247,18004353023592152320,854505303667964173,1251139647071712225,2167903636453395986,2256041407256035720,11022311685056500782,17951318405595688772,3430506172136697612,12030368323342951166,13384187794402108151,17357282110857143033,1301849190137127202,5842065291493251086,17545873504668808673,15408837246148629765,17671937784557852149,6185084947466640853,716115332286959383,10339173224020381039,348132667164712187,6831840752195956964,6955669330657955671,17301124071234480628,8391455481729183927,152542945999651956,3102405519033638386,17770924873797831665,5698165280365932651,14927450766677706231,16110202761322966022,18194502875638416417,2157330326536354787,17358405811775336530,25318199223271367,3172292622470529068,16123482559727599660,17356705559131059297,17510522244806161913,3276921987355451221,7491178457394481103,16097553436911241718,17987194343929410704,2279653051284508448,17378864421833624570,2390020597789889268,10439115920962096146,3701690820885651253,3287403556224830476,7214187034406941726,2893635188261277922,286613956249921666,18347575881425274687,2157985212161667046,8013857620649697126,17809190349409579636,13010680476973528520,5899649669892370923,4934326133091941371,13726927640709113335,7425944188387804667,16099084144189422523,13494833166062733216,3323960063778970549,2442113324198859297,3400813648584519631,4752810306979174139,2730322790464549919,2893015362946224607,18207844335243424296,4702392627898561400,17278710473062078706,5917154506050805569,4899067805141055187,3095695075804557214,1306359435744527492,1518033303194640511,16085448085163028001,2442466253728118416,11523287094326338015,16095495541888066039,2674559882553613633,2243354118522553058,9404186854248540914,12897833609112112930,2672082717005640255,2158687393146674701,952967675820369266,6003825168527348493,5401626101020888660,1434998149]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w0,w1,w2,w4,w244,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 253) (nx := s17_x_6) (decHints s17_P 52 [16457559793278516303,2599743467845590609,4748234650602658036,3437919212948627935,16520784828411327994,18392565313]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7 : List (List Nat) := (s17_d_7_0 ++ s17_d_7_1)
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append s17_l_7_0 s17_l_7_1)
def s17_x_7 := toC16 s17_d_7
theorem s17_n_7 : 25 = s17_d_7.length := rfl
def s17_d_8 : List (List Nat) := [[w0,w1,w2,w4,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 25) (nx := s17_x_7) (decHints s17_P 32 [15265267512065380623,16753950032537842418,17397249204372178673,13903149081666985377,103951354622015]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def stop_T : Nat := 3734023677278267904
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,34,38),(3,1,9),(4,0,16),(5,6,38)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,9,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,9,[0,1,3,4,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[2,3,4,3,2]],[9,11,13,15,16,20,24,25,28,29,38,39,41,43,45,46,47,48,52,54,55,56,57,60,61],[0,1,2,3,4,5,6,7,8,10,12,14,17,18,19,21,22,23,26,27,30,31,32,33,34,35,36,37,40,42,44,49,50,51,53,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 549755813887 25 39 (ofL [549755813889,144115188076118016,68719476736,18014398509514752,8589934592,2251799813689344,1073741824,281474976711168,134217728,35184372088896,16777216,4398046511112,2097152,549755813889,144115188076118016,68719476736]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_0 : List (List Nat) := []
theorem stop_l_0 : LevelN true stop_T 0 stop_d_0 := LevelN_nil true stop_T 0
def stop_d_1 : List (List Nat) := []
theorem stop_l_1 : LevelN true stop_T 1 stop_d_1 := LevelN_nil true stop_T 1
def stop_d_2 : List (List Nat) := []
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := LevelN_nil true stop_T 2
def stop_d_3 : List (List Nat) := []
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := LevelN_nil true stop_T 3
def stop_d_4 : List (List Nat) := []
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := LevelN_nil true stop_T 4
def stop_d_5 : List (List Nat) := []
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := LevelN_nil true stop_T 5
def stop_d_6 : List (List Nat) := []
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := LevelN_nil true stop_T 6
def stop_d_7 : List (List Nat) := []
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := LevelN_nil true stop_T 7
def stop_d_8 : List (List Nat) := []
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := LevelN_nil true stop_T 8
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 0 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w0,w1,w2,w4,w55,w367]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 0) (nx := stop_x_8) (decHints stop_P 1 [13566]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 3734023677278267904
def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 16) (p1 := 17) (p2 := 25) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130846__k12

theorem PEqualNP.Outside.V_meta_130846__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3734023677278267904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3734023677278267904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130846__k12.upper, PEqualNP.Outside.V_meta_130846__k12.lower⟩
