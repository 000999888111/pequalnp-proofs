import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_126845__k12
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
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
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
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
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
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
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
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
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
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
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
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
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
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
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
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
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
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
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
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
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
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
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
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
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
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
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
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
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
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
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
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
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
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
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
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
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
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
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
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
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
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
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
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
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
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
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
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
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
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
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
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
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
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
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
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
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
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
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
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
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
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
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
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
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
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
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
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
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
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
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
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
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
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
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
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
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
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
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
              | nil => intro _; exact List.nodup_nil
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
      · simp only [hkwu, ite_true] at hi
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
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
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
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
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
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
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
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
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
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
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
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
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
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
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
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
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
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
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
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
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
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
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
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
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
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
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
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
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
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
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
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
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
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 17216961135462248174
def w5 : Nat := 1080880403494997760
def w6 : Nat := 9838263505978427528
def w7 : Nat := 18442521884633399280
def w8 : Nat := 5787213827046133840
def w9 : Nat := 17361376567555522560
def w10 : Nat := 18082139425079339520
def w11 : Nat := 12250066897999035120
def w12 : Nat := 264913582878960
def w13 : Nat := 67555025218437360
def w14 : Nat := 3674993371882992384
def w15 : Nat := 18446462603027742720
def w16 : Nat := 2459565876494606882
def w17 : Nat := 18394107449893519172
def w18 : Nat := 13474975696904305408
def w19 : Nat := 18085043209519168250
def w20 : Nat := 15914838024376868060
def w21 : Nat := 10127624197330734220
def w22 : Nat := 18397485201154441040
def w23 : Nat := 12610271374108307200
def w24 : Nat := 18082228416801733360
def w25 : Nat := 5832250510525092080
def w26 : Nat := 12249977906276641280
def w27 : Nat := 14766965554206919918
def w28 : Nat := 14719114078010526788
def w29 : Nat := 15982393049595305420
def w30 : Nat := 9857404096456984780
def w31 : Nat := 12153149036796881064
def w32 : Nat := 6076574518398440532
def w33 : Nat := 18378344610675883788
def w34 : Nat := 17510262536618963712
def w35 : Nat := 14699973487531969536
def w36 : Nat := 12288259087233755784
def w37 : Nat := 6144129543616877892
def w38 : Nat := 12320347724212513530
def w39 : Nat := 12252792698994076170
def w40 : Nat := 14770906264011328764
def w41 : Nat := 14703351238792891404
def w42 : Nat := 4919131752989213764
def w43 : Nat := 11574427654092267680
def w44 : Nat := 723401728380766730
def w45 : Nat := 18422818335611355050
def w46 : Nat := 47851476196393130
def w47 : Nat := 6124988953138320640
def w48 : Nat := 13889313184910721216
def w49 : Nat := 18229723555195321596
def w50 : Nat := 868082074056920076
def w51 : Nat := 3472328296227680304
def w52 : Nat := 18432388630850633676
def w53 : Nat := 57421771435671756
def w54 : Nat := 17294086455919964160
def w55 : Nat := 18374739260507959296
def w56 : Nat := 14747824963728362666
def w57 : Nat := 18374686483949813760
def w58 : Nat := 18374950366740541440
def w59 : Nat := 18422801842936934570
def w60 : Nat := 47867968870813610
def w61 : Nat := 1085086035472220160
def w62 : Nat := 18182435037542415444
def w63 : Nat := 3529750067663352060
def w64 : Nat := 17197820544983690922
def w65 : Nat := 18422801799987261600
def w66 : Nat := 17339139675023015850
def w67 : Nat := 4539697694678990592
def w68 : Nat := 18446674533894045888
def w69 : Nat := 18206079296368868520
def w70 : Nat := 18446515585744318512
def w71 : Nat := 3722844848079385514
def w72 : Nat := 17361654726817545468
def w73 : Nat := 17361429550272098352
def w74 : Nat := 18374742559042843392
def w75 : Nat := 1128731879691390890
def w76 : Nat := 18446726485818470400
def w77 : Nat := 14973571339666640844
def w78 : Nat := 13892690936171643084
def w79 : Nat := 16492674420480
def w80 : Nat := 18446727173013237920
def w81 : Nat := 14974134298210127822
def w82 : Nat := 13890439101997695172
def w83 : Nat := 16535624093450
def w84 : Nat := 18446727516610621680
def w85 : Nat := 71777149870080240
def w86 : Nat := 17294102948594384640
def w87 : Nat := 18442505391958978800
def w88 : Nat := 48131851661541290
def w89 : Nat := 17361657973812822000
def w90 : Nat := 280375465148160
def w91 : Nat := 18422537960146206890
def w92 : Nat := 18445320141726740720
def w93 : Nat := 17361658016762494970
def w94 : Nat := 17316604797659443280
def w95 : Nat := 18374910784321932288
def w96 : Nat := 18374897590182395904
def w97 : Nat := 18428941610357145792
def w98 : Nat := 13889382454143287232
def w99 : Nat := 18388250265551646768
def w100 : Nat := 18389305796714557488
def w101 : Nat := 1139130107186577612
def w102 : Nat := 18422812838053214890
def w103 : Nat := 47862471312673450
def w104 : Nat := 18062530365337829290
def w105 : Nat := 768427416743444650
def w106 : Nat := 18446639212082995360
def w107 : Nat := 14902075604643794638
def w108 : Nat := 14178673876263027908
def w109 : Nat := 18446550907555369040
def w110 : Nat := 14738254668489084040
def w111 : Nat := 281105609588650
def w112 : Nat := 3684563667122271010
def w113 : Nat := 18446687779573189836
def w114 : Nat := 225176545447116
def w115 : Nat := 17339123139398922400
def w116 : Nat := 1083695196212432650
def w117 : Nat := 18422537230001766400
def w118 : Nat := 17364456273855836410
def w119 : Nat := 18446463333172183210
def w120 : Nat := 18398611856975790080
def w121 : Nat := 18158790778715962368
def w122 : Nat := 14916149568230969088
def w123 : Nat := 2497847057451721386
def w124 : Nat := 281251638476748
def w125 : Nat := 17365019232399323388
def w126 : Nat := 17307597460963651632
def w127 : Nat := 18446463479201071308
def w128 : Nat := 13522827173100698538
def w129 : Nat := 9847833801217706154
def w130 : Nat := 18062524867779689130
def w131 : Nat := 768438411859724970
def w132 : Nat := 14754017507706719424
def w133 : Nat := 281406257299440
def w134 : Nat := 18446463633819894000
def w135 : Nat := 12658122850304700330
def w136 : Nat := 11577242446809702570
def w137 : Nat := 6148909172203540560
def w138 : Nat := 12297922840961417130
def w139 : Nat := 12297642465496268970
def w140 : Nat := 18446650250148948650
def w141 : Nat := 187647121205930
def w142 : Nat := 18446742978492890880
def w143 : Nat := 9271364252687040682
def w144 : Nat := 4539628425446424576
def w145 : Nat := 57646071807790284
def w146 : Nat := 6845575888801652480
def w147 : Nat := 18374873400926579200
def w148 : Nat := 18422724877122972330
def w149 : Nat := 48038393173158570
def w150 : Nat := 6125175870115086080
def w151 : Nat := 12250071364765024000
def w152 : Nat := 69269232566016
def w153 : Nat := 13835338433968537344
def w154 : Nat := 57702146900819916
def w155 : Nat := 17577817561837401072
def w156 : Nat := 18374702976624234240
def w157 : Nat := 9857478863247690956
def w158 : Nat := 6872211557990727680
def w159 : Nat := 14468034567615334600
def w160 : Nat := 1012762419733073422
def w161 : Nat := 12659337080509235200
def w162 : Nat := 12249790989299875840
def w163 : Nat := 6196671613727866880
def w164 : Nat := 71776119077928960
def w165 : Nat := 12321567108377804800
def w166 : Nat := 12297641735351828480
def w167 : Nat := 71776849222369450
def w168 : Nat := 18374779942438196480
def w169 : Nat := 6148820867675914240
def w170 : Nat := 18429010879589711808
def w171 : Nat := 4557361348983324672
def w172 : Nat := 12587190073825341102
def w173 : Nat := 9982943851654580874
def w174 : Nat := 18432107379212156928
def w175 : Nat := 18378908608601456640
def w176 : Nat := 14757170082422194176
def w177 : Nat := 12297791853048793224
def w178 : Nat := 18374967735588290508
def w179 : Nat := 9838301035402668714
def w180 : Nat := 3689292520605548544
def w181 : Nat := 6124895494649937920
def w182 : Nat := 14699749187159851008
def w183 : Nat := 12297828652328593920
def w184 : Nat := 12249978636421081770
def w185 : Nat := 15924972171512831440
def w186 : Nat := 15983518966682279376
def w187 : Nat := 4553208699722678064
def w188 : Nat := 18374967890207113200
def w189 : Nat := 14757432788391882478
def w190 : Nat := 18446686903399861248
def w191 : Nat := 14700011601071763114
def w192 : Nat := 3327647950551526958
def w193 : Nat := 16348879061405328098
def w194 : Nat := 2516987647930278638
def w195 : Nat := 3746713415867891712
def w196 : Nat := 262705969688302
def w197 : Nat := 14757183328101338124
def w198 : Nat := 18446500132451983906
def w199 : Nat := 14757382013288497344
def w200 : Nat := 3689330050029789730
def w201 : Nat := 13889359544787725034
def w202 : Nat := 868260890725363374
def w203 : Nat := 18446479095702163200
def w204 : Nat := 258290743306986
def w205 : Nat := 18446673709260324864
def w206 : Nat := 18374755753182379776
def w207 : Nat := 935637099275357436
def w208 : Nat := 192062347587246
def w209 : Nat := 262413911912106
def w210 : Nat := 18446725016939654826
def w211 : Nat := 38113539793578
def w212 : Nat := 13902824189954408688
def w213 : Nat := 2461817710668554794
def w214 : Nat := 16204198715729174752
def w215 : Nat := 18446725308997431022
def w216 : Nat := 3617008641903833650
def w217 : Nat := 275951648832250
def w218 : Nat := 11596945995831746800
def w219 : Nat := 18446556061516125440
def w220 : Nat := 16927600444109941482
def w221 : Nat := 3038287259199220266
def w222 : Nat := 13835269164735971328
def w223 : Nat := 211930866303168
def w224 : Nat := 278159262022908
def w225 : Nat := 18446475848706886668
def w226 : Nat := 18388477864458649392
def w227 : Nat := 3526372316402430192
def w228 : Nat := 224300372118528
def w229 : Nat := 17348130476094714048
def w230 : Nat := 12316969972951591662
def w231 : Nat := 18446518678120772352
def w232 : Nat := 17361588498421825728
def w233 : Nat := 12297904441321516782
def w234 : Nat := 12297679264776069666
def w235 : Nat := 922126094231669964
def w236 : Nat := 263882790727680
def w237 : Nat := 6147507294877799760
def w238 : Nat := 3688504376926679856
def w239 : Nat := 14757394382794312704
def w240 : Nat := 17361640450346250240
def w241 : Nat := 12250540864820128258
def w242 : Nat := 18442520853841248000
def w243 : Nat := 70932776479359228
def w244 : Nat := 67553994426286080
def w245 : Nat := 868346987639799036
def w246 : Nat := 11719107999768421026
def w247 : Nat := 12259548201515919906
def w248 : Nat := 1030792151280
def w249 : Nat := 17294087486712115440
def w250 : Nat := 13889330845816246480
def w251 : Nat := 15046755950319947984
def w252 : Nat := 17361553176610775200
def w253 : Nat := 17361464872083148880
def w254 : Nat := 3674937296789962752
def w255 : Nat := 14771525306237779968
def w256 : Nat := 13889366167627297008
def w257 : Nat := 18432332555757604044
def w258 : Nat := 14771750482783227084
def w259 : Nat := 14772032181098302720
def w260 : Nat := 17361587673788104704
def w261 : Nat := 14772085988448599536
def w262 : Nat := 18084767257870336000
def w263 : Nat := 18446688002911489280
def w264 : Nat := 3674655821813186560
def w265 : Nat := 14700027294882266352
def w266 : Nat := 14772049773284351232
def w267 : Nat := 17506321826814554866
def w268 : Nat := 1224997790627664128
def w269 : Nat := 15924971278159633664
def w270 : Nat := 3602934678316659200
def w271 : Nat := 18389040823002136370
def w272 : Nat := 3673304496252531450
def w273 : Nat := 360293467831665920
def w274 : Nat := 723666641963645690
def w275 : Nat := 18084778295936289290
def w276 : Nat := 14829453952533974476
def w277 : Nat := 3616445683360346672
def w278 : Nat := 17721934948970067440
def w279 : Nat := 3612504973555937826
def w280 : Nat := 3616990980998308386
def w281 : Nat := 14757448241684217084
def w282 : Nat := 18374403900871474942
def w283 : Nat := 18014673391583296000
def w284 : Nat := 17654379923751630080
def w285 : Nat := 18229445395933298688
def w286 : Nat := 13455272147882261178
def w287 : Nat := 17365598692207165440
def w288 : Nat := 18084954904991541930
def w289 : Nat := 723578337436019370
def w290 : Nat := 12297917687000660730
def w291 : Nat := 12297652773417781770
def w292 : Nat := 3746770586126266608
def w293 : Nat := 8584554829632927522
def w294 : Nat := 14702225871512194954
def w295 : Nat := 18446744073456906480
def w296 : Nat := 3689348814691381296
def w297 : Nat := 14738254668539547530
def w298 : Nat := 4268211484640196792
def w299 : Nat := 18377782339327164330
def w300 : Nat := 9838263506012113546
def w301 : Nat := 13527612320669808824
def w302 : Nat := 14699973487582301952
def w303 : Nat := 3746770586127053052
def w304 : Nat := 18226291996584102912
def w305 : Nat := 12297829382439348392
def w306 : Nat := 18226291996634435328
def w307 : Nat := 18446744073659022588
def w308 : Nat := 14974468760147918076
def w309 : Nat := 14920425564606102768
def w310 : Nat := 18389322302273683248
def w311 : Nat := 17937986853574576128
def w312 : Nat := 18446744069414584320
def w313 : Nat := 4289396650
def w314 : Nat := 8608480567680595060
def w315 : Nat := 17940239237504338056
def w316 : Nat := 17798356573395908352
def w317 : Nat := 578862669948815496
def w318 : Nat := 17578450068735799344
def w319 : Nat := 13527612320703494842
def w320 : Nat := 4966983229185606894
def w321 : Nat := 14974415777431342284
def w322 : Nat := 868294004923223244
def w323 : Nat := 1085367505901383920
def w324 : Nat := 17506092235042726434
def w325 : Nat := 13527612319861344392
def w326 : Nat := 3708489405169676400
def w327 : Nat := 18389322302022021168
def w328 : Nat := 17721757996317431040
def w329 : Nat := 14699973487532755980
def w330 : Nat := 71777214293606640
def w331 : Nat := 1085367506103500028
def w332 : Nat := 3526318509052133376
def w333 : Nat := 1081144286285725440
def w334 : Nat := 14178532589018825796
def w335 : Nat := 17654204001891144960
def w336 : Nat := 6148914691219674196
def w337 : Nat := 3746713415817560064
def w338 : Nat := 18446744073658236144
def w339 : Nat := 18226067696211984384
def w340 : Nat := 18446744072850558156
def w341 : Nat := 18446744070235631856
def w342 : Nat := 17582039750862237936
def w343 : Nat := 14974468760147905740
def w344 : Nat := 17578661999602102512
def w345 : Nat := 220452077074133232
def w346 : Nat := 18229670572478745804
def w347 : Nat := 9799982325055523338
def w348 : Nat := 17577605424812667648
def w349 : Nat := 12297829381900372104
def w350 : Nat := 14467963923993233544
def w351 : Nat := 12153113714985830536
def w352 : Nat := 11718966712524218914
def w353 : Nat := 12297829382304604320
def w354 : Nat := 17361376567807184640
def w355 : Nat := 3689348814725067314
def w356 : Nat := 14757395258900269256
def w357 : Nat := 18374966859247187200
def w358 : Nat := 6148914691152302160
def w359 : Nat := 18226291996584889356
def w360 : Nat := 18384537154654240546
def w361 : Nat := 18446744073591650552
def w362 : Nat := 8102099357864587376
def w363 : Nat := 18446744071705233544
def w364 : Nat := 9799982325021313024
def w365 : Nat := 8646761748569813232
def w366 : Nat := 8574984534393648896
def w367 : Nat := 18377781652132396810
def w368 : Nat := 1085102592318504960
def w369 : Nat := 8608480567613223024
def w370 : Nat := 14757395258765525184
def w371 : Nat := 18446462602775101440
def w372 : Nat := 281470681805040
def w373 : Nat := 17149969068787297792
def w374 : Nat := 1013009672410427118
def w375 : Nat := 18446744073456844800
def w376 : Nat := 1085367505901322240
def w377 : Nat := 17650807902529930308
def w378 : Nat := 13527612320535064752
def w379 : Nat := 6872316419297266764
def w380 : Nat := 3689348813882916864
def w381 : Nat := 4957412933946328268
def w382 : Nat := 13489331139578474544
def w383 : Nat := 720762857523816960
def w384 : Nat := 857879330
def w385 : Nat := 18228597638108347640
def w386 : Nat := 18446744072846101640
def w387 : Nat := 3708489404357017600
def w388 : Nat := 18422818334753475720
def w389 : Nat := 252317450
def w390 : Nat := 18422818335359037600
def w391 : Nat := 3727629995647971504
def w392 : Nat := 8589339977134927920
def w393 : Nat := 1085102592520621068
def w394 : Nat := 18379189047635266572
def w395 : Nat := 18374966859163299840
def w396 : Nat := 18446744072837188608
def w397 : Nat := 3746770585305219072
def w398 : Nat := 3742548397101429744
def w399 : Nat := 1085367506103487692
def w400 : Nat := 14754016683072998400
def w401 : Nat := 12321473641299487486
def w402 : Nat := 18226345803934399728
def w403 : Nat := 278107722415344
def w404 : Nat := 53807350296816
def w405 : Nat := 13835322972086268144
def w406 : Nat := 3746770585318588620
def w407 : Nat := 18446744073659010252
def w408 : Nat := 3746770586174239692
def w409 : Nat := 4042322160
def w410 : Nat := 18446744073658223616
def w411 : Nat := 220452077074120704
def w412 : Nat := 864915429028580352
def w413 : Nat := 13546752911181789946
def w414 : Nat := 6148914690950186052
def w415 : Nat := 12321755120570116846
def w416 : Nat := 12249977906278869538
def w417 : Nat := 12295014589755599520
def w418 : Nat := 9838826464521914506
def w419 : Nat := 18014585430653053440
def w420 : Nat := 18158738002157816832
def w421 : Nat := 17510051430386381568
def w422 : Nat := 12295013902560832000
def w423 : Nat := 9838826601960868010
def w424 : Nat := 4919131753123957836
def w425 : Nat := 6124988953306095360
def w426 : Nat := 251662080
def w427 : Nat := 18446744073625336570
def w428 : Nat := 1085367506069814010
def w429 : Nat := 17361376567723952650
def w430 : Nat := 18374966859415617290
def w431 : Nat := 168430090
def w432 : Nat := 9838263506045799564
def w433 : Nat := 12249977906360528640
def w434 : Nat := 11574251045205445130
def w435 : Nat := 17293822573380898560
def w436 : Nat := 202116108
def w437 : Nat := 12297829382472379040
def w438 : Nat := 1085367506153046000
def w439 : Nat := 12321755120570903290
def w440 : Nat := 12249977906277296650
def w441 : Nat := 14771750701826362620
def w442 : Nat := 18446686903399862016
def w443 : Nat := 18446686903399861260
def w444 : Nat := 3746713415867105280
def w445 : Nat := 17940362863843014904
def w446 : Nat := 8608349214746279936
def w447 : Nat := 8246779703540740722
def w448 : Nat := 9838263505843683456
def w449 : Nat := 17447774138291909154
def w450 : Nat := 3396328892856938274
def w451 : Nat := 144715667487203874
def w452 : Nat := 12943542831852598176
def w453 : Nat := 4254277713131092746
def w454 : Nat := 12659530246073912460
def w455 : Nat := 17207390840222969548
def w456 : Nat := 12249977906108866560
def w457 : Nat := 6196766167348039920
def w458 : Nat := 4551519824092217130
def w459 : Nat := 3490342969619263600
def w460 : Nat := 17578380520380888050
def w461 : Nat := 13893816853258617040
def w462 : Nat := 14757395259825520622
def w463 : Nat := 17361641481390718970
def w464 : Nat := 71777214291247308
def w465 : Nat := 12321755120402473200
def w466 : Nat := 15348501729628968192
def w467 : Nat := 18446744072244209832
def w468 : Nat := 18446462602977214464
def w469 : Nat := 18446744073706209228
def w470 : Nat := 14699973487330639872
def w471 : Nat := 18374966859417190178
def w472 : Nat := 1152657617735912652
def w473 : Nat := 18374966858559310848
def w474 : Nat := 12659530246646574766
def w475 : Nat := 11574427654125953698
def w476 : Nat := 17361376567606050816
def w477 : Nat := 18446744072837975052
def w478 : Nat := 14902110926454845166
def w479 : Nat := 18446744069616749772
def w480 : Nat := 3688504170768249600
def w481 : Nat := 18446744073708568560
def w482 : Nat := 5497853135693827148
def w483 : Nat := 1084258154755919628
def w484 : Nat := 18446744073423220462
def w485 : Nat := 572662306
def w486 : Nat := 17361641480329937088

def s0_T : Nat := 8391460049216894068
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 4 2 4 85 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 6179032973313070528
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (14757395258967641292,3,[0,3,2],false) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(14757395258967641292,3,[0,3,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[6,7,10,14],[2,4,11,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [64,128,1024,16384]
def s1_QM : List Nat := [4,16,2048,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 15625477333024561368
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,16,128]
def s2_QM : List Nat := [2,4,32]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 3 3 8 73 511 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 2094205781771558160
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (18374966859414961920,3,[1,2,0],true) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[1,2,0],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[4,8,11],[0,3,5,6,9,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [16,256,2048]
def s3_QM : List Nat := [1,8,32,64,512,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 63 3 6 64 4161 262143 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[2,0,1,3]]
def s3_d_3 : List (List Nat) := [[w1,w4,w2,w3],[w5,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 4 [12816]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 9184105678446559092
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,4,8,11,13,14],[0,3,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,16,256,2048,8192,16384]
def s4_QM : List Nat := [1,8,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 7 6 3 8 37449 262143 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[2,0,3,1]]
def s4_d_3 : List (List Nat) := [[w6,w1,w2,w3],[w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 4 [12816]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 18326552424675081812
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,4,9],[0,1,3,8])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,16,512]
def s5_QM : List Nat := [1,2,8,256]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 15 3 4 16 273 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 18140776105324379072
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[6,7,8,11,12],[2,3,4,5,10])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [64,128,256,2048,4096]
def s6_QM : List Nat := [4,8,16,32,1024]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 5 5 32 1082401 33554431 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 8643576484976666372
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (57421771435671756,3,[4,2,0],true) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (17294086455919964160,3,[1,0,4],false) := mkSlice (w := 12) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (12297641735351828480,3,[1,3,2],false) := mkSlice (w := 17) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (281470681808895,5,[2,0,1,3],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (18446462603027742720,5,[0,1,3,2],false) := mkSlice (w := 16) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SliceProp true s7_R s7_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_9 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_10 : SliceProp true s7_R s7_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_11 : SliceProp true s7_R s7_T (23925738098196565,3,[2,4,1],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(57421771435671756,3,[4,2,0],true),(17294086455919964160,3,[1,0,4],false),(1085102592571150095,3,[0,1,3],false),(12297641735351828480,3,[1,3,2],false),(11574427654092267680,3,[1,3,4],false),(281470681808895,5,[2,0,1,3],false),(18446462603027742720,5,[0,1,3,2],false),(6148914691236517205,4,[2,1,3,4],false),(16557098929935,3,[0,1,3],false),(3689348814741910323,4,[0,2,4,3],false),(1229782938247303441,3,[2,4,3],false),(23925738098196565,3,[2,4,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_11
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(1,0,1)]),(6,[]),(7,[]),(8,[]),(5,[]),(9,[]),(10,[]),(6,[(1,2,3)]),(6,[(0,0,1)]),(11,[]),(5,[(3,2,3)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,8,9,10,13,18,20,21,23,24,28,29,30],[0,1,3,4,5,6,7,11,12,14,15,16,17,19,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,256,512,1024,8192,262144,1048576,2097152,8388608,16777216,268435456,536870912,1073741824]
def s7_QM : List Nat := [1,2,8,16,32,64,128,2048,4096,16384,32768,65536,131072,524288,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 16 16 32767 13 15 32768 (ofL [35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,3,0,9,6,2,4,7,10,8,16,19,17,18,11,14],[20,23,28,31,32,41,12,21,22,24,25,26,27,29,30,33],[34,35,36,37,38,39,40,42,45,46,47,48,53,5,13,43],[44,15,49,50,51,52]]
def s7_d_4 : List (List Nat) := [[w8,w6,w1,w9,w3],[w0,w1,w2,w10,w3],[w11,w0,w1,w2,w3],[w12,w13,w14,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 4 = s7_d_4.length := rfl
def s7_d_5_0 : List (List Nat) := [[w8,w6,w1,w2,w3,w15],[w6,w0,w1,w9,w2,w3],[w12,w6,w0,w1,w2,w3],[w16,w0,w1,w9,w2,w3],[w12,w16,w0,w1,w2,w3],[w0,w1,w2,w17,w15],[w0,w18,w1,w2,w15],[w0,w1,w9,w19,w3],[w0,w20,w2,w3,w15],[w21,w0,w2,w3,w15],[w0,w1,w2,w22,w15],[w0,w23,w1,w2,w15],[w8,w0,w1,w9,w3],[w0,w1,w24,w3,w15],[w25,w0,w1,w3,w15],[w26,w0,w1,w9,w2,w3],[w12,w26,w0,w1,w2,w3],[w0,w27,w2,w3,w15],[w0,w28,w2,w3,w15],[w0,w29,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 4) (nx := s7_x_4) (decHints s7_P 84 [1152939171160328738,5859553793117524246,1459976971833315617,2689327543718580641,16169334619957828382,94775672962]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1 : List (List Nat) := [[w30,w0,w2,w3,w15],[w31,w1,w2,w3,w15],[w32,w1,w2,w3,w15],[w0,w1,w2,w33,w15],[w0,w1,w2,w34,w15],[w0,w35,w1,w9,w2,w3],[w12,w0,w35,w1,w2,w3],[w36,w1,w2,w3,w15],[w37,w1,w2,w3,w15],[w13,w14,w0,w1,w2,w15],[w14,w0,w1,w9,w2,w3],[w12,w14,w0,w1,w2,w3],[w12,w0,w1,w3,w7],[w38,w1,w2,w3,w15],[w39,w1,w2,w3,w15],[w0,w40,w2,w3,w15],[w0,w41,w2,w3,w15],[w12,w13,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 4) (nx := s7_x_4) (decHints s7_P 58 [7928130846691754006,51856335622246405,8606402342822850741,16515638267250475952,45060]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5 : List (List Nat) := (s7_d_5_0 ++ s7_d_5_1)
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append s7_l_5_0 s7_l_5_1)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 38 = s7_d_5.length := rfl
def s7_d_6_0 : List (List Nat) := [[w6,w0,w1,w2,w3,w15],[w0,w1,w4,w2,w3,w15],[w16,w0,w1,w2,w3,w15],[w42,w0,w1,w2,w3,w15],[w43,w0,w1,w2,w3,w15],[w0,w1,w2,w19,w3,w15],[w44,w0,w1,w2,w3,w15],[w8,w0,w1,w2,w3,w15],[w26,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w45,w15],[w46,w0,w1,w2,w3,w15],[w47,w0,w1,w2,w3,w15],[w0,w48,w1,w2,w3,w15],[w0,w1,w2,w49,w3,w15],[w50,w0,w1,w2,w3,w15],[w51,w0,w1,w2,w3,w15],[w0,w35,w1,w2,w3,w15],[w0,w1,w2,w3,w52,w15],[w53,w0,w1,w2,w3,w15],[w14,w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_0 : LevelN true s7_T 6 s7_d_6_0 := levelStep_fast (nl := 38) (nx := s7_x_5) (decHints s7_P 532 [3765888908790272290,9562944371039867425,99678571150256923,2384411237945508129,7066468066124638464,1589796030607569446,1230402154973481729,7421956699450319202,101106980617326946,149042107749848336,3679723474725699585,2162035693084427284,16225907676549497859,864996928919825185,10809168672005931537,2318232177387600661,154022081010406345,1160161472494501904,4832379996920158238,16166937520276250676,16157508161191031057,6990004578213305873,1585567240109179681,3765888906944321303,72493028129185794,4901099048217346716,13835247368985252099,16149915286831906875,4913990315750658338,2308131578868408355,12826286937152301312,72423761510710474,3765856522354033245,181063399619174672,2954396570279215136,2314854272768099378,7503256280096]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_1 : List (List Nat) := [[w0,w1,w54,w2,w3,w15],[w0,w1,w2,w3,w7,w15],[w13,w0,w1,w2,w3,w15],[w5,w0,w1,w2,w3,w15],[w0,w1,w9,w2,w3],[w12,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_1 : LevelN true s7_T 6 s7_d_6_1 := levelStep_fast (nl := 38) (nx := s7_x_5) (decHints s7_P 168 [4913955097018503186,580988568572599811,302585603650150432,2308331210420519748,10391004036560584861,6994122747179568576,7147287651142344736,7711603154409862368,5766048115203996496,361728554631430315,5862299895199905252,57508877924151553,7869367804]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6 : List (List Nat) := (s7_d_6_0 ++ s7_d_6_1)
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := (LevelN_append s7_l_6_0 s7_l_6_1)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 26 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 26) (nx := s7_x_6) (decHints s7_P 42 [13167888374040801722,14035383869197307838,14070431358850283699,3723145092182689991,836]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 17583447147272270852
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,3,[2,3,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,10,12,14],[0,3,6,8,9])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,1024,4096,16384]
def s8_QM : List Nat := [1,8,64,256,512]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 31 4 5 32 33825 1048575 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 15947489619899112784
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[4,6,8,15],[0,2,5,7,9])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [16,64,256,32768]
def s9_QM : List Nat := [1,4,32,128,512]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 4 5 32 33825 1048575 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 8607636129915893620
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,16,32,256,512]
def s10_QM : List Nat := [1,2,8,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 5 4 16 69905 1048575 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 18407618454937206644
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[2,4,5,8,9,11],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,16,32,256,512,2048]
def s11_QM : List Nat := [1,2,8,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 6 4 16 1118481 16777215 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 16091607007031779152
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[4,6,8,9,10,12],[0,2,5,7,13])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [16,64,256,512,1024,4096]
def s12_QM : List Nat := [1,4,32,128,8192]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 31 6 5 32 34636833 1073741823 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 17867881184717403972
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,19,23),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(71777214294589695,4,[0,2,1,4],false),(16557098929935,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,6,8,9,10,12,16,17,18,20,23,31],[0,1,3,4,7,11,15,19,27])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,64,256,512,1024,4096,65536,131072,262144,1048576,8388608,2147483648]
def s13_QM : List Nat := [1,2,8,16,128,2048,32768,524288,134217728]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 5 5 511 12 9 512 (ofL [18049651735527937,550831656968]) (ofL [1152921504606846975,281474976710655]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[5,0,1,2,3,6,4]]
def s13_d_3 : List (List Nat) := [[w6,w2,w52,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w6,w1,w2,w3,w15],[w0,w1,w2,w52,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 2 [0]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 2 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 2) (nx := s13_x_4) (decHints s13_P 12 [77181723218192]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 4563325460831023188
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (281470681808895,5,[0,3,1,2],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (361700864190383365,3,[3,4,1],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (14757170082422194176,3,[3,2,0],true) := mkSlice (w := 18) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (12249977906276641280,3,[1,2,4],false) := mkSlice (w := 9) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (264913582878960,3,[3,1,0],true) := mkSlice (w := 4) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (868082074056920076,3,[4,3,0],true) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (93823560602965,3,[3,1,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(281470681808895,5,[0,3,1,2],false),(361700864190383365,3,[3,4,1],false),(6124988953138320640,3,[1,2,4],false),(17361376567555522560,3,[3,1,0],true),(14757170082422194176,3,[3,2,0],true),(12249977906276641280,3,[1,2,4],false),(264913582878960,3,[3,1,0],true),(868082074056920076,3,[4,3,0],true),(93823560602965,3,[3,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1)]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[(3,2,3)]),(3,[]),(0,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,4,6,12,13,18,20,24,25,26,27,29],[0,3,5,7,8,9,10,11,14,15,16,17,19,21,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,16,64,4096,8192,262144,1048576,16777216,33554432,67108864,134217728,536870912]
def s14_QM : List Nat := [1,8,32,128,256,512,1024,2048,16384,32768,65536,131072,524288,2097152,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 12 12 65535 12 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[2,7,6,8,1,5,3,0,10,14,9,20,43,12,13,19],[88,15,16,17,4,21,23,29,32,36,22,25,26,27,28,30],[39,40,41,44,53,63,75,78,18,24,31,33,34,35,37,38],[42,45,46,47,48,57,58,61,64,65,66,68,69,72,74,76],[79,82,83,86,89,49,50,54,55,59,60,62,67,70,71,73],[77,80,81,84,87,90,92,93,94,95,133,51,52,56,85,91],[100,101,102,103,105,109,110,113,121,122,139,142,11,96,97,98],[99,104,106,107,108,111,112,114,115,116,117,118,119,120,123,124],[125,126,127,128,129,130,131,132,134,135,136,137,138,140,141,143],[144,145,146,147]]
def s14_d_3 : List (List Nat) := [[w1,w2,w55,w45],[w56,w1,w2,w57],[w1,w2,w58,w45],[w1,w2,w3,w59],[w60,w1,w2,w3],[w60,w1,w2,w58],[w60,w1,w2,w45],[w61,w1,w62,w3],[w61,w63,w0,w3],[w1,w64,w2,w58]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 10 = s14_d_3.length := rfl
def s14_d_4_0 : List (List Nat) := [[w0,w1,w2,w58,w45],[w0,w1,w2,w3,w65],[w0,w1,w66,w2,w3],[w67,w1,w2,w45,w15],[w1,w2,w3,w45,w68],[w61,w1,w49,w3,w45],[w1,w2,w69,w3,w15],[w1,w2,w3,w45,w70],[w61,w51,w1,w3,w45],[w71,w1,w2,w3,w15],[w56,w1,w2,w3,w15],[w14,w1,w2,w57,w45],[w1,w72,w3,w45,w15],[w1,w73,w3,w45,w15],[w1,w2,w74,w45,w15],[w75,w1,w2,w3,w15],[w1,w2,w3,w45,w76],[w1,w54,w2,w57,w45],[w77,w2,w3,w45,w15],[w78,w2,w3,w45,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 10) (nx := s14_x_3) (decHints s14_P 5 [2570795819]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w79,w1,w2,w3,w45],[w1,w2,w3,w45,w80],[w81,w2,w3,w45,w15],[w82,w2,w3,w45,w15],[w83,w1,w2,w3,w45],[w1,w2,w58,w45,w15],[w1,w2,w58,w3,w45],[w1,w2,w58,w45,w84],[w1,w2,w58,w45],[w85,w1,w2,w45,w84],[w1,w2,w3,w65,w45],[w1,w2,w3,w45,w84],[w1,w86,w2,w3,w45],[w1,w66,w2,w3,w45],[w1,w2,w3,w45,w87],[w88,w1,w2,w3],[w1,w2,w89,w3,w45],[w90,w1,w2,w3,w91],[w1,w2,w3,w91],[w1,w2,w3,w45,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 10) (nx := s14_x_3) (decHints s14_P 13 [10923935856565262009,9]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_2 : List (List Nat) := [[w1,w2,w93,w3,w45],[w28,w27,w2,w3,w15],[w28,w1,w94,w3,w15],[w28,w94,w3,w15],[w1,w2,w62,w3,w15],[w46,w61,w1,w49,w3],[w46,w35,w1,w2,w57],[w46,w1,w2,w95,w15],[w46,w1,w72,w3,w15],[w46,w77,w2,w3,w15],[w46,w78,w2,w3,w15],[w79,w46,w1,w2,w3],[w46,w1,w2,w58,w3],[w46,w1,w86,w2,w3],[w46,w1,w2,w3,w87],[w90,w88,w1,w2,w3],[w46,w1,w2,w89,w3],[w47,w0,w1,w2,w58],[w0,w1,w2,w96,w3],[w0,w1,w2,w3,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_2 : LevelN true s14_T 4 s14_d_4_2 := levelStep_fast (nl := 10) (nx := s14_x_3) (decHints s14_P 12 [7596300691086966852,9]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_3 : List (List Nat) := [[w0,w48,w1,w3,w87],[w0,w98,w1,w2,w3],[w63,w0,w2,w3,w15],[w61,w0,w35,w49,w3],[w0,w1,w86,w49,w3],[w0,w1,w2,w55,w3],[w53,w61,w51,w0,w3],[w51,w0,w78,w3,w15],[w51,w0,w1,w86,w3],[w0,w1,w2,w3,w99],[w1,w64,w2,w3,w84],[w61,w1,w64,w2,w3],[w0,w35,w1,w2,w58],[w0,w1,w2,w3,w100],[w53,w0,w1,w2,w58],[w101,w0,w1,w2,w3],[w0,w1,w2,w58,w3],[w0,w1,w54,w3,w87],[w0,w1,w54,w89,w3],[w1,w2,w3,w102,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_3 : LevelN true s14_T 4 s14_d_4_3 := levelStep_fast (nl := 10) (nx := s14_x_3) (decHints s14_P 9 [10784901797123918747]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_4 : List (List Nat) := [[w1,w2,w58,w3,w102],[w103,w1,w2,w58,w3],[w1,w86,w2,w104,w3],[w105,w1,w86,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_4 : LevelN true s14_T 4 s14_d_4_4 := levelStep_fast (nl := 10) (nx := s14_x_3) (decHints s14_P 2 [153]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4 : List (List Nat) := ((s14_d_4_0 ++ s14_d_4_1) ++ (s14_d_4_2 ++ (s14_d_4_3 ++ s14_d_4_4)))
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append (LevelN_append s14_l_4_0 s14_l_4_1) (LevelN_append s14_l_4_2 (LevelN_append s14_l_4_3 s14_l_4_4)))
def s14_x_4 := toC16 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4 : 84 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := [[w42,w0,w1,w2,w3,w84],[w61,w42,w0,w1,w2,w3],[w0,w1,w2,w3,w106],[w0,w107,w2,w3,w15],[w0,w108,w1,w2,w3,w15],[w0,w108,w2,w3,w15],[w0,w1,w2,w3,w109],[w46,w1,w2,w3,w15],[w46,w1,w2,w45,w15],[w0,w110,w1,w2,w3,w15],[w0,w1,w2,w3,w45,w84],[w61,w0,w1,w2,w3,w45],[w111,w0,w1,w2,w3],[w48,w1,w2,w3,w45,w15],[w1,w2,w49,w3,w45,w15],[w50,w1,w2,w3,w45,w15],[w51,w1,w2,w3,w45,w15],[w35,w1,w2,w3,w45,w15],[w14,w1,w2,w3,w45,w15],[w110,w1,w2,w3,w45,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 84) (nx := s14_x_4) (decHints s14_P 66 [5764696712360756293,5035080605377778944,2394555193644842503,7473354146286207817,13545608369669201035]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w112,w1,w2,w3,w45,w15],[w1,w2,w3,w45,w15,w113],[w114,w1,w2,w3,w45,w15],[w1,w54,w2,w3,w45,w15],[w5,w1,w2,w3,w45,w15],[w1,w115,w2,w3,w45,w15],[w116,w1,w2,w3,w45,w15],[w1,w2,w3,w45,w15,w84],[w1,w2,w3,w45,w84],[w12,w1,w2,w3,w45,w15],[w61,w1,w2,w3,w45],[w1,w2,w57,w3,w45],[w90,w1,w2,w3,w45,w15],[w90,w1,w2,w3,w45],[w1,w2,w3,w117,w45],[w111,w1,w2,w3,w45,w15],[w111,w1,w2,w3,w45],[w0,w27,w2,w3,w15],[w0,w28,w1,w2,w3,w15],[w0,w28,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 84) (nx := s14_x_4) (decHints s14_P 101 [5533626255280180460,16961349863916397820,15811113878720742358,15459839055636422012,916057816403327158,494161649843635718,2163419900999043599,224623632428758534,306248074051716112,0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := [[w0,w1,w118,w3,w15],[w0,w1,w94,w3,w15],[w0,w1,w2,w3,w119],[w46,w1,w27,w2,w3,w15],[w46,w27,w2,w3,w15],[w46,w28,w1,w2,w3,w15],[w46,w28,w2,w3,w15],[w46,w1,w118,w3,w15],[w46,w1,w94,w3,w15],[w1,w2,w3,w45,w15],[w46,w1,w2,w3,w119],[w46,w1,w2,w3,w120],[w46,w1,w2,w49,w3,w15],[w46,w50,w1,w2,w3,w15],[w46,w35,w1,w2,w3,w15],[w46,w14,w1,w2,w3,w15],[w46,w1,w2,w3,w15,w113],[w114,w46,w1,w2,w3,w15],[w46,w5,w1,w2,w3,w15],[w46,w1,w2,w3,w15,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 84) (nx := s14_x_4) (decHints s14_P 94 [4899919899277983792,4470315881965105888,4611857594042810436,4746867538231430415,4746865273574731268,8565921785799880708,12375324072118059124,8079401846714600975,1964]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_3 : List (List Nat) := [[w46,w1,w2,w3,w84],[w46,w61,w1,w2,w3],[w46,w1,w2,w57,w3],[w90,w46,w1,w2,w3,w15],[w90,w46,w1,w2,w3],[w47,w0,w1,w2,w3,w84],[w61,w47,w0,w1,w2,w3],[w67,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w68],[w53,w0,w48,w2,w3,w15],[w0,w48,w1,w2,w57,w3],[w90,w0,w48,w1,w2,w3],[w31,w1,w2,w3,w15],[w32,w1,w2,w3,w15],[w0,w35,w2,w49,w3,w15],[w61,w0,w1,w49,w3],[w0,w1,w2,w121,w3,w15],[w50,w0,w35,w2,w3,w15],[w0,w1,w122,w2,w3,w15],[w0,w1,w2,w3,w70]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_3 : LevelN true s14_T 5 s14_d_5_3 := levelStep_fast (nl := 84) (nx := s14_x_4) (decHints s14_P 113 [5137144650221597412,17811178721356576302,2267007707971911856,17416792476761427201,17448206556139107856,1449913829628924193,3697769966223773952,1243263226766700787,4625372952778616203,5945137238946081]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_4 : List (List Nat) := [[w53,w51,w0,w2,w3,w15],[w5,w51,w0,w1,w3,w15],[w61,w51,w0,w1,w3],[w51,w0,w1,w2,w57,w3],[w35,w1,w64,w2,w3,w15],[w1,w64,w2,w3,w15],[w123,w35,w1,w2,w3,w15],[w123,w1,w2,w3,w15],[w0,w35,w1,w2,w3,w84],[w61,w0,w35,w1,w2,w3],[w0,w35,w1,w2,w57,w3],[w90,w0,w35,w1,w2,w3],[w124,w0,w1,w2,w3],[w0,w35,w1,w2,w3,w15],[w0,w1,w125,w3,w15],[w0,w1,w126,w3,w15],[w0,w1,w2,w3,w127],[w53,w0,w1,w2,w3,w84],[w53,w61,w0,w1,w2,w3],[w128,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_4 : LevelN true s14_T 5 s14_d_5_4 := levelStep_fast (nl := 84) (nx := s14_x_4) (decHints s14_P 91 [11176168137601864463,8213652304060028447,230652208041953714,8140290712232018974,153492080134177876,2163223179768823856,17523247018163691588,3711248445263650688]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_5 : List (List Nat) := [[w129,w1,w2,w3,w15],[w14,w0,w1,w2,w57,w3],[w0,w1,w2,w95,w3,w15],[w0,w1,w72,w3,w15],[w0,w1,w73,w3,w15],[w0,w1,w2,w74,w3,w15],[w1,w2,w130,w3,w15],[w131,w1,w2,w3,w15],[w0,w1,w2,w3,w76],[w0,w1,w54,w2,w57,w3],[w90,w0,w1,w54,w2,w3],[w0,w132,w1,w2,w3,w15],[w133,w0,w1,w2,w3],[w0,w40,w2,w3,w15],[w0,w41,w2,w3,w15],[w0,w1,w2,w3,w134],[w135,w1,w2,w3,w15],[w136,w1,w2,w3,w15],[w0,w77,w2,w3,w15],[w0,w78,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_5 : LevelN true s14_T 5 s14_d_5_5 := levelStep_fast (nl := 84) (nx := s14_x_4) (decHints s14_P 108 [16208520686812271072,4666192181886708754,3459962026941586257,1563351860772093443,4188086592228543235,16159229936215925072,3842467691723883585,5841675917983038979,1358041114]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_6 : List (List Nat) := [[w0,w78,w2,w3,w15],[w79,w0,w1,w2,w3],[w0,w1,w2,w58,w3,w15],[w137,w0,w1,w2,w3,w84],[w0,w1,w2,w58,w3,w84],[w0,w1,w2,w58,w3],[w85,w0,w1,w2,w3,w84],[w0,w1,w2,w3,w84],[w0,w1,w86,w2,w3],[w0,w1,w2,w3,w87],[w90,w0,w1,w2,w3],[w138,w1,w2,w3,w15],[w139,w1,w2,w3,w15],[w90,w138,w1,w2,w3],[w90,w139,w1,w2,w3],[w0,w1,w2,w89,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_6 : LevelN true s14_T 5 s14_d_5_6 := levelStep_fast (nl := 84) (nx := s14_x_4) (decHints s14_P 113 [1559752167329374204,1314210707211490606,3153077325063799537,2886668758521048141,6566883464211141970,2252080020809830897,17663399041009066326,16150494316697101712,1521659298431848754,1125055486559977521,147540876816]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := ((s14_d_5_0 ++ (s14_d_5_1 ++ s14_d_5_2)) ++ ((s14_d_5_3 ++ s14_d_5_4) ++ (s14_d_5_5 ++ s14_d_5_6)))
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append (LevelN_append s14_l_5_0 (LevelN_append s14_l_5_1 s14_l_5_2)) (LevelN_append (LevelN_append s14_l_5_3 s14_l_5_4) (LevelN_append s14_l_5_5 s14_l_5_6)))
def s14_x_5 := toC16 s14_d_5
set_option maxHeartbeats 0 in
theorem s14_n_5 : 136 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := [[w6,w0,w1,w2,w3,w15],[w0,w1,w4,w2,w3,w15],[w16,w0,w1,w2,w3,w15],[w42,w0,w1,w2,w3,w15],[w43,w0,w1,w2,w3,w15],[w0,w1,w2,w19,w3,w15],[w44,w0,w1,w2,w3,w15],[w8,w0,w1,w2,w3,w15],[w26,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w45,w15],[w1,w2,w3,w45,w15],[w46,w0,w1,w2,w3,w15],[w46,w1,w2,w3,w15],[w47,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w140],[w141,w0,w1,w2,w3,w15],[w0,w48,w1,w2,w3,w15],[w0,w1,w2,w49,w3,w15],[w50,w0,w1,w2,w3,w15],[w51,w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 136) (nx := s14_x_5) (decHints s14_P 627 [144433910087954432,16357355339840225281,2522072224030081026,289641049624154643,18295942207771166,2527135131480817715,4263557840246411312,1162456677749882931,19173305374351369,6139250799515938896,7715194146867261443,144433909823404800,590309307502822656,3756622059487297584,337773495031386160,2162294207115625219,12817297523021447236,5765751061080120832,14045618939222866939,1136244166792233408,16046328590954753456,420660420054142979,9034341300596771659,1081040868288878800,703687523196470011,217019543708438560,4913479970203894531,4665075013929463808,4543235582485335567,18252770245275025905,20003346583723776,8367534317544370719,273875169783317263,17428969049420923651,3540427588323298385,144963127685226771,9816784753397794,883884409623749122,2239455661068981588,17602072308939367446,3392058800969551712,1519981496115253699,1301546584958636376,9224798399842228769,9876201662462042386,17294175585403165269,4341788973294752417,4691659319317696788,505401841]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := [[w0,w35,w1,w2,w3,w15],[w0,w1,w2,w3,w52,w15],[w53,w0,w1,w2,w3,w15],[w14,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w113],[w114,w0,w1,w2,w3,w15],[w0,w1,w54,w2,w3,w15],[w0,w1,w2,w3,w7,w15],[w13,w0,w1,w2,w3,w15],[w5,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w84],[w0,w1,w2,w3,w84],[w12,w0,w1,w2,w3,w15],[w61,w0,w1,w2,w3],[w0,w1,w2,w57,w3],[w0,w1,w2,w3,w15,w142],[w90,w0,w1,w2,w3,w15],[w90,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 136) (nx := s14_x_5) (decHints s14_P 575 [3836860106485677872,1301897994382986035,17667357462110932769,4930074897231714,9620761455116304,4562156520766333937,666268999637483527,17298338398413521440,88452622373826466,1236571335989136191,9295712759733076786,1306891615654976559,1208074266572100130,2107492288924156192,17425024263695253329,356963124892537360,9331814863811465024,5918875941121380356,5710016976117843200,2513102072036265987,382546346752544770,526657411118157696,17532513641496969760,5883092363126002564,1518317002673158991,6638114672810864415,2383022084485107792,16290120052958703664,12759843439975014675,2243061363339711810,17389226442739355973,18396960546302910882,16213855954496590085,2629243404109746721,6858471163557913121,5033815218375575618,18239373509061821471,217023002174486626,17307597366743671555,17295844700609030752,11532926044434539202,369594241942306594,17514503280676315728,2472848798166029125,1306345296413625376,6846427952920403489,2460638791064694295,4679359860413837360,16352852284353376496,1280]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := (s14_d_6_0 ++ s14_d_6_1)
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append s14_l_6_0 s14_l_6_1)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 38 = s14_d_6.length := rfl
def s14_d_7 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 38) (nx := s14_x_6) (decHints s14_P 46 [13023786388795505451,3178451509570419376,15118827764792996802,2866195661999434530,11352867841365515101,10767]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 6849975103544885264
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,4,12),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(17361641481138401520,4,[4,3,1,0],true),(3689292520605548544,3,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,20,25,27,28,30],[0,5,6,9,11,12,14,17,22,29,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,1048576,33554432,134217728,268435456,1073741824]
def s15_QM : List Nat := [1,32,64,512,2048,4096,16384,131072,4194304,536870912,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 3 3 2047 6 11 2048 36046397799139329 (ofL [1152921504606846975,63]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[3,0,1,2,4]]
def s15_d_3 : List (List Nat) := [[w0,w2,w57,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w2,w3,w52,w15],[w0,w1,w2,w57,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 2 [0]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 2 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 2) (nx := s15_x_4) (decHints s15_P 10 [224145842449]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 9169962445626818626
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (2459565876494606882,3,[4,3,2],true) := mkSlice (w := 1) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (723401728380766730,3,[4,3,1],true) := mkSlice (w := 1) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (217020518514230019,3,[3,4,0],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(17294086455919964160,3,[0,1,4],false),(14757170082422194176,3,[0,2,3],false),(14699973487531969536,3,[0,2,4],false),(2459565876494606882,3,[4,3,2],true),(723401728380766730,3,[4,3,1],true),(17361376567555522560,3,[0,1,3],false),(217020518514230019,3,[3,4,0],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[],[1]],[1,6,14,17,22,24,25,26,27,28,29,30],[0,2,3,4,5,7,8,9,10,11,12,13,15,16,18,19,20,21,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,64,16384,131072,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s16_QM : List Nat := [1,4,8,16,32,128,256,512,1024,2048,4096,8192,32768,65536,262144,524288,1048576,2097152,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 7 7 524287 12 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,536871936]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,0,3,2,4,5,9,12,17,15,32,34,10,19,27,7],[8,37,14,16,18,20,21,22,23,31,61,35,83,84,36,11],[24,25,26,28,29,30,58,33,6,38,39,55,56,57,13,60],[62,64,43,45,47,48,50,51,52,53,54,73,74,79,91,94],[97,59,99,100,103,105,106,40,41,42,44,46,49,151,63,157],[158,67,160,161,162,71,72,75,76,169,170,172,81,82,166,171],[101,107,85,86,87,88,89,90,165,181,182,153,92,93,95,96],[102,108,98]]
def s16_d_3 : List (List Nat) := [[w143,w1,w2,w57],[w144,w143,w1,w2],[w145,w129,w2,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 3 = s16_d_3.length := rfl
def s16_d_4_0 : List (List Nat) := [[w146,w0,w1,w2,w57],[w0,w23,w1,w2,w57],[w0,w1,w2,w57,w147],[w26,w1,w2,w57,w148],[w149,w26,w1,w2,w57],[w26,w0,w1,w2,w57],[w0,w1,w2,w57,w91],[w150,w0,w1,w2,w57],[w151,w0,w1,w2,w57],[w143,w1,w2,w3,w15],[w144,w0,w1,w2,w3],[w67,w0,w1,w2,w57],[w90,w67,w0,w1,w2],[w67,w143,w1,w2,w15],[w144,w67,w0,w1,w2],[w152,w67,w0,w1,w2],[w0,w1,w2,w96,w3],[w0,w153,w1,w2,w3],[w0,w1,w2,w3,w97],[w0,w98,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 3) (nx := s16_x_3) (decHints s16_P 5 [24523355313]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w36,w0,w1,w2,w57],[w154,w0,w1,w2,w57],[w129,w0,w1,w2,w57],[w129,w1,w2,w57],[w0,w1,w155,w57],[w0,w1,w2,w57,w156],[w145,w14,w0,w2,w57],[w139,w0,w1,w2,w57],[w157,w0,w2,w57,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 3) (nx := s16_x_3) (decHints s16_P 3 [1632]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4 : List (List Nat) := (s16_d_4_0 ++ s16_d_4_1)
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append s16_l_4_0 s16_l_4_1)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 29 = s16_d_4.length := rfl
def s16_d_5_0 : List (List Nat) := [[w146,w0,w1,w2,w3,w15],[w158,w0,w1,w2,w3,w15],[w6,w0,w1,w2,w57,w3],[w90,w6,w0,w1,w2,w3],[w0,w159,w2,w3,w15],[w160,w0,w1,w3,w15],[w0,w23,w1,w2,w3,w15],[w0,w161,w1,w2,w3,w15],[w42,w0,w1,w2,w57,w3],[w90,w42,w0,w1,w2,w3],[w162,w0,w1,w2,w3,w15],[w163,w0,w1,w2,w3,w15],[w26,w0,w1,w2,w57,w3],[w26,w0,w1,w2,w57,w15],[w26,w0,w1,w2,w57],[w90,w26,w0,w1,w2,w3],[w164,w26,w0,w1,w2,w15],[w0,w1,w2,w3,w117,w15],[w0,w1,w2,w3,w117],[w111,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 29) (nx := s16_x_4) (decHints s16_P 38 [1157428270216254641,6994091389557846363,281548653117872]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w26,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w119],[w0,w1,w2,w3,w120,w15],[w0,w1,w2,w3,w120],[w46,w0,w1,w2,w57,w15],[w46,w0,w1,w2,w57],[w0,w165,w1,w2,w3,w15],[w47,w0,w1,w2,w57,w3],[w90,w47,w0,w1,w2,w3],[w150,w0,w1,w2,w3,w15],[w166,w0,w1,w2,w57,w3],[w90,w166,w0,w1,w2,w3],[w0,w1,w2,w57,w3,w140],[w0,w1,w2,w147,w3,w15],[w0,w1,w2,w147,w15],[w167,w0,w1,w2,w15],[w166,w0,w1,w2,w3,w15],[w0,w1,w2,w168,w3,w15],[w141,w0,w1,w2,w57,w3],[w151,w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 29) (nx := s16_x_4) (decHints s16_P 41 [15064822713863372823,6995914412841308979,158329959637024]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w169,w0,w1,w2,w57,w3],[w90,w169,w0,w1,w2,w3],[w0,w1,w2,w170,w15],[w67,w0,w1,w2,w3,w15],[w67,w0,w1,w2,w15],[w0,w1,w2,w3,w68],[w171,w0,w1,w2,w3,w15],[w171,w0,w1,w2,w3],[w0,w48,w49,w3,w15],[w0,w48,w1,w2,w57,w3],[w90,w0,w48,w1,w2,w3],[w172,w1,w2,w3,w15],[w173,w1,w2,w3,w15],[w36,w0,w1,w2,w3,w15],[w0,w1,w2,w57,w52],[w0,w1,w2,w3,w174],[w124,w0,w1,w2,w3],[w0,w1,w2,w3,w127],[w0,w1,w2,w3,w175,w15],[w0,w1,w2,w3,w175]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 29) (nx := s16_x_4) (decHints s16_P 80 [11182728152459843857,989872400723784235,13839845337769977288,2317964558798008710,2162013366404514065,1229501518836730049,0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w135,w1,w2,w3,w15],[w129,w0,w1,w2,w3,w15],[w129,w1,w2,w3,w15],[w0,w1,w155,w3,w15],[w0,w78,w2,w3,w15],[w5,w14,w0,w1,w2,w15],[w5,w0,w1,w2,w57],[w0,w176,w1,w2,w57,w3],[w177,w0,w1,w2,w3,w15],[w0,w1,w2,w178,w15],[w0,w1,w2,w156,w3,w15],[w0,w1,w2,w156,w15],[w114,w0,w1,w2,w57,w3],[w179,w0,w1,w2,w3,w15],[w61,w180,w0,w1,w2,w3],[w149,w0,w1,w2,w3,w15],[w90,w0,w1,w2,w57,w3],[w90,w0,w1,w2,w57],[w162,w0,w1,w2,w57,w3],[w0,w1,w2,w57,w3,w148]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 29) (nx := s16_x_4) (decHints s16_P 64 [66147721924549649,6988391526122464545,1637216049712385,12687479149095330049,388916553191424]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w149,w0,w1,w2,w57,w3],[w181,w0,w1,w2,w57,w3],[w0,w182,w1,w2,w57,w3],[w145,w0,w1,w2,w57,w3],[w90,w0,w1,w2,w3],[w183,w0,w1,w2,w3,w15],[w139,w0,w1,w2,w3,w15],[w0,w1,w2,w57,w3,w15],[w90,w0,w138,w1,w2,w3],[w90,w139,w0,w1,w2,w3],[w0,w1,w2,w57,w3],[w184,w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 29) (nx := s16_x_4) (decHints s16_P 26 [14965471925789477904,76562777166774540,0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := ((s16_d_5_0 ++ s16_d_5_1) ++ (s16_d_5_2 ++ (s16_d_5_3 ++ s16_d_5_4)))
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append s16_l_5_0 s16_l_5_1) (LevelN_append s16_l_5_2 (LevelN_append s16_l_5_3 s16_l_5_4)))
def s16_x_5 := toC16 s16_d_5
set_option maxHeartbeats 0 in
theorem s16_n_5 : 92 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w6,w0,w1,w2,w3,w15],[w0,w1,w4,w2,w3,w15],[w44,w0,w1,w2,w3,w15],[w42,w0,w1,w2,w3,w15],[w26,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w45,w15],[w46,w0,w1,w2,w3,w15],[w47,w0,w1,w2,w3,w15],[w166,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w140],[w141,w0,w1,w2,w3,w15],[w169,w0,w1,w2,w3,w15],[w0,w48,w1,w2,w3,w15],[w0,w1,w2,w49,w3,w15],[w50,w0,w1,w2,w3,w15],[w0,w35,w1,w2,w3,w15],[w0,w1,w2,w3,w52,w15],[w53,w0,w1,w2,w3,w15],[w5,w0,w1,w2,w3,w15],[w0,w176,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 92) (nx := s16_x_5) (decHints s16_P 472 [175905446170862080,7215678931947651312,1098878463730778651,4684638619276087305,2383772339023192065,1235131036069859617,3756037458534345231,2468276198481955731,13527320908622573576,1166750135918738876,12760879245947596304,14537910694433718291,2441424548547924794,3224579786228703744,1243556584559259937,17035745208995418500,17364771877666553858,3957146657026240,16208719011759972477,4688845355008708641,15695080056785334546,2382950806188023338,1143582312167034301,991585572966371537,16145422333082669088,2387455435467722770,3319154103535460608,3459327674530472754,72077386542416144,16211552387725332766,3540147079378634193,17590796729887752673,1252548451036631377,17442601817077839647,5972250230857589153,2310381801805254671,284483600]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w0,w1,w2,w3,w15,w113],[w114,w0,w1,w2,w3,w15],[w61,w0,w1,w2,w3,w15],[w0,w1,w2,w57,w3,w15],[w0,w1,w2,w57,w3],[w0,w1,w2,w3,w15,w142],[w90,w0,w1,w2,w3,w15],[w90,w0,w1,w2,w3],[w164,w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 92) (nx := s16_x_5) (decHints s16_P 253 [220682243836742687,5769111260637433859,16209015942994325760,144132982428410099,9299950896514674192,15627427754477232882,4837133253867479081,1153276583293047105,5978866472754200593,3428075149058256657,17514812361605362362,15200528013243642802,17370453105538178607,144137122728385536,1080865010098372894,1082272582570279427,1154361911279534084,4895469900853854236,123021246950544096,13915197330657900720,17375697706810409680,17586292670164107635,17665469045584]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := (s16_d_6_0 ++ s16_d_6_1)
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append s16_l_6_0 s16_l_6_1)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 29 = s16_d_6.length := rfl
def s16_d_7 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 29) (nx := s16_x_6) (decHints s16_P 42 [14971771917150477131,12334123016013954420,4286579520616250811,2093449170681445516,54250775251819565]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 9169468756315897664
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[6,10,12],[2,3,4,7,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [64,1024,4096]
def s17_QM : List Nat := [4,8,16,128,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 31 3 5 32 1057 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 4611436499081043216
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12249977906276641280,3,[2,1,4],false) := mkSlice (w := 9) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (9838263505978427528,3,[2,3,4],false) := mkSlice (w := 3) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (93823560602965,3,[1,2,3],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (280375465148160,3,[1,2,0],true) := mkSlice (w := 8) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(12249977906276641280,3,[2,1,4],false),(6148914691236517205,5,[1,2,3,4],false),(281470681808895,5,[0,1,2,3],false),(9838263505978427528,3,[2,3,4],false),(4919131752989213764,3,[2,3,4],false),(93823560602965,3,[1,2,3],false),(17361641481138401520,4,[4,3,0,1],true),(280375465148160,3,[1,2,0],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1)]),(2,[(3,2,3)]),(3,[]),(1,[]),(2,[(1,0,1)]),(2,[(2,0,1)]),(1,[(1,2,3)]),(4,[]),(5,[]),(2,[]),(6,[]),(7,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,8,10,11,12,16,17,19,20,22,23,25,26,27,28,29],[0,2,3,5,6,7,9,13,14,15,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,256,1024,2048,4096,65536,131072,524288,1048576,4194304,8388608,33554432,67108864,134217728,268435456,536870912]
def s18_QM : List Nat := [1,4,8,32,64,128,512,8192,16384,32768,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 13 13 4095 16 12 4096 (ofL [281543712968705,281543712968705,281543712968705,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[3,4,0,10,11,12,8,1,5,2,9,13,15,19,6,7],[77,14,17,18,16,23,30,31,33,34,35,20,21,22,26,27],[28,32,36,37,38,40,41,56,72,78,79,24,25,29,39,42],[43,44,45,46,47,54,57,61,62,63,64,65,67,68,70,75],[80,48,49,53,55,58,60,66,69,71,74,76,81,108,138,50],[51,52,59,73,82,83,84,88,91,92,97,98,99,100,110,111],[112,113,114,115,118,122,127,129,139,140,141,142,148,151,85,86],[87,89,90,93,94,95,96,101,102,103,104,105,106,107,109,116],[117,119,120,121,123,124,125,126,128,130,131,132,133,134,135,136],[137,143,144,145,146,147,149,150,152,153,154,155,156,157,158,159],[160,161]]
def s18_d_2 : List (List Nat) := [[w48,w185,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 1 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w48,w186,w3,w15],[w16,w187,w3,w15],[w16,w48,w188,w15],[w1,w185,w2,w15],[w189,w2,w3,w190],[w191,w1,w2,w142],[w187,w0,w35,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 1) (nx := s18_x_2) (decHints s18_P 2 [2827]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 7 = s18_d_3.length := rfl
def s18_d_4_0 : List (List Nat) := [[w192,w1,w2,w3,w15],[w1,w193,w2,w3,w15],[w194,w1,w2,w3,w15],[w1,w4,w2,w3,w190],[w194,w35,w2,w3,w15],[w35,w4,w2,w3,w190],[w195,w35,w4,w2,w3],[w196,w35,w2,w3,w15],[w5,w35,w4,w2,w15],[w90,w35,w4,w2,w15],[w196,w14,w2,w3,w15],[w196,w1,w2,w3,w84],[w197,w4,w2,w3,w15],[w1,w4,w2,w156,w15],[w48,w2,w3,w15,w198],[w51,w2,w3,w15,w198],[w48,w193,w2,w3,w15],[w16,w48,w3,w7,w15],[w13,w16,w48,w3,w15],[w16,w48,w3,w15,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 7) (nx := s18_x_3) (decHints s18_P 3 [438450]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1 : List (List Nat) := [[w12,w16,w48,w3,w15],[w16,w51,w54,w3,w15],[w5,w16,w51,w3,w15],[w16,w1,w2,w3,w190],[w16,w1,w125,w3,w15],[w16,w1,w126,w3,w15],[w1,w186,w2,w3,w15],[w16,w132,w2,w3,w15],[w16,w78,w2,w3,w15],[w16,w199,w2,w3,w15],[w16,w1,w2,w188,w15],[w16,w1,w2,w156,w15],[w200,w48,w2,w3,w15],[w1,w2,w3,w140,w190],[w50,w189,w2,w3,w15],[w35,w189,w2,w3,w15],[w1,w189,w2,w3,w142],[w201,w1,w2,w3,w15],[w202,w1,w2,w3,w15],[w191,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 7) (nx := s18_x_3) (decHints s18_P 8 [628172002234690331]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_2 : List (List Nat) := [[w141,w1,w2,w3,w190],[w141,w35,w1,w2,w142],[w141,w1,w2,w3,w76],[w141,w1,w54,w2,w142],[w141,w1,w2,w3,w203],[w204,w1,w2,w3,w15],[w0,w1,w2,w3,w205],[w0,w1,w2,w206,w15],[w0,w48,w2,w3,w190],[w0,w48,w35,w7,w15],[w187,w0,w1,w3,w15],[w0,w48,w1,w188,w15],[w207,w0,w1,w3,w15],[w208,w1,w2,w3,w15],[w50,w0,w1,w188,w15],[w114,w0,w122,w2,w15],[w51,w0,w2,w3,w190],[w5,w51,w0,w35,w15],[w1,w64,w2,w3,w190],[w195,w1,w64,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_2 : LevelN true s18_T 4 s18_d_4_2 := levelStep_fast (nl := 7) (nx := s18_x_3) (decHints s18_P 9 [3106124107285629819]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_3 : List (List Nat) := [[w209,w1,w2,w3,w15],[w123,w1,w2,w3,w190],[w1,w2,w3,w190,w210],[w211,w1,w2,w3,w190],[w0,w1,w2,w3,w190],[w0,w35,w2,w113,w142],[w5,w0,w1,w126,w15],[w114,w0,w212,w3,w15],[w213,w132,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_3 : LevelN true s18_T 4 s18_d_4_3 := levelStep_fast (nl := 7) (nx := s18_x_3) (decHints s18_P 1 [123]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := ((s18_d_4_0 ++ s18_d_4_1) ++ (s18_d_4_2 ++ s18_d_4_3))
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append (LevelN_append s18_l_4_0 s18_l_4_1) (LevelN_append s18_l_4_2 s18_l_4_3))
def s18_x_4 := toC16 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4 : 69 = s18_d_4.length := by decide +kernel
def s18_d_5_0 : List (List Nat) := [[w0,w1,w214,w2,w3,w15],[w196,w0,w1,w2,w3,w15],[w48,w1,w4,w2,w3,w15],[w50,w1,w4,w2,w3,w15],[w35,w1,w4,w2,w3,w15],[w35,w4,w2,w3,w15],[w14,w4,w2,w3,w15],[w114,w1,w4,w2,w3,w15],[w1,w214,w4,w2,w3,w15],[w160,w1,w4,w2,w3,w15],[w1,w2,w3,w15,w215],[w196,w1,w4,w2,w3,w15],[w196,w1,w2,w3,w15],[w1,w4,w54,w2,w3,w15],[w5,w1,w4,w2,w3,w15],[w1,w4,w2,w3,w15,w84],[w12,w1,w4,w2,w3,w15],[w90,w1,w4,w2,w3,w15],[w1,w4,w2,w3,w15],[w1,w2,w3,w15,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 69) (nx := s18_x_4) (decHints s18_P 77 [620119521959608583,2360449341711198128,12321850779526939164,864709822300301115,2089900858925711531,415676968505361346,4382]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 : List (List Nat) := [[w16,w48,w1,w2,w3,w15],[w16,w48,w2,w3,w15],[w50,w16,w1,w2,w3,w15],[w16,w51,w2,w3,w15],[w16,w35,w1,w2,w3,w15],[w53,w16,w1,w2,w3,w15],[w114,w16,w1,w2,w3,w15],[w16,w1,w54,w2,w3,w15],[w16,w1,w2,w3,w7,w15],[w13,w16,w1,w2,w3,w15],[w5,w16,w1,w2,w3,w15],[w16,w1,w2,w3,w15,w84],[w12,w16,w1,w2,w3,w15],[w16,w1,w2,w3,w15,w142],[w90,w16,w1,w2,w3,w15],[w0,w159,w2,w3,w15],[w216,w0,w2,w3,w15],[w217,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w109],[w0,w1,w115,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 69) (nx := s18_x_4) (decHints s18_P 67 [13474898461248548971,25963897842003147,13957701714803863559,14630730312647936456,15811396142132870080,1307733170764906571,256]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_2 : List (List Nat) := [[w218,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w219],[w0,w1,w2,w3,w219],[w48,w1,w2,w3,w15,w140],[w50,w1,w2,w3,w15,w140],[w35,w1,w2,w3,w15,w140],[w200,w1,w2,w3,w15],[w1,w54,w2,w3,w15,w140],[w5,w1,w2,w3,w15,w140],[w1,w189,w2,w3,w15],[w141,w48,w1,w2,w3,w15],[w141,w50,w1,w2,w3,w15],[w141,w35,w1,w2,w3,w15],[w141,w1,w54,w2,w3,w15],[w141,w5,w1,w2,w3,w15],[w141,w1,w2,w3,w142],[w48,w1,w220,w2,w3,w15],[w1,w220,w2,w3,w15],[w221,w48,w1,w2,w3,w15],[w0,w222,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_2 : LevelN true s18_T 5 s18_d_5_2 := levelStep_fast (nl := 69) (nx := s18_x_4) (decHints s18_P 89 [21112823534851248,1432190876253191584,436740316829059025,5906211561962176640,12481743276298336721,2645600433322342671,509807035296297035,8210351335455858705,3]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_3 : List (List Nat) := [[w67,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w68],[w223,w0,w1,w2,w3,w15],[w0,w48,w35,w2,w3,w15],[w14,w0,w48,w2,w3,w15],[w0,w48,w2,w3,w15,w113],[w114,w0,w48,w2,w3,w15],[w0,w48,w1,w3,w7,w15],[w13,w0,w48,w1,w3,w15],[w0,w48,w1,w3,w15,w84],[w12,w0,w48,w1,w3,w15],[w0,w1,w54,w49,w3,w15],[w0,w1,w2,w121,w3,w15],[w224,w0,w1,w2,w3,w15],[w172,w1,w2,w3,w15],[w0,w48,w1,w2,w3,w15],[w0,w1,w2,w34,w3,w15],[w0,w1,w2,w3,w15,w225],[w13,w50,w0,w1,w3,w15],[w12,w50,w0,w1,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_3 : LevelN true s18_T 5 s18_d_5_3 := levelStep_fast (nl := 69) (nx := s18_x_4) (decHints s18_P 41 [15982473718498656512,14627935599872669444,13902630745647600492,18623230904080]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_4 : List (List Nat) := [[w0,w1,w2,w226,w15],[w0,w1,w122,w2,w3,w15],[w0,w1,w122,w2,w15],[w0,w1,w2,w3,w15,w70],[w51,w0,w35,w2,w3,w15],[w114,w51,w0,w2,w3,w15],[w51,w0,w1,w54,w3,w15],[w5,w51,w0,w1,w3,w15],[w35,w1,w64,w2,w3,w15],[w1,w64,w2,w3,w15],[w123,w35,w1,w2,w3,w15],[w227,w0,w1,w2,w3,w15],[w0,w35,w1,w2,w3,w190],[w0,w1,w2,w3,w15,w190],[w0,w1,w2,w3,w190],[w228,w0,w1,w2,w3,w15],[w195,w0,w35,w1,w2,w3],[w0,w35,w2,w3,w15,w113],[w114,w0,w35,w2,w3,w15],[w0,w35,w1,w2,w7,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_4 : LevelN true s18_T 5 s18_d_5_4 := levelStep_fast (nl := 69) (nx := s18_x_4) (decHints s18_P 76 [6917566419632652800,1108747323420582128,1086229506623975970,12614336823738576334,580838151817257200,15059140086672640433,3369575132159499024,14503971]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_5 : List (List Nat) := [[w5,w0,w35,w1,w2,w15],[w0,w35,w1,w2,w15,w142],[w90,w0,w35,w1,w2,w15],[w0,w1,w229,w2,w3,w15],[w230,w1,w2,w3,w15],[w0,w35,w1,w2,w3,w15],[w0,w1,w125,w3,w15],[w0,w1,w126,w2,w3,w15],[w0,w1,w126,w3,w15],[w53,w5,w0,w1,w2,w15],[w0,w1,w155,w3,w15],[w0,w212,w1,w2,w3,w15],[w0,w212,w1,w3,w15],[w0,w1,w2,w3,w15,w231],[w114,w14,w0,w2,w3,w15],[w0,w1,w232,w2,w3,w15],[w0,w1,w2,w3,w113,w142],[w0,w1,w2,w95,w3,w15],[w114,w233,w1,w2,w3,w15],[w233,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_5 : LevelN true s18_T 5 s18_d_5_5 := levelStep_fast (nl := 69) (nx := s18_x_4) (decHints s18_P 68 [3188200734609871296,2936968945888022545,5979691948250954757,1082620948940980476,1178795534627958885,671158619]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_6 : List (List Nat) := [[w114,w234,w1,w2,w3,w15],[w0,w1,w73,w2,w3,w15],[w0,w1,w2,w74,w3,w15],[w235,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w76],[w236,w0,w1,w2,w3,w15],[w0,w1,w54,w3,w15,w84],[w12,w0,w1,w54,w3,w15],[w0,w1,w54,w2,w15,w142],[w90,w0,w1,w54,w2,w15],[w237,w1,w2,w3,w15],[w0,w132,w1,w2,w3,w15],[w0,w132,w2,w3,w15],[w238,w0,w2,w3,w15],[w0,w41,w1,w2,w3,w15],[w0,w1,w54,w2,w3,w15],[w0,w78,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w203],[w12,w5,w0,w1,w3,w15],[w0,w199,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_6 : LevelN true s18_T 5 s18_d_5_6 := levelStep_fast (nl := 69) (nx := s18_x_4) (decHints s18_P 43 [5765624311864828160,5913774606816256736,13631200911771722976,5050409]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_7 : List (List Nat) := [[w0,w1,w2,w58,w3,w15],[w0,w197,w1,w2,w3,w15],[w12,w0,w1,w2,w188,w15],[w0,w1,w2,w188,w15],[w12,w0,w1,w2,w156,w15],[w0,w1,w2,w156,w3,w15],[w0,w1,w2,w156,w15],[w0,w239,w1,w2,w3,w15],[w0,w1,w240,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_7 : LevelN true s18_T 5 s18_d_5_7 := levelStep_fast (nl := 69) (nx := s18_x_4) (decHints s18_P 22 [1152167387222056208,410408767192837665]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5 : List (List Nat) := (((s18_d_5_0 ++ s18_d_5_1) ++ (s18_d_5_2 ++ s18_d_5_3)) ++ ((s18_d_5_4 ++ s18_d_5_5) ++ (s18_d_5_6 ++ s18_d_5_7)))
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append (LevelN_append (LevelN_append s18_l_5_0 s18_l_5_1) (LevelN_append s18_l_5_2 s18_l_5_3)) (LevelN_append (LevelN_append s18_l_5_4 s18_l_5_5) (LevelN_append s18_l_5_6 s18_l_5_7)))
def s18_x_5 := toC16 s18_d_5
set_option maxHeartbeats 0 in
theorem s18_n_5 : 149 = s18_d_5.length := by decide +kernel
def s18_d_6_0 : List (List Nat) := [[w0,w1,w4,w2,w3,w15],[w1,w4,w2,w3,w15],[w16,w1,w2,w3,w15],[w42,w0,w1,w2,w3,w15],[w0,w1,w2,w19,w3,w15],[w8,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w45,w15],[w47,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w140],[w1,w2,w3,w15,w140],[w141,w1,w2,w3,w15],[w0,w48,w1,w2,w3,w15],[w0,w1,w2,w49,w3,w15],[w50,w0,w1,w2,w3,w15],[w51,w0,w1,w2,w3,w15],[w0,w35,w1,w2,w3,w15],[w0,w1,w2,w3,w52,w15],[w53,w0,w1,w2,w3,w15],[w14,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w113]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6_0 : LevelN true s18_T 6 s18_d_6_0 := levelStep_fast (nl := 149) (nx := s18_x_5) (decHints s18_P 630 [72340172838077153,3467807172509962497,13236249736409855664,3171026770554716680,4323966754935021600,1349717055725128738,1062199775526263985,4396551845452431611,13247008131870608064,80133522946839475,76582110995023366,17428948154436354081,144715596333965408,144416317094764291,4802739855236914,16145405771704836097,72990190687248883,10446891194914898990,4522295637848832,3666212675479732481,13912182379300118577,8497165998537996,16414814360290918571,15195461811193905313,6197224655608327709,17573908816927333942,1086229325181825824,15906730091856228382,17362363865593021518,14899508589486945295,1155770966050033919,5413049804085657616,17312175887826944831,17448071689363603539,13619161917186896739,135658646381004029,37139307016749072,13970219593548167487,17307052932188866055,4547861309492965138,11596771843137806366,17510263581818626063,3689840210300980996,4824251312033099807,72201592201475375,2594149191003430913,2382972989727789104,5725467272647158063,167196806770667528,4746811605115925024,4120524620764809551,411516427493903439,12321869677552665118,3675834716212953345,64444313332929779,50]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_1 : List (List Nat) := [[w114,w0,w1,w2,w3,w15],[w0,w1,w54,w2,w3,w15],[w0,w1,w2,w3,w7,w15],[w13,w0,w1,w2,w3,w15],[w5,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w84],[w12,w0,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w142],[w90,w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6_1 : LevelN true s18_T 6 s18_d_6_1 := levelStep_fast (nl := 149) (nx := s18_x_5) (decHints s18_P 283 [3679746491174417649,3887206945550255119,4823407961151704112,2310376036936727343,2235015827945402610,3683757523520852731,288001553131848228,17664911179720563650,2343545769506829392,3625998317425090336,4551554827569599314,17374696378674262561,17294966066868658897,5491231493473968821,7129813116565398109,15405004800789727791,4671909096101778230,4820526377666401008,4566368826098193458,17469218240762687987,11669732438074224438,10170029773957561887,17470289856336704051,7418258649381270466,2238290259859420194,13488900271192887298,3684877153111847837]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6 : List (List Nat) := (s18_d_6_0 ++ s18_d_6_1)
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := (LevelN_append s18_l_6_0 s18_l_6_1)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 29 = s18_d_6.length := rfl
def s18_d_7 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 29) (nx := s18_x_6) (decHints s18_P 44 [10022674775468847281,15252305186397098673,4376288094119510480,11256966963684170604,16050303805]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 6193105906108093698
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (14355442858917939,3,[2,4,0],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (14757170082422194176,3,[0,3,2],false) := mkSlice (w := 18) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (12297829382473034410,4,[4,2,1,3],true) := mkSlice (w := 1) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (14757395258967641292,4,[0,2,4,3],false) := mkSlice (w := 2) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (47851476196393130,3,[4,2,1],true) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(13889313184910721216,3,[0,3,4],false),(14355442858917939,3,[2,4,0],false),(3472328296227680304,3,[0,3,4],false),(14757170082422194176,3,[0,3,2],false),(12297829382473034410,4,[4,2,1,3],true),(14757395258967641292,4,[0,2,4,3],false),(47851476196393130,3,[4,2,1],true)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,8,10,12,17,20,21,23,28],[0,2,3,4,5,6,7,9,11,13,16,18,19,29,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,256,1024,4096,131072,1048576,2097152,8388608,268435456]
def s19_QM : List Nat := [1,4,8,16,32,64,128,512,2048,8192,65536,262144,524288,536870912,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 7 7 32767 9 15 32768 (ofL [35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,32767]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[1,0,3,5,2,6,7,8,4,9,16,10,14,15,17,11],[12,13,18,19,20,21,22,23,24,25,26]]
def s19_d_1 : List (List Nat) := [[w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_1 : LevelN true s19_T 1 s19_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 0) rfl rfl (by decide +kernel)
def s19_x_1 := toC16 s19_d_1
theorem s19_n_1 : 1 = s19_d_1.length := rfl
def s19_d_2 : List (List Nat) := [[w243,w0,w242],[w241,w9,w3],[w39,w1,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 1) (nx := s19_x_1) (decHints s19_P 2 [102]) s19_cfg s19_l_1 s19_n_1 rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 3 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w31,w0,w9,w3],[w244,w0,w49,w3],[w245,w0,w9,w3],[w0,w49,w3,w242],[w243,w0,w9,w3],[w241,w2,w3,w15],[w39,w1,w9,w3],[w13,w0,w1,w242],[w13,w0,w1,w188],[w244,w39,w1,w3],[w244,w0,w40,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 3) (nx := s19_x_2) (decHints s19_P 7 [161052278]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 11 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w43,w0,w1,w9,w3],[w31,w0,w2,w3,w15],[w13,w0,w49,w3,w15],[w0,w9,w49,w3],[w243,w0,w2,w3,w15],[w164,w0,w2,w49,w3],[w246,w0,w2,w3,w15],[w247,w2,w3,w15],[w39,w1,w2,w3,w15],[w244,w0,w1,w2,w3],[w13,w0,w1,w9,w3],[w12,w13,w0,w1,w3],[w13,w39,w1,w3,w15],[w13,w0,w40,w3,w15],[w244,w13,w0,w1,w3],[w248,w13,w0,w1,w3],[w0,w1,w2,w3,w242],[w0,w1,w2,w3,w188],[w0,w1,w240,w2,w3],[w0,w1,w249,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 11) (nx := s19_x_3) (decHints s19_P 37 [1564070068177954657,12784442465578911563,12732436708431995569,8881]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 20 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w6,w0,w2,w3,w15],[w16,w0,w2,w3,w15],[w43,w0,w1,w2,w3,w15],[w166,w0,w1,w2,w3,w15],[w0,w2,w49,w3,w15],[w50,w0,w2,w3,w15],[w0,w2,w3,w52,w15],[w53,w0,w2,w3,w15],[w0,w1,w3,w7,w15],[w13,w0,w1,w2,w3,w15],[w13,w0,w1,w3,w15],[w0,w1,w9,w2,w3,w15],[w0,w1,w9,w2,w3],[w12,w0,w1,w2,w3],[w0,w1,w2,w3,w142],[w164,w0,w1,w2,w3,w15],[w164,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 20) (nx := s19_x_4) (decHints s19_P 159 [239554860094980480,10448412021850445072,12707789482805496609,216225558961193734,19190880704716817,3654689789577330704,700509282932658848,4764863245254896385,12764346007262859617,2167407559476228524,2450779730082822932,50602046402490]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 17 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 17) (nx := s19_x_5) (decHints s19_P 52 [794182203138848864,481888849584392232,12698922455444684827,13524497835352004791,12]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 17866913339606828804
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,3,2,4],false) := mkSlice (w := 1) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (57421771435671756,3,[4,2,0],true) := mkSlice (w := 2) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[2,1,3,4],false),(12297829382473034410,4,[1,3,2,4],false),(57421771435671756,3,[4,2,0],true),(16557098929935,3,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,8,9,10,18,20,22,24,28,29],[0,1,3,6,11,12,13,16,19])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,256,512,1024,262144,1048576,4194304,16777216,268435456,536870912]
def s20_QM : List Nat := [1,2,8,64,2048,4096,8192,65536,524288]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 4 4 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[2,3,0,1]]
def s20_d_5 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 12 [18695993697074]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 4543023786073264144
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,16,24),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (3472328296227680304,3,[3,4,0],true) := mkSlice (w := 4) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (6148820867675914240,3,[2,1,3],false) := mkSlice (w := 16) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (1229782938247303441,3,[4,3,2],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (12297641735351828480,3,[2,1,3],false) := mkSlice (w := 17) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(6124988953138320640,3,[1,2,4],false),(3472328296227680304,3,[3,4,0],true),(6148820867675914240,3,[2,1,3],false),(1229782938247303441,3,[4,3,2],false),(12297641735351828480,3,[2,1,3],false),(3689348814741910323,4,[0,2,4,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,12,18,19,24,26,27,28,29],[0,3,5,6,8,10,13,16,17,20,21,23,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,4096,262144,524288,16777216,67108864,134217728,268435456,536870912]
def s21_QM : List Nat := [1,8,32,64,256,1024,8192,65536,131072,1048576,2097152,8388608,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 6 6 16383 9 14 16384 (ofL [72061992352890881,4503874522055680]) (ofL [1152921504606846975,1152921504606846975,63]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[4,0,5,1,2,3,6,7,15,8,9,10,11,12,13,14],[16,17,18,19,20]]
def s21_d_3 : List (List Nat) := [[w1,w2,w174,w140],[w250,w1,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w1,w251,w3,w15],[w1,w2,w52,w15,w140],[w14,w1,w2,w15,w140],[w200,w1,w2,w3,w15],[w1,w252,w2,w3,w15],[w189,w2,w3,w15],[w1,w253,w2,w3,w15],[w1,w253,w3,w15],[w0,w1,w2,w174,w15],[w254,w0,w1,w2,w15],[w0,w1,w255,w2,w15],[w0,w256,w1,w3,w15],[w0,w1,w2,w257,w15],[w0,w1,w258,w2,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 15 [432434626036110385]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 14 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w1,w4,w2,w3,w15],[w16,w1,w2,w3,w15],[w43,w1,w2,w3,w15],[w8,w1,w2,w3,w15],[w1,w2,w3,w15,w140],[w141,w1,w2,w3,w15],[w0,w1,w2,w52,w15],[w14,w0,w1,w2,w3,w15],[w14,w0,w1,w2,w15],[w180,w0,w1,w2,w3,w15],[w0,w1,w54,w2,w3,w15],[w0,w1,w9,w2,w3,w15],[w0,w1,w2,w57,w3,w15],[w0,w1,w2,w57,w15],[w164,w0,w1,w2,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 14) (nx := s21_x_4) (decHints s21_P 118 [7138506941906690562,3549700585388515840,13405370973238067456,16157555564718939648,12764082547007161617,1178029000191250708,306263466627401395,79007607447814208,272]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 15 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 15) (nx := s21_x_5) (decHints s21_P 50 [72515062029817346,3103598283569761024,7723978716474553266,170493168038656]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 1517736233240892688
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,8,10],[0,2,5,6,9,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [16,256,1024]
def s22_QM : List Nat := [1,4,32,64,512,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 63 3 6 64 4161 262143 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 4463081525414464768
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,8,12),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (3674993371882992384,3,[4,2,0],true) := mkSlice (w := 8) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(1229782938247303441,3,[2,4,3],false),(3689348814741910323,4,[0,3,2,4],false),(3674993371882992384,3,[4,2,0],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[8,11,21,22,23,24,26,27,28,29],[0,3,6,9,12,13,15,16,17,18,19,25,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [256,2048,2097152,4194304,8388608,16777216,67108864,134217728,268435456,536870912]
def s23_QM : List Nat := [1,8,64,512,4096,8192,32768,65536,131072,262144,524288,33554432,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 16383 10 14 16384 (ofL [72061992352890881,4503874522055680,64]) (ofL [1152921504606846975,1152921504606846975,1048575]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,2,1,3,4,24,8,9,10,5,6,7,11,16,21,22],[29,30,31,36,12,14,15,19,20,25,26,27,32,38,55,13],[17,18,23,28,33,34,37,35,44,45,46,47,48,50,53,58],[66,39,40,41,42,43,49,51,52,54,56,57,59,60,61,62],[63,64,65,67,68]]
def s23_d_1 : List (List Nat) := [[w259,w260],[w261,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_1 : LevelN true s23_T 1 s23_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1 := toC16 s23_d_1
theorem s23_n_1 : 2 = s23_d_1.length := rfl
def s23_d_2 : List (List Nat) := [[w259,w2,w15],[w259,w2,w262],[w217,w259,w2],[w259,w2,w263],[w264,w259,w2],[w259,w9,w2],[w12,w259,w2],[w47,w265,w2],[w266,w2,w15],[w266,w9,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 2) (nx := s23_x_1) (decHints s23_P 2 [67]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 10 = s23_d_2.length := rfl
def s23_d_3_0 : List (List Nat) := [[w216,w2,w3,w15],[w1,w9,w267,w3],[w268,w269,w2,w15],[w51,w269,w2,w15],[w180,w269,w2,w15],[w1,w269,w9,w2],[w12,w1,w269,w2],[w16,w122,w2,w15],[w0,w259,w2,w15],[w1,w259,w2,w15],[w259,w2,w19,w15],[w216,w2,w262,w3],[w217,w216,w2,w3],[w270,w2,w3,w15],[w216,w2,w271,w15],[w216,w259,w2,w15],[w259,w2,w3,w15],[w259,w2,w15],[w216,w9,w2,w3],[w12,w216,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3_0 : LevelN true s23_T 3 s23_d_3_0 := levelStep_fast (nl := 10) (nx := s23_x_2) (decHints s23_P 15 [8536022939396031283]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_d_3_1 : List (List Nat) := [[w272,w2,w3,w15],[w273,w35,w2,w15],[w274,w1,w2,w3],[w1,w2,w275,w3],[w276,w2,w3,w15],[w277,w2,w3,w15],[w35,w2,w278,w15],[w47,w35,w9,w2],[w12,w47,w35,w2],[w5,w0,w35,w9],[w0,w265,w2,w3],[w279,w2,w3,w15],[w280,w2,w3,w15],[w0,w1,w9,w156],[w280,w9,w2,w3],[w0,w281,w2,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3_1 : LevelN true s23_T 3 s23_d_3_1 := levelStep_fast (nl := 10) (nx := s23_x_2) (decHints s23_P 7 [666176618979]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_d_3 : List (List Nat) := (s23_d_3_0 ++ s23_d_3_1)
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := (LevelN_append s23_l_3_0 s23_l_3_1)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 36 = s23_d_3.length := rfl
def s23_d_4_0 : List (List Nat) := [[w1,w2,w282,w3,w15],[w1,w4,w9,w2,w3],[w12,w1,w4,w2,w3],[w1,w2,w267,w3,w15],[w1,w269,w2,w15],[w16,w51,w2,w3,w15],[w16,w180,w2,w3,w15],[w16,w1,w9,w2,w3],[w12,w16,w1,w2,w3],[w216,w0,w2,w3,w15],[w0,w1,w2,w262,w3],[w217,w0,w1,w2,w3],[w159,w2,w19,w3,w15],[w216,w1,w2,w3,w15],[w216,w2,w19,w3,w15],[w216,w2,w3,w15],[w35,w2,w19,w3,w15],[w14,w2,w19,w3,w15],[w1,w9,w2,w19,w3],[w12,w1,w2,w19,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4_0 : LevelN true s23_T 4 s23_d_4_0 := levelStep_fast (nl := 36) (nx := s23_x_3) (decHints s23_P 38 [13304607513967658035,13527323209147053632,6324377404231304642,326349044523]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_1 : List (List Nat) := [[w1,w2,w283,w3,w15],[w273,w1,w2,w3,w15],[w1,w2,w262,w19,w3],[w217,w1,w2,w19,w3],[w1,w2,w19,w3,w15],[w1,w2,w284,w3,w15],[w44,w14,w2,w3,w15],[w44,w1,w9,w2,w3],[w12,w44,w1,w2,w3],[w1,w2,w24,w3,w15],[w26,w1,w9,w2,w3],[w12,w26,w1,w2,w3],[w1,w2,w278,w3,w15],[w47,w35,w2,w15],[w47,w1,w9,w2,w3],[w12,w47,w1,w2,w3],[w200,w0,w2,w3,w15],[w0,w1,w2,w285,w3],[w224,w0,w1,w2,w3],[w286,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4_1 : LevelN true s23_T 4 s23_d_4_1 := levelStep_fast (nl := 36) (nx := s23_x_3) (decHints s23_P 22 [14897819862946876459,7744901633375471032,891]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_2 : List (List Nat) := [[w0,w1,w122,w2,w15],[w5,w0,w35,w2,w15],[w0,w35,w9,w2,w3],[w12,w0,w35,w2,w3],[w14,w0,w9,w2,w3],[w12,w14,w0,w2,w3],[w1,w2,w130,w3,w15],[w0,w1,w54,w9,w3],[w0,w1,w2,w3,w203],[w0,w1,w2,w287,w3],[w5,w0,w1,w9,w3],[w1,w2,w288,w3,w15],[w12,w0,w1,w9,w3],[w1,w9,w2,w288,w3],[w289,w1,w9,w2,w3],[w12,w0,w1,w2,w3],[w290,w1,w2,w3,w15],[w0,w281,w2,w3,w15],[w0,w1,w2,w156,w15],[w12,w290,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4_2 : LevelN true s23_T 4 s23_d_4_2 := levelStep_fast (nl := 36) (nx := s23_x_3) (decHints s23_P 13 [2066162239478111320,2344389580]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_3 : List (List Nat) := [[w12,w291,w1,w2,w3],[w12,w0,w281,w2,w3],[w12,w0,w197,w2,w3],[w0,w1,w9,w2,w3],[w12,w0,w1,w2,w188],[w12,w0,w1,w2,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4_3 : LevelN true s23_T 4 s23_d_4_3 := levelStep_fast (nl := 36) (nx := s23_x_3) (decHints s23_P 3 [9120812]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4 : List (List Nat) := ((s23_d_4_0 ++ s23_d_4_1) ++ (s23_d_4_2 ++ s23_d_4_3))
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := (LevelN_append (LevelN_append s23_l_4_0 s23_l_4_1) (LevelN_append s23_l_4_2 s23_l_4_3))
def s23_x_4 := toC16 s23_d_4
set_option maxHeartbeats 0 in
theorem s23_n_4 : 66 = s23_d_4.length := by decide +kernel
def s23_d_5_0 : List (List Nat) := [[w1,w4,w2,w3,w15],[w16,w1,w2,w3,w15],[w0,w1,w2,w19,w3,w15],[w1,w2,w19,w3,w15],[w44,w1,w2,w3,w15],[w8,w0,w1,w2,w3,w15],[w26,w1,w2,w3,w15],[w47,w0,w1,w2,w3,w15],[w47,w1,w2,w3,w15],[w0,w1,w2,w3,w15,w140],[w169,w0,w1,w2,w3,w15],[w0,w1,w2,w49,w3,w15],[w51,w0,w1,w2,w3,w15],[w0,w35,w2,w3,w15],[w14,w0,w2,w3,w15],[w0,w1,w2,w3,w15,w113],[w180,w0,w1,w2,w3,w15],[w0,w1,w54,w2,w3,w15],[w5,w0,w1,w2,w3,w15],[w0,w1,w9,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_0 : LevelN true s23_T 5 s23_d_5_0 := levelStep_fast (nl := 66) (nx := s23_x_4) (decHints s23_P 132 [2164578391200829954,11177964542324252849,13598273564921539404,70908981349167117,14390889426837045440,48585288796192768,14682025816507141137,12470640599202229538,1306370108092625446,1250834260902603996,15982518807010155789,16121675228]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_1 : List (List Nat) := [[w0,w1,w9,w2,w3],[w0,w1,w2,w3,w15,w84],[w12,w0,w1,w2,w3,w15],[w12,w0,w1,w2,w3],[w61,w0,w1,w2,w3,w15],[w0,w1,w2,w57,w3,w15],[w90,w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_1 : LevelN true s23_T 5 s23_d_5_1 := levelStep_fast (nl := 66) (nx := s23_x_4) (decHints s23_P 39 [14684486535073496452,1221834301391487198,1099146328175419632,1117162997514461429,2160651040545512345,93]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5 : List (List Nat) := (s23_d_5_0 ++ s23_d_5_1)
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := (LevelN_append s23_l_5_0 s23_l_5_1)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 27 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 27) (nx := s23_x_5) (decHints s23_P 50 [1659025652728464130,13486788073764166528,15837795130788680370,13893533062144932625,88856]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def stop_T : Nat := 8426309671613253378
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,4,20),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395255531667456,4,[0,2,4,3],false) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,2,4,1],false) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (16557098929935,5,[5,1,0,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3435973836,4,[0,2,4,3],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (252645135,3,[1,0,3],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (14757395256390660915,8,[1,0,2,3,4],false) := mkEqSlice (src := 1) (dst := 5) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3674993371882992384,3,[4,2,5],true) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (1229782938247303441,4,[5,3,2,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (858993459,4,[2,0,3,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (12297829382473034410,6,[4,2,3,5,1],true) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (4294901760,5,[1,0,3,2],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14106333703424951235,8,[5,0,3,1,4],false) := mkEqSlice (src := 1) (dst := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (280375465148160,4,[1,2,5,0],true) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (47851476196393130,4,[4,2,1,5],true) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14757170082422194176,3,[0,3,2],false) := mkSlice (w := 18) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1080880403494997760,3,[1,0,5],true) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12273903644374837845,6,[1,5,0,2,4],false) := mkEqSlice (src := 0) (dst := 3) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18374966855153418495,8,[0,1,3,2,4],false) := mkEqSlice (src := 3) (dst := 5) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18446462598732840960,4,[0,1,3,2],false) := mkSlice (w := 48) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (11068046444225730969,6,[0,5,3,2,4],false) := mkEqSlice (src := 0) (dst := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18446462603027742720,8,[5,1,0,3,2],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,1,3,4],false) := mkSlice (w := 36) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4294967295,8,[1,0,2,3,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (17361641477348724495,8,[1,0,2,3,4],false) := mkEqSlice (src := 2) (dst := 5) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1085086035472220160,5,[5,1,0,3],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (14714328930390887475,7,[0,5,2,1,4],false) := mkEqSlice (src := 1) (dst := 3) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (14355442858917939,4,[5,0,2,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (2459565876494606882,3,[4,2,5],true) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (16711935,4,[1,0,2,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (12249977906276641280,4,[4,2,5,1],true) := mkSlice (w := 9) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (18374686483949813760,4,[2,5,1,0],true) := mkSlice (w := 24) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (65535,5,[2,1,0,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4278255360,4,[4,2,1,0],true) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (17361393124654452495,8,[5,1,0,3,2],false) := mkEqSlice (src := 2) (dst := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (18374966859414961920,6,[4,2,1,5,0],true) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (17298308644996116495,7,[5,1,0,4,2],false) := mkEqSlice (src := 2) (dst := 3) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (6124988953138320640,4,[1,4,2,5],true) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (11936128518282651045,7,[5,1,0,3,4],false) := mkEqSlice (src := 0) (dst := 2) stop_B s23_B s23_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395255531667456,4,[0,2,4,3],false),(18374966855136706560,4,[0,2,4,1],false),(16557098929935,5,[5,1,0,3],false),(3435973836,4,[0,2,4,3],false),(252645135,3,[1,0,3],false),(14757395256390660915,8,[1,0,2,3,4],false),(13889313184910721216,3,[0,3,4],false),(3674993371882992384,3,[4,2,5],true),(1229782938247303441,4,[5,3,2,4],false),(858993459,4,[2,0,3,4],false),(12297829382473034410,6,[4,2,3,5,1],true),(4294901760,5,[1,0,3,2],false),(14106333703424951235,8,[5,0,3,1,4],false),(280375465148160,4,[1,2,5,0],true),(47851476196393130,4,[4,2,1,5],true),(14757170082422194176,3,[0,3,2],false),(1080880403494997760,3,[1,0,5],true),(17294086455919964160,3,[0,1,4],false),(12273903644374837845,6,[1,5,0,2,4],false),(18374966855153418495,8,[0,1,3,2,4],false),(18446462598732840960,4,[0,1,3,2],false),(11068046444225730969,6,[0,5,3,2,4],false),(18446462603027742720,8,[5,1,0,3,2],false),(17361641477096079360,4,[0,1,3,4],false),(4042322160,4,[0,1,3,4],false),(4294967295,8,[1,0,2,3,4],false),(17361641477348724495,8,[1,0,2,3,4],false),(1085086035472220160,5,[5,1,0,3],false),(14714328930390887475,7,[0,5,2,1,4],false),(14355442858917939,4,[5,0,2,4],false),(2459565876494606882,3,[4,2,5],true),(16711935,4,[1,0,2,4],false),(12249977906276641280,4,[4,2,5,1],true),(18374686483949813760,4,[2,5,1,0],true),(65535,5,[2,1,0,3],false),(4278255360,4,[4,2,1,0],true),(17361393124654452495,8,[5,1,0,3,2],false),(18374966859414961920,6,[4,2,1,5,0],true),(17298308644996116495,7,[5,1,0,4,2],false),(6124988953138320640,4,[1,4,2,5],true),(11936128518282651045,7,[5,1,0,3,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(1,[(0,1,2)]),(2,[(3,2,3)]),(3,[(0,1,2)]),(4,[]),(5,[(0,2,4),(1,0,2)]),(2,[]),(6,[]),(7,[]),(8,[]),(9,[(1,1,2)]),(10,[(0,0,1),(1,1,3)]),(11,[(0,0,1)]),(12,[(2,0,3),(0,3,4)]),(13,[(1,1,2)]),(14,[(1,2,3)]),(15,[]),(16,[]),(17,[]),(18,[(0,3,4),(1,1,3)]),(19,[(0,3,4),(1,2,3)]),(2,[(1,0,1)]),(20,[]),(11,[(1,2,3)]),(21,[(0,3,4)]),(22,[]),(23,[]),(24,[]),(25,[(0,0,1),(3,5,2)]),(25,[(3,0,2),(0,0,1)]),(12,[(1,0,3)]),(25,[(0,0,1),(2,2,4)]),(9,[]),(26,[(0,0,1),(0,2,4)]),(27,[]),(28,[(0,2,4)]),(25,[(2,2,4)]),(22,[(0,1,2),(2,2,4)]),(22,[(0,1,2),(1,2,4)]),(10,[(1,1,3)]),(29,[]),(12,[(0,3,4),(3,1,3)]),(12,[(0,3,4),(0,2,3)]),(5,[(0,0,3),(0,2,4)]),(1,[]),(10,[(0,0,1)]),(12,[(2,2,3),(0,3,4)]),(5,[(3,0,3),(0,2,4)]),(12,[(0,3,4),(1,0,3)]),(25,[(0,2,4),(2,0,1)]),(25,[(0,2,4),(0,0,1)]),(22,[(0,1,2),(2,0,4)]),(25,[]),(22,[(1,1,2),(2,0,4)]),(30,[]),(22,[(3,1,2),(3,5,3)]),(31,[(3,0,1)]),(14,[]),(22,[(3,1,2),(2,0,4)]),(18,[(1,1,3)]),(10,[(3,0,1)]),(12,[(0,3,4),(0,1,3)]),(22,[(2,1,2),(2,0,4)]),(25,[(2,0,1),(2,2,4)]),(32,[]),(22,[(0,2,3),(2,2,4)]),(22,[(0,2,3),(1,2,4)]),(25,[(0,2,4),(0,1,3)]),(22,[(0,2,3),(2,0,4)]),(25,[(0,1,3),(2,2,4)]),(2,[(1,2,3)]),(13,[]),(33,[]),(34,[(1,2,3)]),(24,[(0,1,2)]),(23,[(0,1,2)]),(25,[(0,2,4),(0,0,3)]),(35,[]),(34,[(3,2,3)]),(25,[(3,1,3),(2,0,3)]),(18,[(0,3,4)]),(22,[(3,2,3),(2,0,4)]),(25,[(3,1,3),(2,2,4)]),(19,[(1,2,3)]),(34,[]),(25,[(1,0,2),(2,5,1)]),(12,[(0,1,3),(2,0,3)]),(25,[(3,1,2)]),(25,[(1,0,2),(0,5,1)]),(36,[(0,1,3),(1,0,1)]),(22,[(0,1,3),(1,0,1)]),(37,[(2,1,2)]),(12,[(1,2,4),(0,5,3)]),(12,[(3,2,3),(1,0,3)]),(22,[(0,1,3),(2,1,4)]),(12,[(0,2,3),(2,3,4)]),(22,[(1,1,4),(0,1,3)]),(22,[(3,1,3),(2,1,4)]),(22,[(1,0,1),(2,1,4)]),(22,[(1,0,1),(2,5,4)]),(34,[(1,0,1)]),(22,[(2,0,1),(2,5,4)]),(36,[(1,0,1),(1,5,4)]),(12,[(3,2,3),(0,5,4)]),(12,[(3,2,4),(3,5,3)]),(22,[(0,1,3),(2,0,4)]),(38,[(3,1,4)]),(36,[(0,1,3),(1,0,4)]),(25,[(0,0,3),(3,5,2)]),(22,[(0,1,3),(1,5,4)]),(26,[(0,0,3),(0,2,4)]),(27,[(2,0,1)]),(2,[(2,0,1)]),(25,[(0,2,4),(2,0,3)]),(25,[(0,0,3),(2,2,4)]),(22,[(0,1,3),(2,3,4)]),(22,[(0,1,3),(1,3,4)]),(28,[(1,1,3)]),(22,[(3,1,3),(1,5,2)]),(22,[(3,1,3),(3,5,2)]),(22,[(3,1,3),(2,0,4)]),(25,[(0,2,4),(3,0,2)]),(22,[(1,0,1),(1,5,4)]),(25,[(1,2,3),(2,2,4)]),(22,[(2,0,1),(1,5,4)]),(22,[(1,3,4),(2,0,4)]),(25,[(2,2,3),(2,2,4)]),(5,[(3,0,2),(0,0,1)]),(22,[(3,1,2),(0,1,2)]),(12,[]),(36,[(0,1,2)]),(26,[(0,0,1)]),(22,[(0,1,2),(0,5,3)]),(39,[]),(22,[(0,1,2),(3,5,3)]),(25,[(0,0,1),(3,5,3)]),(21,[]),(22,[(0,1,2),(1,1,2)]),(10,[]),(25,[(1,1,2),(0,0,1)]),(22,[(0,1,2),(1,2,3)]),(25,[(0,0,1),(1,1,3)]),(22,[(2,2,3),(0,1,2)]),(25,[(2,1,3),(0,0,1)]),(12,[(3,1,3)]),(25,[(1,0,2),(0,2,4)]),(12,[(0,2,3)]),(5,[(0,0,3)]),(22,[(0,1,2),(0,1,3)]),(12,[(2,2,3)]),(5,[(3,0,3)]),(22,[(3,1,3),(0,1,2)]),(25,[(3,0,3),(0,0,1)]),(25,[(2,0,1)]),(22,[(0,1,2),(1,0,1)]),(25,[(0,2,4),(3,0,1)]),(12,[(0,3,4)]),(5,[(0,2,4)]),(22,[(0,1,2),(1,0,4)]),(22,[(0,2,3),(1,1,2)]),(25,[(0,1,3),(1,0,1)]),(10,[(1,3,4)]),(22,[(1,1,2),(0,5,3)]),(25,[(1,0,1),(0,5,3)]),(25,[(1,0,1),(0,2,4)]),(22,[(1,1,2),(1,0,4)]),(36,[(3,1,2)]),(22,[(3,1,2),(1,5,3)]),(10,[(3,2,4)]),(37,[]),(25,[(3,0,1),(1,5,3)]),(25,[(3,0,1),(3,5,3)]),(22,[(3,1,2),(0,2,3)]),(25,[(3,0,1),(0,1,3)]),(22,[(3,1,2),(3,2,3)]),(25,[(3,0,1),(3,1,3)]),(22,[(3,1,2),(0,1,3)]),(25,[(3,0,1),(0,0,3)]),(22,[(3,1,2),(3,1,3)]),(22,[(3,1,2),(1,0,4)]),(25,[(2,0,1),(3,5,3)]),(22,[(2,1,2),(3,5,3)]),(22,[(2,2,4),(2,1,2)]),(22,[(2,2,3),(2,1,2)]),(25,[(2,1,3),(2,0,1)]),(40,[]),(36,[(2,1,2)]),(25,[(0,0,1)]),(12,[(3,1,3),(1,0,3)]),(22,[(2,1,2),(1,0,1)]),(22,[(2,1,2),(1,0,4)]),(25,[(3,0,3),(0,2,4)]),(25,[(0,1,2)]),(25,[(0,1,3),(1,1,2)]),(28,[]),(25,[(1,1,2),(2,5,0)]),(22,[(1,2,4),(2,5,1)]),(36,[(1,0,1)]),(22,[(2,2,4)]),(22,[(1,2,4),(0,5,3)]),(22,[(2,2,4),(1,5,1)]),(25,[(2,1,2),(1,5,3)]),(22,[(2,2,4),(1,5,3)]),(22,[(2,2,4),(3,5,3)]),(27,[(3,2,3)]),(25,[(2,1,2),(3,5,3)]),(25,[(2,1,2),(3,1,3)]),(22,[(2,2,4),(3,2,3)]),(36,[(3,1,3)]),(22,[(1,2,4)]),(22,[(0,2,3),(1,5,1)]),(22,[(0,2,3),(3,5,1)]),(12,[(0,1,2),(1,5,3)]),(36,[(0,2,3)]),(22,[(0,2,3),(1,0,1)]),(12,[(0,1,2),(0,3,4)]),(22,[(0,2,3),(1,0,4)]),(25,[(0,2,4),(1,1,3)]),(37,[(1,1,2)]),(22,[(1,2,3),(1,0,1)]),(22,[(0,1,3),(1,2,3)]),(25,[(0,0,3),(1,1,3)]),(12,[(1,1,2),(0,5,3)]),(25,[(1,1,3),(0,5,0)]),(22,[(1,2,3),(0,5,1)]),(12,[(1,1,2),(2,5,3)]),(25,[(1,1,3),(2,5,0)]),(22,[(1,2,3),(2,5,1)]),(25,[(0,2,3),(1,1,3)]),(22,[(1,2,3),(2,5,0)]),(22,[(2,2,3),(1,5,1)]),(22,[(2,2,3),(3,5,1)]),(22,[(2,2,3),(1,0,1)]),(25,[(0,1,3)]),(25,[(2,1,3),(0,2,4)]),(22,[(3,2,3),(1,5,1)]),(22,[(3,2,3),(3,5,1)]),(12,[(3,1,2),(1,5,3)]),(38,[]),(36,[(3,2,3)]),(25,[(3,1,3),(0,0,3)]),(22,[(3,2,3),(0,1,3)]),(18,[]),(22,[(2,1,3),(3,2,3)]),(22,[(3,2,3),(1,0,1)]),(25,[(3,1,3),(0,2,3)]),(25,[(2,2,3),(3,1,3)]),(25,[(3,1,3),(0,2,4)]),(12,[(3,1,2),(0,3,4)]),(22,[(3,2,3),(1,0,4)]),(12,[(2,0,3)]),(22,[(1,1,4),(0,5,2)]),(22,[(1,1,4),(2,5,2)]),(12,[(3,2,3)]),(25,[(1,0,2),(0,0,3)]),(36,[(0,1,3)]),(22,[(2,1,3),(1,0,1)]),(22,[(3,1,3),(1,1,4)]),(36,[(1,1,4)]),(25,[(2,2,3),(1,0,2)]),(22,[(2,1,4)]),(12,[(2,3,4)]),(22,[(1,1,4),(0,5,3)]),(22,[(0,1,3),(3,5,2)]),(25,[(0,0,3),(3,5,1)]),(25,[(0,0,3),(1,5,2)]),(26,[(0,0,3)]),(22,[(0,1,3),(1,5,0)]),(25,[(0,0,3)]),(22,[(0,1,3),(1,1,3)]),(25,[(2,0,3)]),(12,[(0,2,3),(1,0,3)]),(25,[(1,2,3),(0,0,3)]),(12,[(0,2,3),(1,2,3)]),(25,[(3,2,3),(0,0,3)]),(22,[(1,0,4),(0,1,3)]),(22,[(1,1,3),(0,5,2)]),(25,[(1,0,3),(0,5,1)]),(12,[(3,2,3),(1,5,1)]),(25,[(2,0,3),(1,5,1)]),(22,[(2,1,3),(1,5,2)]),(22,[(2,1,3),(3,5,2)]),(25,[(2,0,3),(3,5,1)]),(12,[(3,2,3),(3,5,1)]),(25,[(3,0,3),(1,5,1)]),(25,[(3,0,3),(3,5,1)]),(22,[(3,1,3),(1,0,1)]),(22,[(3,1,3),(1,0,4)]),(19,[(1,1,2),(0,5,0)]),(25,[(3,0,1)]),(25,[(1,0,1)]),(19,[(1,1,2)]),(25,[(0,2,3)]),(25,[(3,0,2)]),(25,[(3,0,3)]),(22,[(1,3,4),(0,5,2)]),(25,[(1,2,3),(0,5,1)]),(22,[(1,3,4),(2,5,1)]),(22,[(2,3,4)]),(25,[(2,2,3),(1,5,1)]),(25,[(2,2,3),(3,5,1)]),(25,[(2,2,3),(3,5,0)]),(25,[(3,2,3),(3,5,1)]),(22,[(1,3,4)]),(22,[(1,0,4)]),(22,[(2,0,4)]),(19,[(1,2,3),(0,5,0)]),(25,[(2,1,2)]),(25,[(1,1,2)]),(25,[(2,0,2)]),(22,[(1,0,4),(2,5,1)]),(25,[(3,2,3)]),(22,[(0,1,2)]),(5,[]),(12,[(0,1,3)]),(22,[(1,1,2)]),(22,[(3,1,2)]),(22,[(2,1,2)]),(26,[]),(36,[]),(12,[(0,1,2)]),(22,[(0,2,3)]),(12,[(1,1,2)]),(25,[(1,1,3)]),(22,[(1,2,3)]),(25,[(2,1,3)]),(12,[(2,1,2)]),(22,[(2,2,3)]),(25,[(3,1,3)]),(12,[(3,1,2)]),(22,[(3,2,3)]),(25,[(0,0,2)]),(25,[(1,0,2)]),(22,[(1,1,4)]),(22,[(0,1,3)]),(25,[(1,0,3)]),(22,[(1,1,3)]),(22,[(2,1,3)]),(22,[(3,1,3)]),(22,[(1,0,1)]),(12,[(1,2,3)]),(25,[(1,2,3)]),(25,[(2,2,3)]),(25,[(0,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,8,9,10,14,17,20,23,24,25,29,30,42,46,52,54,55,58,60,61,62],[0,2,3,4,5,6,7,11,12,13,16,18,19,31,33,38,39,40,41,43,44,45,47,48,49,50,51,56,57,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,256,512,1024,16384,131072,1048576,8388608,16777216,33554432,536870912,1073741824,4398046511104,70368744177664,4503599627370496,18014398509481984,36028797018963968,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [1,4,8,16,32,64,128,2048,4096,8192,65536,262144,524288,2147483648,8589934592,274877906944,549755813888,1099511627776,2199023255552,8796093022208,17592186044416,35184372088832,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,72057594037927936,144115188075855872,576460752303423488,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 345 345 2147483647 21 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[7,1,45,8,10,5,33,2,22,41,4,18,53,40,27,0],[31,26,139,170,19,130,6,3,35,12,9,100,46,14,77,58],[15,84,134,16,21,36,71,85,72,109,65,68,23,345,56,269],[17,91,52,120,59,73,63,78,82,112,121,54,75,308,32,312],[49,106,234,28,309,97,347,119,193,353,64,348,352,162,355,431],[51,69,83,88,146,158,350,354,124,157,195,413,429,430,110,114],[188,346,349,357,358,360,363,364,374,154,239,344,351,356,361,362],[365,367,377,386,415,473,93,94,118,219,359,368,376,379,380,383],[388,422,428,433,445,447,459,470,50,55,113,127,156,218,293,340],[366,369,370,375,381,385,387,389,390,391,403,407,411,421,423,424],[426,427,434,443,448,461,463,469,471,535,560,192,220,235,271,372],[373,378,395,398,399,400,404,414,425,437,438,439,442,449,462,465],[466,467,25,30,60,508,510,516,532,553,147,251,382,402,405,416],[418,419,432,440,446,451,452,455,456,457,464,468,476,477,478,487],[495,499,509,537,547,559,570,233,257,295,329,371,384,393,394,401],[406,409,410,412,420,435,436,460,472,474,475,479,486,492,502,511],[513,514,515,526,528,530,533,551,552,555,562]]
def stop_d_2 : List (List Nat) := [[w292,w293,w9],[w6,w294,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 2 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w293,w35,w9,w295],[w292,w293,w2,w15],[w296,w293,w9,w3],[w292,w6,w9,w45],[w6,w297,w9,w3],[w298,w0,w9,w3],[w296,w6,w9,w299],[w300,w301,w9,w3],[w0,w301,w302,w9],[w6,w300,w302,w9],[w16,w292,w47,w9],[w303,w0,w304,w3],[w305,w0,w302,w9],[w0,w302,w306,w307],[w0,w308,w304,w3],[w0,w1,w309,w242],[w0,w294,w1,w9],[w300,w1,w306,w3],[w300,w302,w1,w306],[w0,w1,w306,w310]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 7 [7129996658192624941]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 20 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w296,w6,w0,w9,w3],[w0,w1,w311,w3,w295],[w293,w35,w9,w2,w312],[w12,w293,w35,w2,w312],[w293,w35,w2,w15,w295],[w293,w1,w9,w3,w295],[w296,w293,w2,w3,w15],[w116,w6,w35,w9,w312],[w6,w35,w9,w45,w295],[w313,w6,w35,w9,w2],[w313,w12,w6,w35,w2],[w292,w6,w2,w45,w15],[w296,w6,w9,w3,w45],[w6,w297,w2,w3,w15],[w46,w296,w6,w9,w3],[w314,w0,w1,w9,w3],[w6,w0,w304,w3,w295],[w292,w6,w0,w9,w3],[w296,w0,w9,w315,w3],[w0,w1,w9,w316,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 20) (nx := stop_x_3) (decHints stop_P 18 [13479186766709010221,2261635268576670420,34578698826480]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w317,w296,w0,w9,w3],[w296,w6,w9,w288,w3],[w6,w1,w9,w299,w295],[w289,w296,w6,w9,w3],[w6,w0,w9,w318,w3],[w0,w301,w1,w9,w3],[w6,w0,w302,w9,w295],[w296,w0,w301,w9,w3],[w6,w0,w301,w9,w3],[w296,w6,w319,w9,w3],[w296,w6,w300,w9,w3],[w296,w6,w0,w9,w310],[w296,w6,w0,w302,w9],[w300,w301,w2,w3,w15],[w0,w301,w302,w2,w15],[w6,w300,w302,w2,w15],[w320,w1,w9,w3,w295],[w320,w321,w2,w3,w15],[w322,w0,w269,w9,w295],[w323,w0,w1,w269,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 20) (nx := stop_x_3) (decHints stop_P 14 [17374688837180324639,2288389429312692192,203415793]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w16,w296,w26,w9,w3],[w16,w47,w35,w9,w295],[w16,w292,w47,w2,w15],[w16,w296,w47,w9,w3],[w16,w0,w304,w3,w295],[w16,w292,w0,w9,w3],[w296,w0,w9,w324,w3],[w323,w0,w1,w324,w3],[w16,w0,w9,w318,w3],[w51,w0,w325,w9,w3],[w42,w1,w9,w299,w295],[w323,w0,w1,w10,w3],[w323,w26,w0,w1,w242],[w292,w0,w1,w9,w45],[w296,w0,w110,w9,w3],[w326,w0,w110,w9,w3],[w0,w297,w1,w9,w3],[w296,w30,w0,w9,w3],[w47,w0,w35,w9,w307],[w292,w47,w0,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 20) (nx := stop_x_3) (decHints stop_P 11 [2283592327206477613,14064055127162035]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w47,w0,w1,w9,w327],[w323,w0,w1,w328,w3],[w47,w0,w329,w9,w295],[w330,w323,w47,w0,w1],[w296,w31,w0,w9,w3],[w331,w32,w0,w1,w3],[w0,w1,w304,w3,w307],[w303,w0,w1,w9,w3],[w332,w0,w35,w3,w307],[w0,w35,w304,w3,w307],[w333,w0,w35,w9,w307],[w303,w0,w35,w9,w3],[w331,w0,w35,w9,w3],[w0,w35,w260,w3,w307],[w331,w14,w0,w9,w3],[w331,w0,w1,w288,w3],[w0,w334,w9,w3,w307],[w0,w1,w9,w335,w307],[w296,w305,w0,w9,w3],[w331,w336,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 20) (nx := stop_x_3) (decHints stop_P 5 [2304241215730239]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w0,w302,w9,w307],[w305,w0,w302,w2,w15],[w227,w0,w302,w15,w307],[w337,w0,w302,w2,w307],[w332,w0,w1,w3,w338],[w0,w1,w304,w3,w338],[w0,w1,w304,w3,w295],[w292,w0,w1,w339,w3],[w227,w0,w304,w3,w340],[w227,w0,w265,w3,w340],[w0,w1,w304,w3,w341],[w51,w0,w304,w3,w340],[w0,w1,w342,w304,w3],[w292,w0,w1,w304,w3],[w0,w343,w2,w304,w3],[w323,w0,w1,w304,w3],[w0,w1,w344,w304,w3],[w296,w0,w1,w304,w3],[w345,w0,w1,w304,w3],[w0,w321,w2,w304,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 20) (nx := stop_x_3) (decHints stop_P 11 [17678932724455286831,999411]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w0,w35,w346,w242,w295],[w323,w0,w35,w1,w242],[w347,w302,w1,w2,w15],[w296,w230,w1,w9,w3],[w296,w247,w1,w9,w3],[w323,w128,w1,w9,w3],[w322,w129,w9,w3,w295],[w323,w129,w1,w9,w3],[w323,w0,w1,w348,w3],[w296,w349,w0,w9,w3],[w296,w0,w350,w9,w3],[w296,w0,w1,w9,w299],[w296,w0,w1,w9,w335],[w323,w0,w1,w335,w295],[w296,w351,w0,w9,w3],[w296,w0,w346,w3,w242],[w296,w352,w0,w9,w3],[w353,w0,w1,w354,w3],[w323,w355,w0,w9,w3],[w323,w0,w356,w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 20) (nx := stop_x_3) (decHints stop_P 6 [21935465800437]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w323,w0,w1,w9,w357],[w331,w358,w0,w1,w3],[w0,w1,w306,w3,w295],[w0,w302,w1,w306,w295],[w300,w319,w1,w9,w3],[w300,w0,w302,w1,w9],[w300,w302,w1,w9,w3],[w300,w302,w1,w9],[w0,w302,w1,w9,w310],[w296,w0,w1,w306,w3],[w296,w0,w302,w1,w306],[w0,w1,w359,w3,w295],[w0,w329,w359,w3,w295],[w227,w300,w302,w1,w15],[w337,w300,w302,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 20) (nx := stop_x_3) (decHints stop_P 22 [13975865552135688949,14047923244252902138,93841541757743]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2)) ++ ((stop_d_4_3 ++ stop_d_4_4) ++ (stop_d_4_5 ++ stop_d_4_6)))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2)) (LevelN_append (LevelN_append stop_l_4_3 stop_l_4_4) (LevelN_append stop_l_4_5 stop_l_4_6)))
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 135 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w6,w1,w9,w2,w360,w312],[w12,w6,w1,w2,w360,w312],[w6,w0,w1,w9,w3,w361],[w362,w0,w1,w9,w3,w363],[w0,w1,w2,w311,w3,w312],[w364,w0,w1,w9,w3,w295],[w365,w0,w1,w2,w3,w15],[w366,w0,w1,w9,w3,w295],[w6,w1,w9,w2,w367,w312],[w12,w6,w1,w2,w367,w312],[w293,w35,w2,w15,w312],[w293,w1,w9,w2,w3,w312],[w12,w293,w1,w2,w3,w312],[w293,w1,w2,w3,w15,w295],[w368,w293,w1,w2,w3,w15],[w116,w6,w35,w2,w15,w312],[w6,w35,w9,w2,w45,w312],[w12,w6,w35,w2,w45,w312],[w6,w35,w2,w45,w15,w295],[w313,w6,w35,w2,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 49 [13476511037128889675,18090746740410108757,12824861612690583297,62964569516208159,2297100928373825307,16209087771797553660,13975214663034150833,799]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w112,w6,w9,w2,w3,w312],[w12,w112,w6,w2,w3,w312],[w116,w6,w1,w9,w3,w312],[w6,w1,w9,w3,w45,w295],[w313,w6,w1,w9,w2,w3],[w296,w6,w2,w3,w45,w15],[w313,w12,w6,w1,w2,w3],[w46,w6,w1,w9,w3,w295],[w46,w296,w6,w2,w3,w15],[w6,w0,w1,w9,w3,w307],[w314,w0,w1,w2,w3,w15],[w6,w0,w2,w304,w3,w312],[w6,w0,w35,w9,w3,w295],[w292,w6,w0,w2,w3,w15],[w14,w6,w0,w9,w3,w295],[w0,w1,w9,w315,w3,w295],[w0,w1,w9,w2,w316,w312],[w317,w0,w1,w9,w3,w295],[w6,w1,w9,w288,w3,w295],[w6,w1,w9,w2,w299,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 42 [17635550447758429003,17383774698227846018,11745176670220525442,3746448944666390317,13488138721616458815,6142729280565292891,6550879]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w289,w6,w1,w9,w3,w295],[w6,w0,w9,w346,w3,w295],[w322,w6,w0,w9,w3,w295],[w296,w6,w0,w9,w2,w3],[w369,w6,w0,w1,w9,w3],[w369,w0,w1,w9,w3],[w6,w0,w370,w9,w3,w295],[w296,w6,w0,w1,w9,w3],[w296,w6,w0,w9,w3,w295],[w296,w6,w0,w9,w3],[w369,w300,w1,w2,w3,w15],[w369,w0,w1,w9,w3,w15],[w61,w369,w0,w1,w3,w15],[w0,w301,w1,w2,w3,w15],[w6,w0,w302,w2,w15,w295],[w296,w6,w0,w2,w3,w371],[w372,w296,w6,w0,w2,w3],[w296,w0,w301,w2,w3,w15],[w6,w0,w301,w2,w3,w15],[w296,w6,w319,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 57 [17352384710259860464,6537912938960962917,13829331108002249534,9654925230962854768,12282425933864760927,17883518097224366895,3255271235765884403,950074754015229567]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w296,w6,w300,w2,w3,w15],[w296,w6,w0,w2,w310,w15],[w296,w6,w0,w302,w2,w15],[w296,w6,w0,w9,w3,w15],[w12,w296,w6,w0,w2,w3],[w61,w296,w6,w0,w3,w15],[w320,w1,w9,w2,w3,w312],[w12,w320,w1,w2,w3,w312],[w320,w1,w2,w3,w15,w295],[w368,w320,w1,w2,w3,w15],[w26,w1,w4,w9,w3,w295],[w0,w1,w373,w9,w3,w295],[w374,w0,w1,w9,w3,w295],[w0,w1,w9,w360,w295],[w0,w1,w269,w9,w3,w295],[w0,w269,w9,w2,w346,w312],[w322,w0,w269,w9,w2,w312],[w0,w1,w269,w9,w2,w375],[w376,w0,w1,w269,w9,w2],[w0,w1,w269,w9,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 32 [17460197337320453759,17969245908383514420,6677182884127268633,11839697661822547831,4922362]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w0,w1,w269,w9,w15,w295],[w16,w26,w1,w9,w3,w295],[w16,w296,w26,w2,w3,w15],[w16,w47,w35,w9,w2,w312],[w12,w16,w47,w35,w2,w312],[w16,w47,w35,w2,w15,w295],[w16,w47,w1,w9,w3,w295],[w16,w296,w47,w2,w3,w15],[w16,w0,w2,w304,w3,w312],[w16,w0,w35,w9,w3,w295],[w16,w292,w0,w2,w3,w15],[w0,w1,w9,w324,w3,w295],[w322,w16,w0,w9,w3,w295],[w16,w296,w0,w9,w3],[w0,w18,w1,w9,w3,w295],[w42,w1,w9,w2,w367,w312],[w12,w42,w1,w2,w367,w312],[w46,w42,w1,w9,w3,w295],[w42,w0,w1,w9,w3,w307],[w51,w42,w0,w9,w3,w340]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 45 [2270934681752592247,4574284498243384048,4574636139930932472,16572507439037924856,3290623137694646751,18041326248238427743,16879013535673172]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w0,w1,w9,w377,w3,w295],[w42,w1,w9,w2,w299,w312],[w289,w42,w1,w9,w3,w295],[w0,w378,w1,w9,w3],[w296,w42,w0,w1,w9,w3],[w0,w378,w1,w9,w3,w15],[w61,w0,w378,w1,w3,w15],[w14,w379,w0,w2,w3,w15],[w216,w380,w26,w2,w3,w15],[w47,w107,w2,w3,w15,w340],[w0,w1,w9,w367,w295],[w0,w1,w9,w284,w295],[w381,w0,w1,w9,w3,w295],[w0,w382,w1,w2,w3,w15],[w26,w0,w1,w9,w3,w307],[w0,w1,w9,w10,w3,w295],[w383,w0,w1,w9,w3,w295],[w26,w1,w9,w288,w3,w295],[w289,w26,w1,w9,w3,w295],[w26,w0,w1,w9,w242,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 40 [16999775052729152955,8301591666051693397,13507363129322226478,9358421806261854037,13]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w333,w26,w0,w1,w9,w295],[w296,w26,w0,w1,w9,w3],[w0,w35,w9,w49,w45,w312],[w0,w110,w9,w49,w3,w312],[w0,w1,w9,w69,w3,w312],[w384,w0,w35,w2,w15],[w112,w0,w35,w9,w2,w312],[w12,w112,w0,w35,w2,w312],[w0,w35,w9,w2,w45,w340],[w12,w0,w35,w2,w45,w340],[w116,w0,w35,w1,w9,w312],[w0,w35,w1,w9,w45,w295],[w313,w0,w35,w1,w9,w2],[w292,w0,w1,w2,w45,w15],[w313,w12,w0,w35,w1,w2],[w0,w110,w9,w2,w3,w340],[w12,w0,w110,w2,w3,w340],[w380,w0,w110,w9,w2,w3],[w0,w110,w1,w9,w3,w295],[w326,w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 56 [4089569140694230512,4193850011424442561,3539630985710089035,5419157786665012751,3599370001709317151,6150248184247]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w296,w0,w110,w2,w3,w15],[w0,w110,w9,w385,w3,w312],[w0,w110,w9,w2,w3,w386],[w12,w0,w110,w2,w3,w386],[w387,w0,w110,w9,w2,w3],[w0,w110,w9,w3,w295],[w326,w0,w110,w2,w3,w15],[w112,w0,w9,w3,w295],[w0,w1,w9,w2,w3,w388],[w12,w0,w1,w2,w3,w388],[w389,w0,w1,w9,w3],[w296,w0,w1,w9,w3,w45],[w0,w1,w9,w3,w390],[w0,w297,w1,w2,w3,w15],[w0,w28,w9,w49,w3,w312],[w0,w28,w9,w2,w3,w340],[w12,w0,w28,w2,w3,w340],[w0,w28,w1,w9,w3,w295],[w391,w0,w1,w2,w3,w15],[w46,w296,w0,w1,w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 50 [9184469663943719295,8600880961664892602,8410330143774853034,17679630856876936186,1098692885533212562]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w30,w0,w1,w9,w3,w295],[w392,w0,w1,w2,w3,w15],[w296,w30,w0,w2,w3,w15],[w47,w0,w35,w9,w49,w312],[w47,w0,w35,w2,w15,w307],[w47,w0,w1,w9,w3,w307],[w47,w0,w35,w9,w2,w340],[w12,w47,w0,w35,w2,w340],[w393,w47,w0,w35,w2,w15],[w47,w0,w35,w1,w9,w295],[w292,w47,w0,w1,w2,w15],[w53,w47,w0,w1,w9,w295],[w47,w0,w1,w2,w327,w15],[w47,w0,w1,w2,w394,w15],[w0,w1,w9,w328,w3,w295],[w289,w47,w1,w9,w3,w295],[w296,w47,w0,w1,w9,w3],[w47,w0,w1,w9,w395,w295],[w330,w47,w0,w1,w9,w295],[w47,w0,w329,w2,w15,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 30 [2230955956531846071,13114305883749760843,13779312400233528191,16103118886437289141,1962155255985168]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w31,w0,w1,w9,w3,w307],[w31,w0,w1,w9,w3,w295],[w32,w0,w1,w9,w3,w307],[w0,w35,w9,w49,w3,w340],[w380,w0,w35,w9,w49,w3],[w0,w35,w1,w9,w3,w307],[w303,w0,w1,w2,w3,w15],[w332,w0,w35,w49,w3,w312],[w227,w0,w49,w3,w15,w396],[w227,w397,w0,w49,w3,w15],[w227,w0,w35,w3,w15,w307],[w195,w0,w35,w49,w7,w312],[w195,w0,w35,w2,w3,w307],[w0,w35,w9,w49,w3,w396],[w398,w0,w35,w49,w15,w312],[w0,w35,w49,w7,w190,w312],[w0,w35,w304,w49,w3,w312],[w397,w0,w35,w9,w49,w3],[w0,w35,w9,w49,w242,w312],[w333,w0,w35,w9,w49,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 20 [1654923052116063935,13190483626005531640,39719520240]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w0,w35,w9,w49,w3,w375],[w376,w0,w35,w9,w49,w3],[w0,w35,w9,w3,w307],[w0,w35,w2,w3,w190,w307],[w303,w0,w35,w2,w3,w15],[w0,w35,w9,w3,w15,w307],[w230,w1,w9,w49,w3,w312],[w247,w1,w9,w49,w3,w312],[w14,w0,w9,w3,w307],[w399,w0,w1,w9,w49,w3],[w0,w1,w9,w288,w3,w307],[w0,w334,w9,w49,w3,w312],[w0,w1,w9,w49,w299,w312],[w0,w1,w9,w335,w49,w312],[w289,w0,w1,w9,w3,w307],[w322,w0,w1,w9,w3,w307],[w245,w0,w1,w9,w3,w307],[w0,w400,w9,w49,w3,w312],[w333,w0,w1,w9,w3,w307],[w401,w1,w9,w49,w3,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 46 [11505011481573193591,11505133138126042996,11505143070635719093,7275326577145784998,8736830811748640506]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w241,w1,w9,w49,w3,w312],[w331,w0,w1,w9,w49,w3],[w331,w0,w1,w49,w3],[w305,w0,w1,w9,w3,w307],[w336,w0,w1,w9,w3,w307],[w296,w0,w9,w3,w307],[w331,w0,w1,w9,w3,w307],[w331,w0,w1,w3,w307],[w296,w305,w0,w2,w3,w15],[w0,w302,w2,w15,w307],[w123,w0,w1,w9,w3,w295],[w195,w0,w1,w402,w3,w295],[w195,w0,w1,w2,w3,w338],[w0,w35,w9,w402,w3,w340],[w12,w0,w35,w402,w3,w340],[w0,w35,w1,w9,w3,w338],[w0,w1,w402,w3,w190,w295],[w292,w0,w1,w402,w3,w15],[w195,w0,w1,w402,w3,w338],[w0,w35,w339,w402,w3,w340]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 62 [8838800973329116087,13523605387596985199,12053597136011764591,8012280815613835038,1384249911334467030,5849932885547567889,170505766126071]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w403,w0,w35,w402,w3,w340],[w0,w35,w1,w339,w3,w338],[w0,w1,w402,w3,w190,w338],[w332,w0,w1,w2,w3,w396],[w332,w0,w35,w2,w3,w340],[w332,w0,w35,w1,w3,w295],[w227,w0,w1,w7,w15,w396],[w227,w0,w1,w9,w3,w396],[w12,w227,w0,w1,w3,w396],[w227,w0,w35,w7,w15,w340],[w227,w0,w35,w9,w3,w340],[w12,w227,w0,w35,w3,w340],[w227,w397,w0,w1,w7,w15],[w227,w0,w1,w304,w3,w312],[w227,w0,w265,w1,w3,w312],[w332,w0,w35,w1,w3,w341],[w332,w227,w0,w1,w3,w396],[w332,w227,w0,w35,w3,w340],[w404,w227,w0,w1,w3,w396],[w404,w227,w0,w35,w3,w340]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 26 [3396551636033925679,13475602496799834865,8572689490709021943,9579489572141857471,7794735]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w0,w405,w1,w2,w3,w396],[w0,w405,w35,w2,w3,w340],[w195,w0,w35,w2,w7,w340],[w195,w292,w0,w1,w2,w3],[w0,w1,w2,w304,w3,w396],[w0,w1,w2,w304,w3,w340],[w51,w0,w35,w9,w3,w340],[w406,w0,w35,w9,w2,w3],[w12,w406,w0,w35,w2,w3],[w398,w0,w35,w2,w15,w340],[w0,w35,w2,w7,w190,w340],[w0,w35,w2,w304,w3,w340],[w0,w35,w9,w2,w242,w340],[w333,w0,w35,w9,w2,w340],[w0,w35,w9,w2,w3,w407],[w399,w0,w35,w9,w2,w3],[w408,w0,w2,w15,w340],[w397,w0,w1,w2,w304,w3],[w0,w35,w1,w304,w3,w295],[w0,w1,w2,w304,w3,w375]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 25 [11221834574608671477,13220667985070715788,18410472219792850879,270279]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w376,w0,w1,w2,w304,w3],[w0,w1,w9,w304,w3,w295],[w380,w0,w1,w2,w304,w3],[w0,w1,w2,w304,w3,w295],[w0,w1,w304,w3,w312,w295],[w0,w1,w304,w3,w295],[w409,w0,w1,w304,w3,w312],[w368,w0,w1,w2,w304,w3],[w0,w1,w2,w304,w3,w410],[w411,w0,w1,w2,w304,w3],[w412,w0,w1,w9,w3,w295],[w0,w35,w2,w346,w242,w312],[w0,w35,w9,w346,w3,w295],[w322,w0,w35,w9,w3,w295],[w0,w35,w1,w9,w242,w295],[w333,w0,w35,w1,w9,w295],[w292,w0,w35,w1,w9,w3],[w292,w0,w1,w9,w3],[w296,w0,w35,w1,w9,w3],[w292,w0,w1,w2,w3,w190]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 63 [12817063913023729807,5876941311926596873,18208580242820756015,4755377932949462337,6271144786280777147,13516416328348028752,4896791220445378551,10337764847982738783,1361]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w347,w1,w2,w3,w15,w295],[w292,w413,w1,w2,w3,w15],[w292,w347,w1,w2,w3,w15],[w292,w0,w329,w2,w3,w15],[w292,w0,w302,w1,w2,w15],[w292,w0,w1,w9,w3,w15],[w61,w292,w0,w1,w3,w15],[w36,w0,w1,w9,w3,w295],[w230,w1,w9,w2,w3,w340],[w12,w230,w1,w2,w3,w340],[w380,w230,w1,w9,w2,w3],[w230,w1,w9,w3,w295],[w296,w230,w1,w2,w3,w15],[w247,w0,w1,w9,w3,w295],[w247,w1,w9,w2,w3,w340],[w12,w247,w1,w2,w3,w340],[w380,w247,w1,w9,w2,w3],[w247,w1,w9,w3,w295],[w296,w247,w1,w2,w3,w15],[w0,w1,w9,w3,w327]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 39 [6138869141863026517,16103024494321301943,17831792777841308688,12943189814567880488,255403]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w53,w296,w0,w1,w9,w3],[w128,w1,w9,w2,w3,w375],[w376,w128,w1,w9,w2,w3],[w128,w1,w9,w3,w295],[w128,w1,w9,w3,w15,w295],[w129,w0,w1,w9,w3,w295],[w129,w9,w2,w346,w3,w312],[w322,w129,w9,w2,w3,w312],[w129,w1,w9,w2,w3,w375],[w376,w129,w1,w9,w2,w3],[w129,w1,w9,w3,w295],[w129,w1,w9,w3,w15,w295],[w399,w14,w0,w9,w2,w3],[w0,w1,w9,w348,w3,w295],[w322,w14,w0,w9,w3,w295],[w349,w0,w1,w9,w3,w307],[w414,w0,w1,w9,w3,w307],[w0,w334,w9,w2,w3,w340],[w0,w1,w9,w2,w299,w340],[w0,w1,w9,w2,w335,w340]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 30 [3380864881905825983,17632914986813246283,5456668034255965097,17780738724978236922,6616870]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w0,w400,w9,w2,w3,w340],[w399,w0,w1,w9,w3,w307],[w415,w1,w9,w2,w3,w340],[w416,w1,w9,w2,w3,w340],[w12,w415,w1,w2,w3,w340],[w12,w416,w1,w2,w3,w340],[w417,w0,w1,w9,w3,w295],[w418,w1,w9,w2,w3,w312],[w12,w418,w1,w2,w3,w312],[w0,w350,w1,w9,w3,w295],[w296,w0,w1,w9,w288,w3],[w323,w0,w1,w288,w3,w295],[w0,w1,w9,w419,w3,w295],[w0,w334,w1,w9,w3,w295],[w289,w0,w1,w9,w299,w295],[w0,w1,w9,w299,w295],[w289,w0,w1,w9,w335,w295],[w0,w1,w9,w335,w3,w295],[w0,w1,w9,w335,w295],[w289,w296,w0,w1,w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 34 [17681072719326312279,7204829695235685065,5701123704296994687,18038036643139283446,83795929]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w289,w323,w0,w1,w3,w295],[w351,w0,w1,w9,w3,w295],[w0,w1,w346,w3,w242,w295],[w0,w1,w9,w420,w3,w295],[w352,w0,w1,w9,w3,w295],[w0,w1,w9,w421,w3,w295],[w322,w0,w1,w9,w318,w3],[w322,w296,w0,w1,w9,w3],[w322,w296,w0,w9,w3],[w322,w323,w0,w1,w3,w295],[w422,w0,w1,w9,w3,w295],[w0,w400,w1,w9,w3,w295],[w423,w1,w9,w2,w3,w312],[w296,w0,w1,w9,w3,w242],[w333,w296,w0,w1,w9,w3],[w333,w323,w0,w1,w3,w295],[w424,w0,w1,w9,w3,w295],[w425,w0,w1,w9,w3,w295],[w353,w0,w1,w9,w3,w307],[w426,w353,w0,w1,w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 43 [5743485609834569591,12979234548035341305,6049893981425921883,6607941012291234415,13499395570012124343,14581]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w355,w0,w9,w3,w295],[w323,w0,w1,w9,w3,w427],[w428,w0,w1,w9,w3,w295],[w428,w0,w1,w3,w295],[w0,w1,w9,w429,w3,w295],[w0,w1,w429,w3,w295],[w0,w1,w9,w430,w295],[w431,w323,w0,w1,w9,w3],[w432,w0,w1,w9,w3,w295],[w433,w0,w1,w9,w3,w295],[w358,w0,w1,w9,w3,w307],[w305,w0,w1,w9,w3,w295],[w323,w0,w1,w9,w3,w307],[w331,w0,w1,w9,w3,w295],[w331,w0,w1,w3,w295],[w319,w1,w9,w3,w295],[w300,w0,w1,w9,w3,w295],[w300,w1,w9,w3,w295],[w0,w1,w9,w310,w295],[w0,w302,w1,w9,w3,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 97 [8034060522652912619,9130115861703532411,5404413523697272151,10330262992976013131,13475737360464698292,8478685410907687429,13021408090193313463,6150409339861095764,20255369463]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w0,w302,w1,w9,w295],[w296,w0,w319,w1,w9,w3],[w296,w319,w1,w9,w3],[w296,w300,w0,w1,w9,w3],[w296,w300,w1,w9,w3],[w296,w0,w1,w9,w3,w310],[w296,w0,w1,w9,w310],[w296,w0,w302,w1,w9,w3],[w296,w0,w302,w1,w9],[w434,w0,w1,w9,w3,w295],[w0,w1,w435,w9,w3,w295],[w436,w323,w0,w1,w9,w3],[w426,w323,w0,w1,w9,w3],[w437,w0,w1,w9,w3,w295],[w438,w0,w1,w3,w295],[w439,w1,w9,w3,w295],[w440,w0,w1,w9,w3,w295],[w440,w1,w9,w3,w295],[w0,w441,w9,w3,w295],[w0,w329,w1,w9,w3,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 122 [6146094830290514111,15203148855741248933,3434739818724762330,9654079075294075565,13823502095106207658,12272848449483474429,11815148498038618687,4588534448100368063,6899417045962062506,12684406902610462554,17816536956794262900,17822250774740549901,123449370]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w0,w329,w9,w3,w295],[w353,w0,w302,w1,w2,w15],[w319,w1,w9,w3,w15,w295],[w300,w1,w9,w3,w15,w295],[w300,w1,w2,w395,w3,w15],[w227,w0,w302,w1,w15,w295],[w0,w302,w1,w2,w442,w295],[w337,w0,w302,w1,w2,w295],[w0,w302,w1,w9,w15,w295],[w296,w439,w1,w2,w3,w15],[w296,w440,w1,w2,w3,w15],[w300,w319,w1,w2,w3,w15],[w300,w0,w302,w1,w2,w15],[w300,w302,w1,w2,w3,w15],[w300,w302,w1,w2,w15],[w0,w302,w1,w2,w310,w15],[w227,w296,w0,w302,w1,w15],[w296,w337,w0,w302,w1,w2],[w227,w0,w329,w3,w15,w295],[w0,w329,w2,w3,w443,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 48 [6147781103293761271,17389908293074671215,3818330950731100614,17714118641065373489,14944900347934488027,89486576]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w444,w0,w329,w2,w3,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 135) (nx := stop_x_4) (decHints stop_P 1 [5]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))) ++ ((stop_d_5_5 ++ (stop_d_5_6 ++ stop_d_5_7)) ++ (stop_d_5_8 ++ (stop_d_5_9 ++ stop_d_5_10)))) ++ (((stop_d_5_11 ++ (stop_d_5_12 ++ stop_d_5_13)) ++ (stop_d_5_14 ++ (stop_d_5_15 ++ stop_d_5_16))) ++ ((stop_d_5_17 ++ (stop_d_5_18 ++ stop_d_5_19)) ++ (stop_d_5_20 ++ (stop_d_5_21 ++ stop_d_5_22)))))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))) (LevelN_append (LevelN_append stop_l_5_5 (LevelN_append stop_l_5_6 stop_l_5_7)) (LevelN_append stop_l_5_8 (LevelN_append stop_l_5_9 stop_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_11 (LevelN_append stop_l_5_12 stop_l_5_13)) (LevelN_append stop_l_5_14 (LevelN_append stop_l_5_15 stop_l_5_16))) (LevelN_append (LevelN_append stop_l_5_17 (LevelN_append stop_l_5_18 stop_l_5_19)) (LevelN_append stop_l_5_20 (LevelN_append stop_l_5_21 stop_l_5_22)))))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 441 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w6,w1,w2,w267,w3,w15,w312],[w6,w1,w2,w360,w15,w312],[w16,w6,w1,w9,w2,w3,w312],[w6,w0,w1,w9,w445,w3,w312],[w6,w0,w1,w2,w3,w15,w361],[w362,w0,w1,w2,w3,w15,w363],[w362,w6,w0,w1,w9,w3,w312],[w364,w0,w1,w9,w2,w3,w312],[w364,w0,w1,w2,w3,w15,w295],[w366,w0,w1,w9,w2,w3,w312],[w366,w0,w1,w2,w3,w15,w295],[w446,w0,w1,w2,w3,w15,w363],[w6,w1,w2,w19,w3,w15,w363],[w6,w0,w1,w9,w2,w3,w363],[w12,w6,w0,w1,w2,w3,w363],[w6,w1,w4,w9,w2,w3,w312],[w447,w6,w1,w2,w3,w15,w312],[w6,w1,w9,w2,w19,w3,w312],[w6,w1,w2,w367,w15,w312],[w44,w6,w1,w9,w2,w3,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 82 [17496785011598432143,4252720583323365730,1119422756315789327,1005083378532178715,6606829062722690850,2239403579670903583,5773398195557235403,16070171196549626639,3745662624183105056,1004579773227335183,4067186]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w293,w1,w2,w3,w15,w312],[w6,w35,w2,w45,w15,w312],[w112,w6,w2,w3,w15,w312],[w116,w6,w1,w2,w3,w15,w312],[w6,w1,w9,w2,w3,w45,w312],[w6,w1,w2,w3,w45,w15,w295],[w313,w6,w1,w2,w3,w15],[w6,w1,w2,w118,w3,w15,w312],[w46,w6,w1,w9,w2,w3,w312],[w46,w6,w1,w2,w3,w15,w295],[w6,w0,w1,w9,w49,w3,w312],[w6,w0,w1,w2,w3,w15,w307],[w6,w0,w35,w9,w2,w3,w312],[w6,w0,w35,w2,w3,w15,w295],[w14,w6,w0,w9,w2,w3,w312],[w14,w6,w0,w2,w3,w15,w295],[w6,w0,w1,w9,w2,w3,w340],[w0,w1,w9,w2,w315,w3,w312],[w317,w0,w1,w9,w2,w3,w312],[w6,w1,w9,w2,w288,w3,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 132 [2304523319123901227,17883552226539928387,16443204867287105426,4554258732185178034,17436565270329012980,18424784606509314498,17744080213959335763,6846868085361819427,12755592032470143734,18095392595450728735,5186669849152134191,18067212510947137521,1004510728762712018,8354545868440919986,1004803267021713186,2661956292401225714,5722717036208948495,6609418430790259635,72286623]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w289,w6,w1,w9,w2,w3,w312],[w6,w0,w9,w2,w346,w3,w312],[w322,w6,w0,w9,w2,w3,w312],[w6,w0,w1,w9,w2,w3,w375],[w6,w0,w1,w9,w2,w3,w295],[w6,w0,w1,w9,w3,w295],[w448,w0,w1,w2,w3,w15,w295],[w369,w6,w0,w1,w2,w3,w15],[w369,w0,w1,w2,w3,w15,w295],[w369,w0,w1,w2,w3,w15],[w6,w0,w370,w2,w3,w15,w295],[w296,w6,w0,w1,w2,w3,w15],[w296,w6,w0,w2,w3,w15,w295],[w296,w6,w0,w2,w3,w15],[w6,w0,w1,w2,w3,w371,w295],[w320,w1,w2,w3,w15,w312],[w26,w1,w4,w9,w2,w3,w312],[w26,w1,w4,w2,w3,w15,w295],[w0,w1,w373,w9,w2,w3,w312],[w0,w1,w373,w2,w3,w15,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 136 [6845616503202520048,1103646143503074235,5425567979909004037,8871811574242798571,6656054973567406583,6864891784099446111,6882613712511763706,2160936060867015675,1005164172384845704,6147726162982712785,17668495566626846705,13095766087807518749,9808261129873361141,5474828123727560491,17707936012190479007,6338639673936318726,13793386287717021007,13769461488452891927,214271825234821880,19852294463]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w374,w0,w1,w9,w2,w3,w312],[w0,w1,w4,w9,w2,w3,w375],[w0,w1,w4,w9,w3,w295],[w26,w1,w2,w267,w3,w15,w312],[w47,w1,w2,w267,w3,w15,w312],[w0,w35,w2,w267,w3,w15,w312],[w14,w0,w2,w267,w3,w15,w312],[w16,w0,w1,w9,w2,w360,w312],[w0,w1,w2,w360,w15,w340],[w0,w1,w9,w2,w360,w312],[w0,w1,w2,w360,w15,w295],[w16,w0,w1,w269,w9,w2,w312],[w0,w1,w269,w9,w2,w3,w312],[w0,w1,w269,w2,w3,w15,w295],[w0,w1,w269,w2,w15,w340],[w0,w1,w269,w9,w2,w312],[w0,w1,w269,w2,w15,w295],[w16,w26,w1,w9,w2,w3,w312],[w16,w26,w1,w2,w3,w15,w295],[w16,w47,w35,w2,w15,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 148 [17433069938933866975,2161359119322966931,1105481887721844762,5452782925770978480,1310885114952098321,3508509309043969837,795790618700013747,14076552328477024785,11486981364307271989,8042288823353295894,3706292016742873762,8059177313427025739,2474429686962271028,16497885137876743791,17451187934479663652,37645]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w16,w47,w1,w9,w2,w3,w312],[w16,w47,w1,w2,w3,w15,w295],[w16,w0,w35,w9,w2,w3,w312],[w16,w0,w35,w2,w3,w15,w295],[w16,w14,w0,w9,w2,w3,w312],[w0,w1,w2,w449,w3,w15,w312],[w450,w0,w1,w2,w3,w15,w312],[w0,w1,w9,w2,w324,w3,w312],[w451,w0,w1,w9,w2,w3,w312],[w16,w0,w9,w2,w346,w3,w312],[w322,w16,w0,w9,w2,w3,w312],[w16,w0,w1,w9,w2,w3,w375],[w16,w0,w1,w9,w3,w295],[w16,w296,w0,w2,w3,w15],[w44,w18,w1,w2,w3,w15,w312],[w0,w18,w1,w9,w2,w3,w312],[w0,w18,w1,w2,w3,w15,w295],[w42,w1,w2,w367,w15,w312],[w44,w42,w1,w9,w2,w3,w312],[w46,w42,w1,w9,w2,w3,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 115 [17479301519721411135,9581213642024001314,12733769255706634095,12397209059153613204,857920813861171275,17360227925860070991,5437427448716217275,16999764057441891999,8574430701765881675,1493470489273322315,4008035395319664401,17368397837322125149,3745662624294978568,16139769888676640927,7020859299069232]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w46,w42,w1,w2,w3,w15,w295],[w42,w0,w1,w9,w49,w3,w312],[w42,w0,w1,w2,w3,w15,w307],[w42,w0,w1,w9,w2,w3,w340],[w0,w1,w9,w2,w377,w3,w312],[w289,w42,w1,w9,w2,w3,w312],[w42,w0,w1,w9,w2,w3,w375],[w42,w0,w1,w9,w2,w3,w295],[w42,w0,w1,w9,w3,w295],[w0,w378,w1,w2,w3,w15,w295],[w0,w378,w1,w2,w3,w15],[w296,w42,w0,w1,w2,w3,w15],[w42,w0,w1,w2,w3,w371,w295],[w0,w452,w1,w2,w3,w15,w312],[w14,w43,w0,w2,w3,w15,w340],[w379,w0,w1,w2,w3,w15],[w216,w26,w1,w2,w3,w15,w312],[w26,w1,w2,w19,w3,w15,w340],[w26,w1,w9,w2,w19,w3,w312],[w216,w0,w1,w9,w2,w3,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 117 [8046734276338184239,16091915970220623864,6032940497566629041,1059818174512302495,16986802319759684879,8641016499097902862,10877858923498131599,1801081753407524587,2238215523490810859,14245785789360985425,17696598700288225714,2212695199610068905,17764497499971369457,4674556221934307513,1323445865417138]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w0,w1,w9,w19,w3,w295],[w0,w1,w9,w2,w283,w3,w312],[w47,w1,w107,w2,w3,w15,w312],[w0,w107,w2,w3,w15,w340],[w0,w1,w107,w9,w2,w3,w312],[w0,w1,w2,w367,w15,w340],[w0,w1,w9,w2,w367,w312],[w0,w1,w2,w367,w15,w295],[w0,w1,w9,w2,w284,w3,w312],[w0,w1,w2,w284,w15,w340],[w0,w1,w9,w2,w284,w312],[w0,w1,w2,w284,w15,w295],[w44,w26,w1,w9,w2,w3,w312],[w44,w47,w1,w2,w3,w15,w340],[w44,w47,w1,w9,w2,w3,w312],[w453,w0,w1,w2,w3,w15,w312],[w44,w0,w1,w9,w3,w295],[w0,w454,w1,w2,w3,w15],[w0,w1,w455,w9,w2,w3,w312],[w381,w0,w1,w9,w2,w3,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 179 [16956322384240971443,13220795056789867499,4690149226711447390,1383081935438791135,3684857241047939587,4254506960282395186,8980022892313120267,11483109423139827891,4273410937519823932,13600201526265721803,12902474119571616572,2792759101632671804,12831208109734301172,1102057344818477841,15706782523263758389,3473213864444909429,13297095793620753288,257241613779124]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w381,w0,w1,w2,w3,w15,w295],[w26,w0,w1,w9,w49,w3,w312],[w26,w0,w1,w2,w3,w15,w307],[w26,w0,w1,w9,w2,w3,w340],[w393,w26,w0,w1,w2,w3,w15],[w0,w1,w9,w2,w10,w3,w312],[w383,w0,w1,w9,w2,w3,w312],[w26,w1,w9,w2,w288,w3,w312],[w289,w26,w1,w9,w2,w3,w312],[w26,w0,w1,w9,w2,w242,w312],[w333,w26,w0,w1,w9,w2,w312],[w26,w0,w1,w9,w2,w3,w375],[w26,w0,w1,w9,w2,w3,w295],[w26,w0,w1,w9,w3,w295],[w456,w0,w1,w2,w3,w15,w295],[w457,w0,w1,w2,w3,w15,w295],[w296,w26,w0,w1,w2,w3,w15],[w26,w0,w1,w2,w3,w371,w295],[w458,w0,w1,w2,w3,w15,w312],[w112,w0,w48,w2,w3,w15,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 68 [1059751774079808946,13506017723024194751,11169824334425422332,11478351303016849307,11267652983652663054,13506076434297517468,18011460292147328894,8021568722925909135,863233146444022]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w313,w0,w48,w1,w2,w3,w15],[w0,w35,w2,w49,w45,w15,w312],[w0,w110,w2,w49,w3,w15,w312],[w0,w1,w9,w49,w3,w45,w312],[w0,w1,w2,w69,w3,w15,w312],[w227,w0,w1,w45,w15,w312],[w195,w0,w1,w2,w45,w312],[w112,w0,w35,w2,w15,w312],[w0,w35,w2,w45,w15,w340],[w116,w0,w35,w1,w2,w15,w312],[w0,w35,w1,w9,w2,w45,w312],[w0,w35,w1,w2,w45,w15,w295],[w313,w0,w35,w1,w2,w15],[w0,w110,w2,w3,w15,w340],[w0,w110,w1,w9,w2,w3,w312],[w0,w110,w1,w2,w3,w15,w295],[w0,w110,w2,w385,w3,w15,w312],[w459,w0,w110,w2,w3,w15,w312],[w0,w110,w2,w3,w15,w386],[w0,w110,w9,w2,w3,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 195 [15855750563908797459,12425326572179403437,12964668921607244711,4955257788194078896,12988575645960553668,18143817903764718748,3319451035047339021,3592743782035901519,3613087723610580036,14191160363800328767,807269955009450428,12681004327888129803,2394503004606638833,18092020675518402991,2183139786862185723,7006489356752129521,3214200013052583410,16072817039725517744,2657650838102471393,15979280818584805855,1300241408907254570,2087896225720610598,11177384098915462923,41736347127]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w0,w110,w2,w3,w15,w295],[w384,w0,w1,w2,w3,w15],[w112,w0,w2,w3,w15,w340],[w112,w0,w1,w9,w2,w3,w312],[w112,w0,w2,w460,w3,w15,w312],[w112,w0,w461,w2,w3,w15,w312],[w384,w112,w0,w2,w3,w15],[w112,w0,w9,w2,w3,w312],[w112,w0,w2,w3,w15,w295],[w0,w1,w54,w2,w45,w15,w340],[w0,w1,w9,w2,w3,w45,w340],[w0,w1,w2,w3,w388,w15],[w389,w0,w1,w2,w3,w15],[w116,w0,w1,w9,w3,w312],[w0,w1,w9,w3,w45,w295],[w313,w0,w1,w9,w2,w3],[w296,w0,w1,w2,w3,w45,w15],[w0,w1,w2,w3,w390,w15],[w0,w1,w462,w2,w3,w15],[w0,w1,w2,w463,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 246 [13466289949657406962,2513344910060008905,1423948041660199442,13912484775356117275,18059932856107448833,2079217999239918550,3615351624982192433,12915601402261402051,3612978953175118816,4583275820628496220,4459090793286475258,18294148567762317858,3535928107537133085,8295080389982400348,13766108902552088435,16999686650243264703,8350200863490226039,16101159718004384223,4500720832937836785,12913327525456715253,12810031034338078896,2097845280546533552,17392371759242485233,2158848316602912541,3666437852513027359,3536224118975357713,30]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w0,w27,w2,w3,w15,w340],[w0,w1,w27,w9,w2,w3,w312],[w0,w28,w2,w49,w3,w15,w312],[w0,w28,w2,w3,w15,w340],[w0,w28,w1,w9,w2,w3,w312],[w0,w28,w1,w2,w3,w15,w295],[w46,w0,w1,w9,w49,w3,w312],[w46,w0,w1,w9,w2,w3,w340],[w46,w0,w1,w9,w3,w295],[w46,w296,w0,w1,w2,w3,w15],[w0,w1,w29,w9,w2,w3,w312],[w30,w0,w1,w9,w2,w3,w312],[w30,w0,w1,w2,w3,w15,w295],[w0,w35,w1,w2,w278,w15,w312],[w47,w0,w35,w2,w49,w15,w312],[w13,w47,w0,w1,w49,w15,w312],[w47,w0,w1,w9,w49,w3,w312],[w47,w0,w1,w2,w3,w15,w307],[w227,w47,w0,w1,w15,w312],[w195,w47,w0,w1,w2,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 127 [1383081935354536465,1424301224923212483,14533783529746194214,4392401478467566338,8552234327523581787,14948774331613650419,17617896429316430851,6663341590786570008,13022942213654968156,17704388036172382912,14672479078928330525,8861553319937519887,17058385771965163764,11294100170968710295,1008596171495261372,224076833354996]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w47,w0,w35,w2,w15,w340],[w47,w0,w35,w1,w9,w2,w312],[w47,w0,w35,w1,w2,w15,w295],[w53,w47,w0,w1,w9,w2,w312],[w53,w47,w0,w1,w2,w15,w295],[w13,w47,w0,w1,w2,w15,w340],[w47,w0,w1,w9,w2,w3,w340],[w393,w47,w0,w1,w2,w3,w15],[w464,w47,w0,w1,w2,w15,w340],[w47,w0,w41,w2,w15,w312],[w0,w1,w9,w2,w328,w3,w312],[w289,w47,w1,w9,w2,w3,w312],[w47,w0,w1,w9,w2,w3,w375],[w47,w0,w1,w9,w2,w3,w295],[w47,w0,w1,w9,w3,w295],[w0,w465,w1,w2,w3,w15,w295],[w296,w47,w0,w1,w2,w3,w15],[w47,w0,w1,w2,w395,w15,w295],[w330,w47,w0,w1,w2,w15,w295],[w47,w0,w1,w2,w3,w371,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 130 [4766088529639052322,17294631040598466350,10361599070979870586,18211626908495334650,18208423688971726716,17603602618015911880,2613723552046604333,14646318127152676018,14659267304172571828,16937672124385124107,16954904121919135131,16937676471546802655,18353329477125784845,17784564839644626989,15982091522761527240,1525316058283374367,2794768202607620575,3313526585205326559,60336]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w0,w1,w466,w2,w15,w312],[w31,w0,w1,w9,w49,w3,w312],[w31,w0,w1,w2,w285,w3,w312],[w31,w0,w1,w2,w3,w15,w307],[w0,w1,w2,w3,w15,w467],[w31,w0,w1,w9,w2,w3,w312],[w31,w0,w1,w2,w3,w15,w295],[w32,w0,w1,w9,w49,w3,w312],[w32,w0,w1,w2,w285,w3,w312],[w32,w0,w1,w2,w3,w15,w307],[w0,w35,w2,w49,w3,w15,w340],[w0,w35,w1,w49,w7,w15,w312],[w0,w35,w1,w9,w49,w3,w312],[w0,w35,w1,w2,w3,w15,w307],[w227,w0,w35,w49,w3,w15,w312],[w63,w0,w35,w2,w3,w15,w312],[w195,w0,w35,w2,w49,w3,w312],[w0,w35,w2,w49,w3,w15,w396],[w0,w35,w49,w7,w15,w312],[w0,w35,w9,w2,w49,w3,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 104 [13965712997501291315,15000917860558376444,3183019217749039890,8434670490698446139,16126298462909413583,1853740565094332752,3730403201219104241,16113029178014239551,1359948378740158738,17355704118864048403,18176287195480121276,17875595120314402061,3031731532314955658,1223592473033199839,18176773841982591711,1004321344431787536,16059166953461]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w0,w35,w9,w49,w3,w312],[w0,w35,w2,w285,w49,w3,w312],[w0,w35,w2,w3,w15,w307],[w230,w1,w2,w49,w3,w15,w312],[w247,w1,w2,w49,w3,w15,w312],[w53,w0,w1,w9,w49,w3,w312],[w14,w0,w9,w2,w49,w3,w312],[w14,w0,w9,w49,w3,w312],[w14,w0,w2,w3,w15,w307],[w13,w0,w1,w49,w3,w15,w340],[w0,w1,w9,w49,w3,w340],[w0,w1,w9,w49,w3,w295],[w0,w1,w9,w2,w121,w3,w312],[w0,w1,w9,w2,w3,w307],[w0,w1,w9,w288,w49,w3,w312],[w289,w0,w1,w9,w49,w3,w312],[w322,w0,w1,w9,w49,w3,w312],[w245,w0,w1,w9,w49,w3,w312],[w0,w1,w9,w49,w3,w242,w312],[w333,w0,w1,w9,w49,w3,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 192 [853710386890339983,16132225892299549195,3314388599856562000,11216815402634108674,18018625808389085943,17374447126015286032,12907969839396504109,1234243281620184569,14830242706366451490,18018863612505565917,12853518529667510797,2742122693155005348,1301851104315614394,11989392768222846257,12265006010027646202,13317068922981851871,12374683110746272958,13022010664523858629,13295532483215017195,880603626773041403,13992115512908986232,13167029846540100319,3313042983480651947,12668609456509083411,3517024710135]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w0,w1,w9,w49,w3,w375],[w0,w1,w9,w121,w49,w3,w312],[w243,w0,w1,w9,w49,w3,w312],[w0,w1,w9,w49,w3,w307],[w0,w1,w9,w3,w307],[w0,w1,w2,w121,w285,w3,w312],[w401,w1,w2,w49,w3,w15,w312],[w241,w1,w2,w49,w3,w15,w312],[w0,w1,w2,w285,w3,w307],[w305,w0,w1,w2,w3,w15,w307],[w336,w0,w1,w2,w3,w15,w307],[w296,w0,w2,w3,w15,w307],[w393,w0,w1,w3,w15,w307],[w0,w1,w2,w3,w468,w307],[w123,w0,w1,w9,w2,w3,w312],[w123,w0,w1,w2,w3,w15,w295],[w195,w0,w1,w2,w402,w3,w312],[w0,w35,w2,w402,w3,w15,w340],[w0,w35,w1,w402,w7,w15,w312],[w0,w35,w1,w9,w402,w3,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 205 [11550337371784535808,11869810830574598075,11596860497314635675,207071918983457355,11615591771876735663,12081388904526525151,17075546398380768187,3665851994768116399,14965302856589900456,13471052537402137338,17351017923592714104,3312873805502202669,15876083661878975555,12766607309128970925,1004726220065651595,3665792855247609702,16094507047578643993,1237423074657508658,1322699801115505537,9852622202415943980,3665682925064296472,17730400569652547071,4341412952850957357,3006631326039420403,6980308609395920369,4253756361964458235,4912849137564710927]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w0,w35,w1,w402,w3,w15,w295],[w0,w35,w1,w2,w3,w15,w338],[w195,w0,w1,w402,w3,w312],[w0,w1,w402,w3,w15,w396],[w0,w35,w402,w3,w15,w340],[w0,w35,w1,w339,w402,w3,w312],[w0,w35,w1,w402,w3,w15,w338],[w332,w0,w35,w1,w2,w3,w312],[w227,w0,w1,w2,w3,w15,w396],[w227,w0,w35,w2,w3,w15,w340],[w227,w0,w35,w1,w7,w15,w312],[w227,w0,w35,w1,w9,w3,w312],[w12,w227,w0,w35,w1,w3,w312],[w227,w0,w35,w1,w3,w15,w295],[w332,w227,w0,w35,w1,w3,w312],[w404,w227,w0,w35,w1,w3,w312],[w227,w0,w35,w1,w3,w15,w341],[w227,w0,w1,w3,w15,w396],[w227,w0,w35,w3,w15,w340],[w227,w0,w1,w3,w15,w340]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 183 [3311746902262033904,2144828036986411876,1005502143140020959,13147183748468649862,18357871397959873221,16106048689921209283,6980495804674455874,4818765899375786760,16119559527688580600,18033221716438546242,10330205170966781875,1316403777717415421,16122028796497642207,14119157424601300802,7092558282090498246,17533322092318948415,16072697324990580013,17492635021820690242,3310256974349787040,4253459491698111749,3311751369027834591,3314209438481570788,17893610392469430117,17821552575992141101,17563003766101434162,14875368420531733805,5971666740481609540,17114891123063860729,16108290846541214860,4928185318578715218,14899110741901469894,970456]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w0,w405,w35,w1,w2,w3,w312],[w195,w0,w1,w2,w3,w396],[w195,w0,w35,w2,w3,w340],[w195,w0,w35,w1,w2,w7,w312],[w195,w0,w35,w1,w2,w3,w295],[w195,w0,w1,w2,w3,w340],[w0,w35,w1,w2,w7,w15,w396],[w0,w35,w1,w9,w2,w3,w396],[w0,w35,w2,w52,w15,w340],[w0,w35,w1,w9,w2,w52,w312],[w0,w35,w1,w9,w2,w3,w340],[w406,w0,w35,w2,w3,w15],[w0,w35,w2,w7,w15,w340],[w5,w0,w35,w2,w15,w340],[w0,w35,w9,w2,w3,w340],[w393,w0,w35,w2,w3,w15],[w0,w35,w2,w15,w340,w469],[w398,w0,w35,w1,w2,w15,w312],[w0,w35,w1,w9,w2,w7,w312],[w5,w0,w35,w1,w9,w2,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 230 [15361198431300662799,15361211268185009653,7885065462448715844,7369125825766834911,7543402885534869702,18284424132045959270,17384702703818499117,7873528130855437869,16137573910312865676,4306617658442198080,3311212333452251871,3679834920532001092,2751123999894344467,3904051120577204472,7393673895903678259,3312622747183900228,2679065136603520838,17667048917267014367,4089569878752768717,16365672238314299788,4818717658248618994,3311046582071471613,7124473668638617414,14280346395539287545,11196856559314901811,7364346045266828066,1613931580736903987,12759563142625943318,7362817024301862399,8133223055765999856,3346677]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w0,w35,w1,w2,w304,w3,w312],[w0,w1,w9,w2,w304,w3,w312],[w0,w1,w2,w304,w3,w312],[w412,w0,w1,w9,w2,w3,w312],[w0,w35,w9,w2,w346,w3,w312],[w322,w0,w35,w9,w2,w3,w312],[w0,w35,w1,w9,w2,w242,w312],[w333,w0,w35,w1,w9,w2,w312],[w0,w35,w1,w9,w2,w3,w375],[w0,w35,w1,w9,w2,w3,w295],[w0,w35,w1,w9,w3,w295],[w0,w470,w1,w2,w3,w15,w295],[w292,w0,w35,w1,w2,w3,w15],[w292,w0,w1,w2,w3,w15,w295],[w292,w0,w1,w2,w3,w15],[w296,w0,w35,w1,w2,w3,w15],[w0,w35,w1,w2,w3,w371,w295],[w36,w0,w1,w9,w2,w3,w312],[w36,w0,w1,w2,w3,w15,w295],[w0,w1,w9,w3,w52,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 221 [16075086430458477375,3312506239357681250,13939449018593783798,5698449062939719346,8277376619060900856,5129022935640831667,17830559508958900959,4586685294897497901,17297045097488495307,7124649727992252205,16658235312962146059,7124678315334622976,3310184067306565113,265720271904890790,17567243481710982459,6606869666801403693,16135185748127059611,14923512373305065266,16079871569448339318,12686150728967648882,3310404885565887668,3313931203591927064,8768362030256573415,17330660568795939551,15781093257480560480,16135381713464024768,17487902722449339522,17028913938835855405,6568362477580318033,1278672369371766572,4249919651596305119,18051235804998121423,17090072860404557869,1161087818756214765,13742576949054618661,6655202091684558708,91707255]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w230,w1,w2,w3,w15,w340],[w230,w1,w9,w2,w3,w312],[w230,w1,w2,w3,w15,w295],[w247,w0,w1,w9,w2,w3,w312],[w247,w0,w1,w2,w3,w15,w295],[w247,w1,w2,w3,w15,w340],[w247,w1,w9,w2,w3,w312],[w247,w1,w2,w3,w15,w295],[w53,w0,w1,w9,w2,w3,w340],[w53,w0,w1,w9,w3,w295],[w0,w1,w2,w3,w327,w15],[w53,w296,w0,w1,w2,w3,w15],[w128,w1,w2,w3,w15,w340],[w128,w1,w9,w2,w3,w312],[w128,w1,w2,w3,w15,w295],[w129,w0,w1,w9,w2,w3,w312],[w129,w0,w1,w2,w3,w15,w295],[w129,w1,w2,w3,w15,w340],[w129,w1,w9,w2,w3,w312],[w129,w1,w2,w3,w15,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 228 [12891604500193682978,17883228433887775993,3005881369325411851,11171510884343321311,16074769772400778076,2468580823189623442,13380837904580009766,3310392831945018864,16103099720340266809,3310746716371383954,13099201733112667001,4339550282793820713,661464784232547599,272301948543360887,16093347991724164956,3312244382371903634,5777540491877140377,3311769821211929691,10583231722733028745,18095385868263566833,1231119996706099505,12442507054253420851,3313121965597527859,1347504040945431481,14496521582827200811,16802365691550307123,18416027228674528321,11736254791547488813,5420695630494969329,3691313373311349011,4371]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w14,w349,w0,w2,w3,w15,w340],[w14,w0,w9,w2,w3,w340],[w393,w14,w0,w2,w3,w15],[w464,w14,w0,w2,w15,w340],[w0,w1,w9,w2,w348,w3,w312],[w14,w0,w9,w2,w346,w3,w312],[w322,w14,w0,w9,w2,w3,w312],[w14,w0,w1,w9,w2,w3,w375],[w14,w0,w1,w9,w3,w295],[w349,w0,w1,w9,w2,w3,w340],[w12,w349,w0,w1,w2,w3,w340],[w349,w0,w1,w2,w3,w15,w307],[w0,w1,w2,w471,w15,w340],[w414,w0,w1,w9,w2,w3,w340],[w12,w414,w0,w1,w2,w3,w340],[w414,w0,w1,w2,w3,w15,w307],[w472,w0,w1,w2,w3,w15],[w238,w0,w2,w3,w15,w340],[w38,w1,w2,w3,w15,w340],[w39,w1,w2,w3,w15,w340]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 145 [16083301755151725366,16361915249323554210,1306842334698355122,11599352852587164433,16071708729860399947,3796995042349807522,17635740529837411915,11736107347186018605,5717823050880844982,8410273817266795698,3312455524540125050,1234568533027360650,11736243268108882194,11181412146839432697,12804792437680224697,2443254277881402161,8190349860]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w0,w41,w2,w3,w15,w340],[w0,w1,w2,w3,w394,w15],[w0,w1,w9,w2,w288,w3,w340],[w289,w0,w1,w9,w2,w3,w340],[w322,w0,w1,w9,w2,w3,w340],[w0,w1,w9,w2,w3,w242,w340],[w333,w0,w1,w9,w2,w3,w340],[w0,w1,w9,w2,w3,w407],[w399,w0,w1,w9,w2,w3,w340],[w399,w0,w1,w9,w2,w3],[w0,w1,w9,w3,w340,w307],[w393,w0,w1,w9,w2,w3],[w0,w1,w9,w2,w473,w3,w340],[w464,w0,w1,w9,w2,w3,w340],[w393,w0,w474,w1,w2,w3,w15],[w393,w475,w0,w1,w2,w3,w15],[w393,w0,w1,w476,w2,w3],[w12,w0,w1,w2,w473,w3,w340],[w415,w1,w2,w3,w15,w340],[w416,w1,w2,w3,w15,w340]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 169 [2587369492803520066,9375117295139291871,12262725559506879928,10068553199829885663,4441358018650533765,3313139914780323319,14608458603884270518,4304237184815434674,17886095104925117944,9629504995539329581,13436950044759174648,3313145911331957691,4304239098165071082,12881081891267481080,11736230492897052729,4067739185305038335,14095004001849849868,7071586059774123906,4799466880039005682,12838405674566100514,553]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w12,w464,w0,w1,w2,w3,w340],[w417,w0,w1,w9,w2,w3,w312],[w417,w0,w1,w2,w3,w15,w295],[w418,w1,w2,w3,w15,w312],[w238,w0,w1,w9,w2,w3,w312],[w0,w1,w9,w3,w7,w295],[w0,w41,w2,w3,w15,w477],[w136,w0,w1,w2,w3,w15,w295],[w5,w0,w1,w9,w3,w295],[w0,w350,w1,w9,w2,w3,w312],[w280,w0,w1,w9,w2,w3,w312],[w0,w1,w9,w288,w3,w295],[w0,w1,w9,w2,w419,w3,w312],[w0,w1,w478,w9,w2,w3,w312],[w0,w334,w1,w9,w2,w3,w312],[w289,w0,w1,w9,w2,w299,w312],[w0,w1,w9,w2,w299,w312],[w289,w0,w1,w9,w2,w335,w312],[w0,w1,w9,w2,w335,w3,w312],[w0,w1,w9,w2,w335,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 160 [17663363115094487775,1419442277842106125,17420791641593818609,8336971374404848429,8086014631798587063,4764417365092671344,12901474289584575110,3823357395513425598,14218710523253116928,13456949660962110210,4102780269867255028,17635742882723747307,10028936837461106668,3311684349689705183,3311758721565302939,16126171104697049026,3310340037402164146,11821381273862933458,13382388216042831371,3314283050315935968,14696386862732266466,14685107184946175790]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w289,w0,w1,w9,w3,w295],[w351,w0,w1,w9,w2,w3,w312],[w0,w1,w2,w346,w3,w242,w312],[w0,w1,w9,w346,w3,w295],[w0,w1,w9,w2,w420,w3,w312],[w352,w0,w1,w9,w2,w3,w312],[w0,w1,w9,w2,w421,w3,w312],[w322,w0,w1,w9,w2,w3,w479],[w322,w0,w1,w9,w3,w295],[w422,w0,w1,w9,w2,w3,w312],[w0,w400,w1,w9,w2,w3,w312],[w480,w0,w1,w9,w2,w3,w312],[w0,w1,w9,w3,w242,w295],[w333,w0,w1,w9,w3,w295],[w296,w0,w1,w9,w2,w3],[w353,w0,w1,w9,w3,w295],[w0,w1,w9,w3,w295,w427],[w431,w0,w1,w9,w3,w295],[w358,w0,w1,w9,w3,w295],[w0,w370,w1,w9,w3,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 369 [16981717348957396736,8985489928932534000,6895820180639560415,7998651367728477559,877633133367799291,14042034179283889648,18104255195259264770,1059681487321779075,12273643185556686000,17631596676660265669,6489330431697570861,5489307595622998239,10067448281613333916,14042201558150508421,3312251784252403717,6323862081157657964,21126564930220255,16138356219835216607,18069249887980968130,18227680687526231085,14041973826434999007,8917935951373351437,17867800556440780471,66478634650029101,6147429369308541040,16094998565666266268,11263503173864962930,17708297630658393500,16068851234733241133,13527505229996511442,2185148747285355450,8445715318162861146,6291622145757762741,3311647569315287775,8641083104895821117,8914799920168662507,8562151432880868283,11275263950116606687,3312322160994113399,13631823749586280349,8464316812167519351,8464371269797377515,6291622197297370293,18243508056260268767,13525644897553396197,6137374174274934027,89460411]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w0,w1,w9,w3,w295,w307],[w296,w0,w1,w9,w3,w295],[w296,w0,w1,w9,w3],[w323,w0,w1,w9,w3,w295],[w0,w1,w9,w395,w3,w295],[w0,w1,w9,w3,w295,w481],[w330,w0,w1,w9,w3,w295],[w424,w0,w1,w2,w3,w15,w295],[w425,w0,w1,w2,w3,w15,w295],[w353,w0,w1,w2,w3,w15,w307],[w296,w353,w0,w1,w2,w3,w15],[w353,w0,w1,w9,w3,w15,w295],[w61,w353,w0,w1,w3,w15,w295],[w353,w0,w1,w2,w395,w3,w15],[w355,w0,w2,w3,w15,w295],[w0,w1,w2,w430,w15,w295],[w432,w0,w1,w2,w3,w15,w295],[w433,w0,w1,w2,w3,w15,w295],[w358,w0,w1,w2,w3,w15,w307],[w296,w358,w0,w1,w2,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 297 [16348063546245108447,13471850794605000560,16101181067119222613,13527539803962110946,6786349958449589077,17822156944687162079,11398039885237812781,2185570409924787125,11910696233121591130,14856806440487281375,1005898914381816543,18366488131845094103,17434242363793538605,5949246288640837661,16093882701068088031,14580688427790758129,9430442799176363506,17720589166931271587,5427667542115482669,3310215192741499125,16099574773239177099,16091550781973486802,15194871387155984866,17822843062349421648,5787221554315501613,3311569165614881838,13239258505332619119,17500836200841594043,16957632167193668039,17500881696723628767,17500800956583163226,11266252569466318332,8453361153218719223,17497292818705724853,15782054497664843053,15209414758757454043,1306657501891866097,2393033994304602897,17330097455097032977,16140107212048555309,345759489296]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w358,w0,w1,w9,w3,w15,w295],[w61,w358,w0,w1,w3,w15,w295],[w0,w370,w1,w9,w3,w15,w295],[w305,w0,w1,w2,w3,w15,w295],[w0,w1,w2,w3,w371,w307],[w319,w1,w2,w3,w15,w295],[w300,w0,w1,w2,w3,w15,w295],[w300,w1,w2,w3,w15,w295],[w0,w1,w2,w310,w15,w295],[w0,w302,w1,w2,w3,w15,w295],[w0,w302,w1,w2,w15,w295],[w296,w0,w1,w2,w395,w3,w15],[w330,w296,w0,w1,w2,w3,w15],[w296,w0,w1,w2,w3,w371],[w296,w0,w319,w1,w2,w3,w15],[w296,w319,w1,w2,w3,w15],[w296,w300,w0,w1,w2,w3,w15],[w296,w300,w1,w2,w3,w15],[w296,w0,w1,w2,w3,w310,w15],[w296,w0,w1,w2,w310,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 193 [12880536668008725936,13065260152768376309,1346905146053409675,3698830645664806161,17392389327569155409,6260811624130875767,6652121562511962419,2257730662559113951,9158319290447878925,16077918784118251289,3573656818506658563,17655200503714471697,2378990584669249069,5868258441300012113,16508647966330738718,10311975960567239363,3537581764063190808,16347887783739126033,9869924316823286619,9240807878270466545,12699581418789802769,3881590462706946975,1239019785593553887,16095111977314812895,221154]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w296,w0,w302,w1,w2,w3,w15],[w296,w0,w302,w1,w2,w15],[w0,w1,w9,w395,w3,w15,w295],[w437,w0,w1,w2,w3,w15,w295],[w439,w1,w2,w3,w15,w295],[w440,w0,w1,w2,w3,w15,w295],[w440,w1,w2,w3,w15,w295],[w0,w441,w2,w3,w15,w295],[w0,w329,w1,w2,w3,w15,w295],[w0,w329,w2,w3,w15,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 441) (nx := stop_x_5) (decHints stop_P 109 [17144425343795987423,10393728570612383567,3310458004047594463,6759971154845176803,5905027653355570143,4463752423782734595,3005525545081750880,2994658400334836053,6654898440534164447,17500808180304847515,986388739327745115,13847991400877190235,1431864572310183835,17500808189216743201,5845762661469]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)))) ++ (((stop_d_6_13 ++ (stop_d_6_14 ++ stop_d_6_15)) ++ (stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18))) ++ ((stop_d_6_19 ++ (stop_d_6_20 ++ stop_d_6_21)) ++ ((stop_d_6_22 ++ stop_d_6_23) ++ (stop_d_6_24 ++ stop_d_6_25)))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_13 (LevelN_append stop_l_6_14 stop_l_6_15)) (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18))) (LevelN_append (LevelN_append stop_l_6_19 (LevelN_append stop_l_6_20 stop_l_6_21)) (LevelN_append (LevelN_append stop_l_6_22 stop_l_6_23) (LevelN_append stop_l_6_24 stop_l_6_25)))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 510 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w16,w6,w1,w2,w3,w15,w312],[w6,w0,w1,w2,w445,w3,w15,w312],[w362,w6,w0,w1,w2,w3,w15,w312],[w364,w0,w1,w2,w3,w15,w312],[w366,w0,w1,w2,w3,w15,w312],[w6,w0,w1,w2,w3,w15,w363],[w6,w1,w4,w2,w3,w15,w312],[w6,w1,w2,w19,w3,w15,w312],[w44,w6,w1,w2,w3,w15,w312],[w6,w1,w2,w3,w45,w15,w312],[w46,w6,w1,w2,w3,w15,w312],[w6,w0,w1,w2,w49,w3,w15,w312],[w6,w0,w35,w2,w3,w15,w312],[w14,w6,w0,w2,w3,w15,w312],[w6,w0,w1,w2,w3,w15,w340],[w6,w0,w1,w9,w2,w3,w312],[w6,w0,w1,w2,w3,w15,w295],[w26,w1,w4,w2,w3,w15,w312],[w0,w1,w4,w2,w3,w15,w340],[w160,w0,w1,w2,w3,w15,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 510) (nx := stop_x_6) (decHints stop_P 647 [3457376024200445341,1231278845400653334,4254413119978076943,1004336901099833359,2368800155814034744,11677253501892747079,7369599782438697759,16624485382507899744,1953261407677644896,1293067751979764838,13678271093959655647,4268012755874273503,13170427123752175200,14181752742946851217,8650847671413216871,7377203818948064031,2097948597971532603,17731025445244170815,3400488843060688002,1004691030923015161,3391563749891610264,4539675888906145274,2053887183626225587,4896646506912990401,1006483871806988511,17600370816141234546,2368687464605053453,4920116640462672198,3112939579648193404,13814016765607261227,18091518234743274319,17316336150398350911,5656766829834592101,15294434477401176980,1295704393627288600,17689933707308151524,10439072416955103245,15240426905390358289,3109654609997534455,16079647435022794639,12989721313839293584,10935274888835126783,11053635032568428351,16073741774014327803,10439090099148682896,2661943763035015447,6996782784437588191,868219609048374150,1511858591968196200,10439227332432558433,15344258022162961659,18311356740287797744,795749481671765217,18138844886121536543,17423036775928153425,9180020695398768411,9654415246556615157,2275991609768030431,2289505500506085333,3110599011331986933,12696195104168588720,16072884669583920573,3652721335989958785,17532346159651059187,18267127614180249463,1008067414886997895,17978142078652178425,4806108808128952589,724504216758156062,17588264172776190623,6562050120541659425,1981795801572334385,12324868596155226897,7726779628308769553,3117646602328619790,230725588130182187]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w1,w373,w2,w3,w15,w312],[w0,w1,w4,w9,w2,w3,w312],[w0,w1,w4,w2,w3,w15,w295],[w16,w0,w1,w2,w267,w3,w15,w312],[w0,w1,w2,w267,w3,w15,w312],[w16,w0,w1,w251,w2,w3,w15,w312],[w16,w0,w1,w2,w360,w15,w312],[w0,w1,w2,w360,w15,w312],[w16,w0,w1,w269,w2,w15,w312],[w0,w1,w269,w2,w3,w15,w312],[w0,w1,w269,w2,w15,w312],[w16,w26,w1,w2,w3,w15,w312],[w16,w47,w1,w2,w3,w15,w312],[w16,w0,w35,w2,w3,w15,w312],[w16,w14,w0,w2,w3,w15,w312],[w16,w0,w1,w2,w3,w15,w340],[w16,w0,w1,w54,w2,w3,w15,w312],[w5,w16,w0,w1,w2,w3,w15,w312],[w16,w0,w1,w9,w2,w3,w312],[w16,w0,w1,w2,w3,w15,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 510) (nx := stop_x_6) (decHints stop_P 672 [1302596797124513092,13164040418401207313,17724475003206638342,13912922031578652895,5472380761889612529,11465042301735231260,13884808065988145155,13763264411600632657,12919427604093210101,135436922937610514,1214805322413633585,68451674419491614,18325117174157594897,4272087417568983565,1255370226548781227,1239359575775949227,12683178553382222651,4259016680383361974,7130345130944688555,1429824595768439057,5171284176118071725,1712239362555244817,1005595802507240180,13308744604977067162,1245703652818083656,1480296799831069901,10068375245949964564,1007358107243547426,1007910849971346570,2932151985860938682,1781104457510883789,4473148915340746319,1428941877491799951,1302606014437999203,76626318414949396,8976156497095453547,1005885176567167356,4904780363858853322,1449663527840420940,15077229204087063745,14540449676036870419,17570724784834968727,1328311892361231771,4400366248945033439,2614499971799616324,4941737849526567563,16865403841297643087,14395403451067791740,7113311551881382695,15562120245021742148,8975868530633187551,2468688533691253862,1460414861768045238,1949485171606298177,1231648603757213519,4688576163940996857,1252336301092450201,17947129228744659803,1232597732837869673,12335697002788656148,2238675053320344111,5519363244916806580,5726872404703181583,17345824710334853128,13384445333528841159,8714959831818286011,8046432763472508495,1584070377619002102,2274563085792965811,6480989097691190017,17378051829268152943,17579786720607825718,4813469681404685]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w18,w1,w2,w3,w15,w312],[w44,w42,w1,w2,w3,w15,w312],[w46,w42,w1,w2,w3,w15,w312],[w42,w0,w1,w2,w49,w3,w15,w312],[w42,w0,w1,w2,w3,w15,w340],[w42,w0,w1,w9,w2,w3,w312],[w42,w0,w1,w2,w3,w15,w295],[w482,w0,w1,w2,w3,w15,w312],[w146,w0,w1,w2,w3,w15,w312],[w14,w43,w0,w1,w2,w3,w15,w312],[w43,w0,w1,w2,w3,w15,w340],[w26,w1,w2,w19,w3,w15,w312],[w216,w0,w1,w2,w3,w15,w312],[w0,w1,w2,w19,w3,w15,w340],[w0,w1,w9,w2,w19,w3,w312],[w0,w1,w2,w19,w3,w15,w295],[w0,w1,w2,w283,w3,w15,w312],[w0,w1,w107,w2,w3,w15,w312],[w0,w1,w2,w367,w15,w312],[w0,w1,w2,w284,w3,w15,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 510) (nx := stop_x_6) (decHints stop_P 723 [13371744935304964877,12880224233490185111,4268012755935235575,14321922265418216112,17775953512922243510,12876095099181701917,1005447438457109314,17901583411122012258,4954270198991649549,2184168369271417643,1006923450347729375,11092674978572722075,6998329547231572191,868219609048374150,1511858261279831656,16937464856606465889,5758711913499393807,126820991678422122,13835553720812827072,11669866521428013233,14379727649651904443,2157726076026756593,11677263873710051275,15346754317500873071,5752492837091736479,411429524701622557,12744020405260329515,11487589677702427314,1266904246635926204,16139509063982119503,18149419499362579905,14992390779299602416,658194785974094523,13167295993645919083,16169612156869042609,7732124282018145201,2179744104177578091,8863554786402099353,13094278266359847188,9288027618088093797,1147772442404768758,3133181532882869901,17492226388519779115,13381110247439213581,12798423323024798249,1923384121782767850,483768563301190433,8910074080071979291,18011232874544808881,17908625779509805279,4089650085387968312,3514708625420593518,7956010592898060,16280577647458648123,16085450508036156475,20534136552818624,3835724738268804495,1563656965312229379,3458844709500432731,1949408668869141147,3110582170372021009,10308241484131407382,12694287922003447285,1230638750663116470,10322740363063374251,1923336859958317334,1947444756218161979,17596016802996886289,13563500381814932658,13569288265243175092,13563500383559624719,13567898482545666228,12397838093272426511,18143821403575231164,17560339732666039309,12837706625686744077,14185496634923858984,4254099862936709444,16114991883456656048,7740284455016316096,14670419374830436784,553844455439]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w1,w2,w284,w15,w312],[w44,w26,w1,w2,w3,w15,w312],[w44,w47,w1,w2,w3,w15,w312],[w44,w14,w0,w1,w2,w3,w15,w312],[w44,w0,w1,w2,w3,w15,w340],[w44,w0,w1,w9,w2,w3,w312],[w44,w0,w1,w2,w3,w15,w295],[w21,w0,w1,w2,w3,w15,w312],[w0,w23,w1,w2,w3,w15,w312],[w8,w0,w1,w2,w3,w15,w340],[w0,w1,w455,w2,w3,w15,w312],[w381,w0,w1,w2,w3,w15,w312],[w0,w1,w2,w24,w3,w15,w312],[w26,w0,w1,w2,w49,w3,w15,w312],[w26,w0,w1,w2,w3,w15,w340],[w26,w0,w1,w9,w2,w3,w312],[w26,w0,w1,w2,w3,w15,w295],[w0,w48,w1,w2,w3,w45,w15,w312],[w0,w1,w2,w49,w3,w45,w15,w312],[w0,w35,w1,w2,w45,w15,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 510) (nx := stop_x_6) (decHints stop_P 695 [4957544769828729316,17560581750021999801,14669513486845594496,17002135396228645087,14644522828032380731,14703686246035606331,1005354613168917451,4268146894795754476,2323999230558779407,1005466289056990272,4934608477587907620,8898158054404387503,14018341982296327823,4774061071055069415,935830354346851060,16076932275676172511,15675657154035167457,6595582971302710783,17446441060989447955,9443498907259187908,5207149849525797087,14335731691098944431,266504984227356475,11813980575181257531,607918833234829247,229748507793096763,12817277653487729454,12911185864594665749,1275047400954665721,2177976060426269105,9068845573207088896,2741208588295711659,13411462520665190546,676067895093697387,12682895398602147424,12712372356036780722,9477227412769392321,6574843699736763227,14467893529900181518,1157215380587019992,5382841327921926589,17415720683432509729,69281412286463517,3101496560195421885,11669215519837980961,12992821455576217275,16090831462808839247,145306261395469520,12912289737855786811,12875801449539015603,7789827362236313603,14936117525182919089,2453699792936439281,13891390384681541910,4766008588271425152,16108845837284066338,17343566544768792528,17315810580151525137,266750368025652765,7274649690318380060,2029711039970276047,1004811846841797387,17735001544667029389,16072519266505584157,2453631868003734001,3099374149348433423,17782118633871093803,3142275825322118941,16095616529992919842,1005131609571979761,16085996748858777501,17473717996389910992,8979929126800324133,16425119451482021675,9213258830625163919,4924109928599100193,10037274233295086228,12618510307342173372,6697485976937894212,18289363814561319746,3310580139490861000,80]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w110,w1,w2,w3,w15,w312],[w0,w110,w2,w3,w15,w312],[w112,w0,w1,w2,w3,w15,w312],[w112,w0,w2,w3,w15,w312],[w0,w1,w2,w3,w45,w15,w340],[w0,w1,w54,w2,w45,w15,w312],[w116,w0,w1,w2,w3,w15,w312],[w0,w1,w9,w2,w3,w45,w312],[w0,w1,w2,w3,w45,w15,w295],[w313,w0,w1,w2,w3,w15],[w0,w1,w27,w2,w3,w15,w312],[w0,w28,w1,w2,w3,w15,w312],[w0,w1,w2,w118,w3,w15,w312],[w46,w0,w1,w2,w49,w3,w15,w312],[w46,w0,w1,w2,w3,w15,w340],[w46,w0,w1,w9,w2,w3,w312],[w46,w0,w1,w2,w3,w15,w295],[w0,w1,w29,w2,w3,w15,w312],[w30,w0,w1,w2,w3,w15,w312],[w0,w1,w2,w278,w3,w15,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 510) (nx := stop_x_6) (decHints stop_P 940 [2462134971471309693,13164300034282011312,1953273310524873478,13990147528889146870,2738996879538171242,16203793326919442278,3117251990590074353,2750365339025031860,7638913560086536882,206926836009446434,16130928670361384491,2800146113709661186,2965917282727690975,1279289138836809262,12835217917774336381,1953172916938195224,1253110632384622865,1004741550784622891,13916421928077955374,17370929317867007261,12768072240504716813,1230290934872872882,1153730243068041935,3310449057630896557,2934010184302309681,2076924356385551026,12527041401955332785,2003852098019581869,1234702254785748941,17447595591311891666,16079577302169690657,2476962400202528258,1728941593939284703,868211911117908402,10560080352480457256,16108121649845062601,13586159556686116370,11172036205868719036,1273114286151666587,12685446678274122411,3538451825213630128,12876556252475001585,3153289618681296824,17524544888255798283,10307363018809023589,17345335646834454714,15632198605497679917,792827177499754095,3310339996262641710,16193175906795625377,14705061177999440976,10314001956454757881,1305202624479551276,144849460750630130,11194993959018809779,2453825936171975202,12763809026309755615,10156163814317514514,1421078166274784017,1228347666478207506,10050674526539971371,16080978906919414562,2400469147537054193,14101378124413256075,13177777825832316413,10167106030842751155,1302684992391680015,14606213364776578545,12759173194721514003,1108756187846946289,773123947268324672,1592874274928796220,2479705600803191327,16091974953739673382,12991838148591745248,1923507131684991043,12691710207541240371,1232586304734539776,14950618984018014491,1308030888542141900,2559208831071625951,2612669597526819368,3220035191203619394,17343963456315657115,49733112911909421,16093601222025284363,850319075898866865,16787056826824261071,442160978198473143,17442758960426917923,11686262838928166866,2461698549424807067,16253791409173680817,2383481525283527345,17073622351870651137,7096313362775859423,10526612975960927133,7762551087529637552,5743350851132136219,16000722277824370278,12875826704436503263,2512756467492064755,4308709759826212814,4254970305568256782,13956773353523707963,6934]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w47,w0,w1,w2,w49,w3,w15,w312],[w47,w0,w35,w1,w2,w15,w312],[w53,w47,w0,w1,w2,w15,w312],[w47,w0,w1,w2,w3,w15,w340],[w47,w0,w1,w54,w2,w15,w312],[w13,w47,w0,w1,w2,w15,w312],[w47,w0,w1,w9,w2,w3,w312],[w47,w0,w1,w2,w3,w15,w295],[w221,w0,w1,w2,w3,w15,w312],[w67,w0,w1,w2,w3,w15,w312],[w0,w48,w1,w2,w3,w15,w340],[w31,w0,w1,w2,w49,w3,w15,w312],[w31,w0,w1,w2,w3,w15,w312],[w32,w0,w1,w2,w49,w3,w15,w312],[w0,w35,w1,w2,w49,w3,w15,w312],[w0,w35,w2,w49,w3,w15,w312],[w53,w0,w1,w2,w49,w3,w15,w312],[w14,w0,w2,w49,w3,w15,w312],[w0,w1,w2,w49,w3,w15,w340],[w0,w1,w49,w3,w7,w15,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 510) (nx := stop_x_6) (decHints stop_P 639 [12319529400169312315,1084796559040577391,4700994165838696413,17718306204869935385,14647055382187625542,4840803025804276447,3665682766496444228,3310973518303065157,17601361439991324531,1234624146902892301,4766103690387986812,10605402012906630644,5202649403761905887,2447162586098861839,10106678181771551225,17974419302681752287,18433056313504358330,15217092902606455597,14671809215392881609,17636356402040248590,13243094986092408589,16087118126551875820,14973550334392974898,18135938485929688247,14923815407588179725,2086061564475863502,11257680555346180864,17419996884698132933,17356622322949889036,7146642996636888568,15632240267266372319,17356613676655492573,17938082662300040376,2490224481803383853,17487533484592271659,16099361700112609392,12838526254230713410,14957349327161205282,17456761172024110591,16118116929832464141,4818794200960981744,12614011097435090422,12685156607664827136,12723845395815015498,10664636184050468534,18238087738492575795,483767526904343467,16155368438954224667,9476279389545575299,9814247516974740270,11830376886369957979,18177337126406537951,12735524074299692301,1947444758366653114,12759174606460477204,3311350533453235123,5827644921195061220,3310236844143276361,5827417322304888597,10516201718622915254,17356649960343363807,2157529142164532735,16088050174134718208,527730366638390001,11597084535346769392,18442486374616093407,18320380433769952525,18181839909726172461,13383026426804101024,3006733178215932441,17321652383531356895,2242563551108470317,15779980954088498169,12761717763927513522,1324303583714155194,2314273389526908479,1297563496693916383,4689763297397969171,12769162844032868113,6716664605088005051,716412870240723679,869413259768304153,122085037652949004,4590625965180530160,4265818878676558846,16409633473372074937,266558860296192816]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w13,w0,w1,w49,w3,w15,w312],[w0,w1,w9,w2,w49,w3,w312],[w0,w1,w9,w49,w3,w312],[w0,w1,w2,w49,w3,w15,w295],[w0,w1,w2,w121,w49,w3,w15,w312],[w0,w1,w2,w121,w3,w15,w312],[w243,w0,w1,w2,w49,w3,w15,w312],[w0,w1,w2,w285,w49,w3,w312],[w0,w1,w2,w49,w3,w15,w307],[w0,w1,w2,w3,w15,w307],[w123,w0,w1,w2,w3,w15,w312],[w0,w35,w1,w2,w402,w3,w15,w312],[w0,w35,w1,w402,w3,w15,w312],[w227,w0,w35,w1,w2,w3,w15,w312],[w227,w0,w35,w1,w3,w15,w312],[w227,w0,w1,w3,w15,w312],[w195,w0,w35,w1,w2,w3,w312],[w195,w0,w1,w2,w3,w312],[w0,w35,w1,w2,w3,w15,w396],[w0,w35,w1,w2,w52,w15,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 510) (nx := stop_x_6) (decHints stop_P 776 [17428995468025619168,3314156624008933347,11212796531453321062,14101824052645835696,3313614544340959233,360814889663181622,16089954347176176640,834905328924493922,12950772389367855883,7124423716888768747,16116874733718744571,3665873998217801810,16201187261449718689,7124603706969239025,13508034686867398562,134914603596570382,5404445855206006534,11705664199546991327,10517157334783062751,5452658177636397791,6557288413562534475,44773605365100544,12754203365454381915,12803974592479629849,13407175416028574181,11174036703775075098,11212678971260067601,12333868206655226548,4299689335964342545,11200485230213282713,7825878493135114651,17830559139275447054,2241010349294454573,3088837208721799961,5961488078659483,17294123720095301676,7771838583190585569,3310675536479706880,16073844246855094679,12726909874062340690,3694972553121183157,8277476554870660883,13527609002089894169,17884790617412006161,3312429538734973514,3310679794342891943,9611489823689989989,9407020023940219345,8277535910793502595,14102756120008194181,9372316405239066096,7401399844970853087,2598642109692838130,1232586304726580546,18407020112654919195,13155047430374260765,12791031301569187322,3030647731435569395,5201087164367143647,17390383837806981935,5061034627868590109,1076606517362574948,8659845043351400342,1108932805493745679,10810343346826911224,10629303702280597990,7380136309521285855,17966844591331783756,17310904710434113581,14808643774833487629,9430511428843154942,10583205334444335007,12336202639812644546,10583353033786610399,4931095876619283955,6984438748610315366,2228271561910447104,2228289154096457366,5444654339192836064,10849996968746495481,1075385241676202464,6986788493467763168,7225631074951552875,3310571097000657990,10583290678219925112,7594921846354265706,17998967922152890142,7225468141238147373,4840799248424124896,18216156047257640652,7056234481317636397,3311190683678959172,1626608535011212168,2158945782344046177,3310624854592643008,17564686317221189285,18159040407348574509,1929336297908234285,1886429769241814700,3593905430593507601,17]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w0,w35,w1,w2,w3,w15,w340],[w0,w35,w2,w3,w15,w340],[w0,w35,w1,w2,w7,w15,w312],[w5,w0,w35,w1,w2,w15,w312],[w0,w35,w1,w9,w2,w3,w312],[w0,w35,w1,w2,w3,w15,w295],[w36,w0,w1,w2,w3,w15,w312],[w0,w1,w2,w3,w52,w15,w340],[w483,w0,w1,w2,w3,w15,w312],[w0,w1,w9,w2,w3,w52,w312],[w0,w1,w2,w3,w52,w15,w295],[w230,w1,w2,w3,w15,w312],[w247,w0,w1,w2,w3,w15,w312],[w247,w1,w2,w3,w15,w312],[w53,w0,w1,w2,w3,w15,w340],[w53,w5,w0,w1,w2,w15,w312],[w53,w0,w1,w9,w2,w3,w312],[w53,w0,w1,w2,w3,w15,w295],[w128,w1,w2,w3,w15,w312],[w129,w0,w1,w2,w3,w15,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 510) (nx := stop_x_6) (decHints stop_P 952 [6586552132164805702,895513843459917326,17741920211820316174,11736135442632160557,4340377597934879009,1613746579618062131,6697495604857554017,7072373719727732930,9430372155547725302,7913947419601612286,4032026646869630766,7651044855592645260,3310816320158883693,2480681681638351605,15143022604829994482,9430258501746673606,17922816745751981555,16138981302478001933,13055355942704378129,16078715028141633807,13415652948578608546,1249482783428276447,16111928452515957068,11046363523785291120,17370271150619167120,17552395677208539920,2022665114223626797,9004507048742712031,18276415431880618719,16071990271174240813,2297386127859911810,17702713351440560846,4347042065591044653,17677436863930020575,16118961397980710189,16117269309032364832,1097818904626185122,16090004618412515574,18204358634512827826,17429994553917336365,5721808691521334240,9430258512117614839,17298607820571207093,17297643230524555549,3310398298159811373,11212761503422930843,3410033223564988961,1287865863549792991,4692174744390938100,4692185331478379580,937790719090851089,1950369829276933410,3311352169850272785,1288024193254940651,16220327525637624134,3545236367524090865,1950370353432236306,79570671682399035,3112077652700075,12836158240020173083,2020721962521931952,3511330930790948778,792880581120667827,795790284611334320,3103537793149939893,14042043537294614817,16216826397146176560,2468733643648150371,16096623895179867179,15468776646187638882,2158950192221969514,15767879512111589761,2576867294811594234,7072391019156807158,15004651483104867874,12712372080320492096,5747996403156758801,18180965995814404644,16090286095937593894,4930053868109036049,1006880738001615942,3311942495558943807,14610284906532435478,7092094032448761194,8948087074965885407,3310829390721428909,7125418755170984588,16087457939773859362,1262615073722803906,2383040185035178184,12887887899037672495,17982878194917609753,3535519986591832589,3310639066247114931,8948077152457919276,17343555682014608395,836555772657347809,16072006012646334267,841062671459416114,17841957751219667679,3108120294514469933,14042043515570209503,13668443585290194216,3153328026475504141,3225385620560491231,11194993937543973299,12877956375047708946,17491896014137176759,12760870047464762304,13975232258594812599,16073659396282849994,11511123480383921602,2157765249618279439,16127704665745650129,13907028895791643921,4254724173204295441,1274636802004770875,18105812233774776753,3311347222081080724,63364794222087437]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w129,w1,w2,w3,w15,w312],[w0,w1,w2,w155,w3,w15,w312],[w14,w0,w1,w2,w3,w15,w340],[w14,w0,w2,w3,w15,w340],[w14,w0,w1,w9,w2,w3,w312],[w14,w0,w1,w2,w3,w15,w295],[w349,w0,w1,w2,w3,w15,w340],[w0,w1,w2,w3,w15,w340,w484],[w485,w0,w1,w2,w3,w15,w340],[w414,w0,w1,w2,w3,w15,w340],[w0,w1,w54,w2,w3,w15,w340],[w0,w1,w2,w3,w7,w15,w340],[w13,w0,w1,w2,w3,w15,w340],[w5,w0,w1,w2,w3,w15,w340],[w0,w1,w9,w2,w3,w340],[w0,w1,w486,w2,w3,w15,w340],[w0,w1,w2,w3,w15,w340,w307],[w393,w0,w1,w2,w3,w15,w340],[w393,w0,w1,w2,w3,w15],[w0,w1,w2,w473,w3,w15,w340]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 510) (nx := stop_x_6) (decHints stop_P 913 [18108890866344280340,13925483286359187085,1356391702315765018,16108707087980240369,3310674719822894034,16779868914881261901,12877072341095092625,12462007361100386995,12685148323002782003,1947444771864708026,2144521709453160812,1563089580315565889,1809058485141293133,2386133248392640705,13911954819323908445,10101910225650045944,1232602911969959231,10097787848308879793,6714296148059689439,16136711869939092497,16074260841009854162,2725395193782277474,1251311499953165298,13965313758037060701,49737314167762426,12394948168130351839,17379150124352781116,17537825828004408621,12397192267438179885,220103342356427531,5417970870943473619,14041989516063789791,77918949281231135,14321743398372708371,16073664902783520534,15937658684603176290,3712684747250597171,3537128958305313384,3527957740046598691,3314599709966725903,1243592804574127630,3545214843694948705,900939969839083867,12769309276536660241,2440705883762532629,1445974468010445956,12805441360307097874,9277635762420136033,17926037452090446182,17573854085386276848,7002525958511414829,3890785484916808585,3311976300031785096,3689045276798494814,6563348136450469362,9407210183297523489,1006592074111463986,9809141807588707436,10245113594407416351,9838644310118914952,3090277657462128258,6847145063813610415,6576137208963696768,9443498905584163601,11736253304910823647,3717145224421056054,9857867194226936175,16131047720413427763,9431345983782779698,1114128481817341427,4009012059285294981,9289719673186271967,16109062366789951244,2246724533206880226,11974494730420679391,17532786402670146271,8011326725195517741,6582885358447067960,14044537183937442614,1216780594046337216,13479873953984818673,17500738795318743483,925258762378654515,1737687426868056353,13092176376210309343,1563225939644653365,1006609358224761691,13971117217012889708,12913529655136293760,16084591634587061385,3311132757302888690,9286643000651504599,2159532672805368543,868222978303433630,9956884891914859400,9803224266376690099,14447768077940523907,15153810731325358272,4548937006802739636,6858405141394211789,2885695209799873247,135458]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w0,w1,w2,w3,w15,w340,w469],[w464,w0,w1,w2,w3,w15,w340],[w131,w0,w1,w2,w3,w15,w312],[w235,w0,w1,w2,w3,w15,w312],[w417,w0,w1,w2,w3,w15,w312],[w238,w0,w1,w2,w3,w15,w312],[w0,w1,w9,w2,w3,w7,w312],[w0,w1,w2,w3,w7,w15,w295],[w38,w1,w2,w3,w15,w312],[w39,w0,w1,w2,w3,w15,w312],[w39,w1,w2,w3,w15,w312],[w0,w41,w1,w2,w3,w15,w312],[w0,w41,w2,w3,w15,w312],[w136,w0,w1,w2,w3,w15,w312],[w0,w1,w77,w2,w3,w15,w312],[w5,w0,w1,w9,w2,w3,w312],[w5,w0,w1,w2,w3,w15,w295],[w0,w1,w9,w2,w288,w3,w312],[w289,w0,w1,w9,w2,w3,w312],[w0,w1,w9,w2,w346,w3,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 510) (nx := stop_x_6) (decHints stop_P 799 [4474786783986577684,1234930871586471599,2446053903575056673,12838903678428246751,14416447060516348129,2383199347121750208,8011326640640021215,1585286939956605663,1094256109359849569,4612884147096021867,18773843720292676,13164209871895837360,1953273310524873478,1252603093063172164,7714050438667647750,2572598006395285611,16105468198263931934,1259647875246063602,15758442177056751092,12712372037051394847,1301843418615492881,2157509953092201969,12808431674406678946,3173878786469060355,2440681617739547615,2323284565118627339,3455069726245081568,225561605087179442,17293858019494461952,986529240330272977,12877970223561206811,15123134975804572343,16180064067157930540,2440895094251793617,6995847248974380556,7714055008009900512,4746827274740936811,2602521967744205348,2602519713934494930,2468500632197706379,17456480518844571853,3449988340803341869,4927699040715415072,4323467439309325382,253702392621995,6925159001510319643,7052826280101738736,1018340620644835110,17953795910519768638,17937844060557468461,6917769823575498752,18306606778616397298,6995844196259193348,12712372021497963440,12990989039229317393,1247252864544141488,12802359458784153899,7713173100789701299,1202665135900045419,12948045469408342963,13042425277615898800,13592671832350153152,4464105169888346928,1563879227767586896,12817485391361746353,17428965871978989249,2016961942026997821,16076774191459467292,4463561761913506658,7881354308149104,36096952781680747,14757259967026758623,16106273061921419269,16275845227879713539,17347025596210757115,14195695665939472445,126149296832601292,7124417731102891806,16126314998218809100,2395342635157946643,27054514423484188,3723682983016607242,866275041341440,5404437229548314731,795819085622678495,13491870733064484268,187]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w322,w0,w1,w9,w2,w3,w312],[w0,w1,w9,w2,w3,w242,w312],[w333,w0,w1,w9,w2,w3,w312],[w0,w1,w9,w2,w3,w375],[w0,w1,w9,w2,w3,w295],[w0,w1,w9,w3,w295],[w353,w0,w1,w2,w3,w15,w295],[w0,w1,w2,w3,w15,w295,w427],[w431,w0,w1,w2,w3,w15,w295],[w358,w0,w1,w2,w3,w15,w295],[w0,w370,w1,w2,w3,w15,w295],[w0,w1,w2,w3,w15,w295,w307],[w296,w0,w1,w2,w3,w15,w295],[w296,w0,w1,w2,w3,w15],[w0,w1,w2,w395,w3,w15,w295],[w0,w1,w2,w3,w15,w295,w481],[w330,w0,w1,w2,w3,w15,w295],[w0,w1,w2,w3,w371,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 510) (nx := stop_x_6) (decHints stop_P 819 [16068950389134836815,1017546759115310593,16071951837845436080,13520365492600002323,134838332352087500,12889020716051005446,3318253399765233138,859657495655997388,3548257891338818527,16072004763703979504,16347997644153469715,7718607567461420238,13050883149170476720,800527744939707584,7710356878201500383,13091781325994617600,16072022355874360816,18213929130843230178,18140318933222220093,16071951854756815017,8277402834761961794,3310340020553842689,920366064435250637,3593612047048260718,17526988701793852929,8477167154684089,3829236133757317599,22782457224159315,11974494524659905247,5912653331787806139,567206266155487,6870737471001658335,4463168514617706237,3310974616168816512,17303919608490528689,17307964428131439165,17848573503303795005,16131099995345456173,18137529377787606051,942341968810172989,17451975781516186591,11286651756401873421,2584804390424224735,2584822553824140044,1347476456566676237,16095623037725831857,1086280057640316979,6139283643125715197,6562046683762074129,2104082484074059185,7791492548965508063,12815852214447843009,17516101032651723037,14321750503034285200,1306572757314416902,3684575553980011185,374888458833760787,12710070683543018267,3103740168040549821,3737803195556249073,17879188532186201593,12787956509474510209,2417076134284559797,3340274479599966977,1384085294461214545,16101281198581735253,17370636311722007603,3698086352862168877,1639892070059414291,17374185681742561900,13668947195881109261,16073878400266212789,1953161121233764147,2611508415400190224,16094476229796905951,9456979908596014465,16091692177552380209,4890648840350070577,4890732514668048660,4890653223316017430,4890790714113539575,12761849793936023322,16076799397886554417,18396956889658031427,15969755418549274653,18235883440794686270,17144628690695463469,12889036240865804111,15126781148052774684,3593856276235545918,17542397953844592119,12679039084137509661,2539456531978695206,307334532981009906,16137591488170274843,15782520483303086371,6043642824753291483,14057336816811553040,4404469814071016949,72357902688207089,3108165907627487451,6043590172939998175,6142331635923620387,12712553556763628511,16079894520745037245,6654952316603671875,1837280709090603103,4818607771461151217,15793545413993504264,17662330346841964833,14186359845600388157,240794406821379]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)) (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 218 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w6,w0,w1,w2,w3,w15,w312],[w0,w1,w4,w2,w3,w15,w312],[w16,w0,w1,w2,w3,w15,w312],[w42,w0,w1,w2,w3,w15,w312],[w43,w0,w1,w2,w3,w15,w312],[w0,w1,w2,w19,w3,w15,w312],[w44,w0,w1,w2,w3,w15,w312],[w8,w0,w1,w2,w3,w15,w312],[w26,w0,w1,w2,w3,w15,w312],[w0,w1,w2,w3,w45,w15,w312],[w46,w0,w1,w2,w3,w15,w312],[w47,w0,w1,w2,w3,w15,w312],[w0,w48,w1,w2,w3,w15,w312],[w0,w1,w2,w49,w3,w15,w312],[w0,w35,w1,w2,w3,w15,w312],[w0,w1,w2,w3,w52,w15,w312],[w53,w0,w1,w2,w3,w15,w312],[w14,w0,w1,w2,w3,w15,w312],[w0,w1,w2,w3,w15,w340],[w0,w1,w54,w2,w3,w15,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 218) (nx := stop_x_7) (decHints stop_P 2072 [496231270592672468,141312600237061679,7745354025029822649,7039987174676065149,18023240996192713503,4701612058082619184,13695236595325056557,15552217175847566151,5977493818439694263,3416879577786442511,3593729005254055576,10749864672769749241,15553796571987016828,3400485453491080695,9049190913589326837,1094648844111543421,12759814523839510483,4806602916976112311,1101045120805106731,1346881544243577072,4702111234583044575,16073825293504147471,12329781864803549985,17314002504210535412,17373497677140945664,14177807930747859485,69066660919955407,1007735253745135631,2440768538989031770,6489123838461277379,1157242645259542289,2440804853974122511,12325773175308659475,10019374264967935839,6904851106611532927,15212586394359287832,2458386100447681296,9286276504506679729,8883263744075135817,17370770222274660159,2661980769485067285,2157526926797429204,3593619579664424738,1006449924023076093,2157610226311847802,1582955731600138018,12878555082050854673,12694331198541012471,13365323631349119671,7763364332147552952,17849484894770260925,18379086668200271842,8883265292115581922,3135618575424389343,13672157416291545780,1144746510877921067,7595709521388195695,14264853844291730877,2160035658216763638,16121494666479493091,18316111089427872688,18379186496182562800,13682775553368717794,16071852468711067392,12367309125322881,15055535409732454064,136263692010336735,1089316631613726843,2162782561021854189,16145071475589709071,1294698994040107055,8879699544853150507,3133146104262537952,10444613960131784827,8875376035495129131,14971317018970270507,17946722404249830607,12716794203827933063,202907176873769731,8903890306307428592,554708803320460479,16130605078768644219,3106235728581276368,17355706389341726991,12947849869517659792,13453566063274008394,1006500843510364083,1006493716076006315,13898067769107906475,770360756326020791,12889881692678930911,12947857996512104257,8033093206268738311,12947882055518903040,15842265536815154179,63630301033603312,8939064751460429883,148373528275717888,15784465912451619803,13766009459497832192,12682139780499848712,16105417632492055302,8875322847012982577,3133145773176447019,2162493215104692704,2270361632838057036,2234627644977039352,4620491700838466024,18428805126218008895,8897864904882788893,15059029322515226372,4907530976700199344,14419953935472084031,8906066772461575156,2193517827793576436,10706204333052654605,1084562796368060916,13310794353372785143,7058864220594626456,17802462614055735519,2261362751388978982,17352605825577834678,8875400760231661409,8897753296811031339,12747353772342620811,7274072208852064242,17920739769145226095,17851564666565370438,17849576749267399254,2476940315471109236,3425906836956455215,12693309821000659490,17401653837489258999,6856817441727337501,2159678025216826866,2340497591484543572,1953290241413578603,12859734349762471858,2814621409310025201,12694450293630039179,2861951838745454584,2428012729876597488,4836656759913726431,12865455601002176324,2485841088620310759,2626757420633040882,10313946680787945650,10025728982595567392,9520043019285864412,17473730923150344156,2878612473123660829,10931001245186555682,8863849806044508559,17850307083618791903,555840334032022384,2264233069557954335,12877831459069202871,13238659888558092983,17491380446363183026,17974428716968389489,5735784897912371604,17807149492552456602,2952666970012086266,18104997798416976779,1084788002604834217,17807227410273990431,16108212436500085242,15501233759032834881,13969893021636754173,10692939825075740677,282238365303005664,12682255426511735552,14131715095796935430,5668654359258280415,16097775978123662998,7621249411867085889,4268010909011800544,12325773266279979504,17866746578907873759,2238730953446590799,1904772777101486777,1276472599116448655,1125683306990223839,10368445182617302159,1166465220925583366,5748560433744904367,13767274369198820124,2161084322029887245,18032150884928678884,16077078671331939357,10516146863582854465,4620532349061898001,17602371266075686011,4931313244461352551,15259539206791535097,1941160838847251668,933282698560713391,17324978270341307888,7737455424575758176,3323076112212247007,2158583088484784956,17733797976241622435,2160031272807481268,17730512439477701454,6781845804442312544,10057896710162730829,17590489368581682351,17590486265490956767,5597444324230906335,15260647514512641340,1818413428352729572,17983482426449230993,14395678740962197021,10489337429069121487,12617029567319957983,16073677958955505854,12328799330493435985,15771291296697556473,15085635768293858810,2966054902000066044,12754593914649387282,2076635538729831185,1089299057568591057,3395135715247081394,10064184765007059126,7721067170532920096,3593652568944484491,4927414851810762538,11887577437728734278,7219026398852471540,14461774662043921007,12620264679578493162,16110091826206355238,15779961492436010225,17455092625320333791,4031322940217982786,2239466738908542962,8869823933288936655,1869521126112042828,1941579144759446411,93997221878562607,1274816797152734205,17372969340351815343,10720979301198199076,5547868720568306571,16110377629704589439,10442379352606316176,18352097141877505533,11004750108211999144,5899713302009958879,9159071568204471795,1227222926459792112,3455386616481706111,7780108509594465531,17973594469834554495,206968720332688453,13095183254729743600,17775475671332429301,6848862628019683101,5777551590192898484,13891074733622297311,207025042744100336,12695077814871518201,18159322138996163679,14150183534389612589,2698153367979504,3425994535856894075,136056996247869618,16797875413802068736,17536902390223543809,7712044927054700597,1094901607180644352,10389769752973875998,128905614175]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w1,w2,w3,w7,w15,w312],[w13,w0,w1,w2,w3,w15,w312],[w5,w0,w1,w2,w3,w15,w312],[w0,w1,w9,w2,w3,w312],[w0,w1,w2,w3,w15,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 218) (nx := stop_x_7) (decHints stop_P 438 [10017047568933780604,12860909525830175522,2509051294485297336,5899438158423723295,12874399950507276469,17355706428480531240,455391130155545297,10034287944395655344,2305897843064385008,12817355718971559311,626119560073776573,224614517746713055,17477099875093998443,16202559134420985117,8025746527831783345,3310157480027954702,54834619789185,3593591143629500523,14393981261594172927,10027460880914958287,428440507451097567,16180064066654736128,16070517271523624433,2451644713023702865,8931481589349482591,12338632823038507835,4299705294469017081,2440910513676345227,16073117301107766971,17780462082391601217,4268015078949329728,4679481746642406288,11064814289842057246,17586290178267607519,4251413720405827392,16069055873511260299,1084543835342637857,136250440419393780,6864881523124711643,9151579622655319821,11495991788727991289,2512731241321853898,2263328807283994096,18366206625594613518,206888453444427549,16069097115107460087,4768731733991293474,3310199799487394752,16069957425507332289,4556521268429391394,17419751780081468400,9579841409329393893,14919789707280363999,788308253217905916,10321394580915613787,18168330055512218379,17357486479074352107,16091974930873053400,86095060636922161,17355706385835307487,18226088780103643050,82107543771]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 25 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w0,w1,w2,w3,w15,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 25) (nx := stop_x_8) (decHints stop_P 50 [2266137581424357165,3601788852968035323,3423564618409620031,4554258732065405625,1016602892040267444,5722777657021824047,1016518229644928688,33445415427691]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 10020434402096298237
def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [16, 13]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 0) (p1 := 1) (p2 := 3) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_126845__k12

theorem PEqualNP.Outside.V_meta_126845__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10020434402096298237 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10020434402096298237 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126845__k12.upper, PEqualNP.Outside.V_meta_126845__k12.lower⟩
