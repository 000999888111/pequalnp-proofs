import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130099__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xf8f8f8f8f8f8f8f8
def w3 : Nat := 0x7070707070707070
def w4 : Nat := 0xe0e0e0e0e0e0e0e0
def w5 : Nat := 0xe0e0e0e0e0e0e0e
def w6 : Nat := 0x2222222222222222
def w7 : Nat := 0x4444444444444444
def w8 : Nat := 0xf0f0f0f0f0f0f0f0
def w9 : Nat := 0xa0a0a0a0a0a0a0a0
def w10 : Nat := 0xfafafafafafafafa
def w11 : Nat := 0xcececececececece
def w12 : Nat := 0xc4c4c4c4c4c4c4c4
def w13 : Nat := 0xdcdcdcdcdcdcdcdc
def w14 : Nat := 0x8c8c8c8c8c8c8c8c
def w15 : Nat := 0xeaeaeaeaeaeaeaea
def w16 : Nat := 0x2a2a2a2a2a2a2a2a
def w17 : Nat := 0xa8a8a8a8a8a8a8a8
def w18 : Nat := 0x5454545454545454
def w19 : Nat := 0xc0c0c0c0c0c0c0c
def w20 : Nat := 0x3030303030303030
def w21 : Nat := 0x8888888888888888
def w22 : Nat := 0xeeeeeeeeeeeeeeee
def w23 : Nat := 0xa0a0a0a0a0a0a0a
def w24 : Nat := 0x5050505050505050
def w25 : Nat := 0xc0c0c0c0c0c0c0c0
def w26 : Nat := 0xfcfcfcfcfcfcfcfc
def w27 : Nat := 0xb0b0b0b0b0b0b0b0
def w28 : Nat := 0xd0d0d0d0d0d0d0d0
def w29 : Nat := 0x8a8a8a8a8a8a8a8a
def w30 : Nat := 0xf4f4f4f4f4f4f4f4
def w31 : Nat := 0xc8c8c8c8c8c8c8c8
def w32 : Nat := 0xff00ff00ff00ff00
def w33 : Nat := 0xbb00bb00bb00bb00
def w34 : Nat := 0xeeaaeeaaeeaaeeaa
def w35 : Nat := 0xff44ff44ff44ff44
def w36 : Nat := 0xeecceecceecceecc
def w37 : Nat := 0x44cc44cc44cc44cc
def w38 : Nat := 0xcc88cc88cc88cc88
def w39 : Nat := 0x3322332233223322
def w40 : Nat := 0xaa00aa00aa00aa
def w41 : Nat := 0x5500550055005500
def w42 : Nat := 0x22aa22aa22aa22aa
def w43 : Nat := 0xaa00aa00aa00aa00
def w44 : Nat := 0xffaaffaaffaaffaa
def w45 : Nat := 0xcc00cc00cc00cc00
def w46 : Nat := 0xffccffccffccffcc
def w47 : Nat := 0xcc00cc00cc00cc
def w48 : Nat := 0x3300330033003300
def w49 : Nat := 0xf0a0f0a0f0a0f0a0
def w50 : Nat := 0xecececececececec
def w51 : Nat := 0xaf8caf8caf8caf8c
def w52 : Nat := 0xf8e8f8e8f8e8f8e8
def w53 : Nat := 0xf0c0f0c0f0c0f0c0
def w54 : Nat := 0xf0c0f0c0f0c0f0c
def w55 : Nat := 0xfaeafaeafaeafaea
def w56 : Nat := 0xf2f2f2f2f2f2f2f2
def w57 : Nat := 0x202020202020202
def w58 : Nat := 0xaa88aa88aa88aa88
def w59 : Nat := 0xa2a0a2a0a2a0a2a
def w60 : Nat := 0xaaa8aaa8aaa8aaa8
def w61 : Nat := 0x30003000300030
def w62 : Nat := 0x22002200220022
def w63 : Nat := 0xfffcfffcfffcfffc
def w64 : Nat := 0xffff0000ffff0000
def w65 : Nat := 0x4c4c4c4c4c4c4c4c
def w66 : Nat := 0x55ff000055ff0000
def w67 : Nat := 0x5555000055550000
def w68 : Nat := 0xff000000ff000000
def w69 : Nat := 0xaaaaaa00aaaaaa
def w70 : Nat := 0xaaaa0000aaaa0000
def w71 : Nat := 0xcccc0000cccc0000
def w72 : Nat := 0xffffaa00ffffaa00
def w73 : Nat := 0xa0f0a0f0a0f0a0f0
def w74 : Nat := 0xff00aa00ff00aa00
def w75 : Nat := 0xff005500ff005500
def w76 : Nat := 0xaaaa00aaaaaa00aa
def w77 : Nat := 0xffffaaaaffffaaaa
def w78 : Nat := 0xaaaa0000aaaa
def w79 : Nat := 0xff000000ff00
def w80 : Nat := 0xfdffccccfdffcccc
def w81 : Nat := 0x3333000033330000
def w82 : Nat := 0xfdccddccfdccddcc
def w83 : Nat := 0xeceecceeeceeccee
def w84 : Nat := 0xaaa0aaa0aaa0aaa
def w85 : Nat := 0xee00ee00ee00ee00
def w86 : Nat := 0xfff00000fff0000
def w87 : Nat := 0x1fff00001fff0000
def w88 : Nat := 0xa0aa00aaa0aa00aa
def w89 : Nat := 0xe0ee00eee0ee00ee
def w90 : Nat := 0x5f005f005f005f00
def w91 : Nat := 0xa0ff80cca0ff80cc
def w92 : Nat := 0xffffccccffffcccc
def w93 : Nat := 0x5f5f00005f5f0000
def w94 : Nat := 0xa000b300a000b300
def w95 : Nat := 0xaa22aa00aa22aa
def w96 : Nat := 0xf5ff0000f5ff0000
def w97 : Nat := 0xf1f30000f1f30000
def w98 : Nat := 0xfcfcccccfcfccccc
def w99 : Nat := 0xe0c0eecce0c0eecc
def w100 : Nat := 0xeccceccceccceccc
def w101 : Nat := 0x5faa5faa5faa5faa
def w102 : Nat := 0x55ff44cc55ff44cc
def w103 : Nat := 0xf0f00000f0f00000
def w104 : Nat := 0xf0f0c0c0f0f0c0c0
def w105 : Nat := 0xffccddccffccddcc
def w106 : Nat := 0x5f7f00005f7f0000
def w107 : Nat := 0xf5005500f5005500
def w108 : Nat := 0xf5c45544f5c45544
def w109 : Nat := 0x5500770055007700
def w110 : Nat := 0xf000f000f000f000
def w111 : Nat := 0xf555c444f555c444
def w112 : Nat := 0xa000a222a000a222
def w113 : Nat := 0xeeeecceeeeeeccee
def w114 : Nat := 0xff88ff88ff88ff88
def w115 : Nat := 0x7700770077007700
def w116 : Nat := 0xe000e000e000e000
def w117 : Nat := 0xffffee00ffffee00
def w118 : Nat := 0x11ff000011ff0000
def w119 : Nat := 0xee00ee00ee00ee
def w120 : Nat := 0xf00ff000f00ff00
def w121 : Nat := 0xeeee00eeeeee00ee
def w122 : Nat := 0xccccffccccccffcc
def w123 : Nat := 0xec00ec00ec00ec00
def w124 : Nat := 0xdfccdfccdfccdfcc
def w125 : Nat := 0x5f5f4c4c5f5f4c4c
def w126 : Nat := 0xff00cc00ff00cc00
def w127 : Nat := 0xa000a000a000a000
def w128 : Nat := 0xa000a000a000a00
def w129 : Nat := 0xe0c0e0c0e0c0e0c0
def w130 : Nat := 0xe0c0e0c0e0c0e0c
def w131 : Nat := 0xf0f00000f0f0000
def w132 : Nat := 0x55aa55aa55aa55aa
def w133 : Nat := 0xcf00cf00cf00cf00
def w134 : Nat := 0xaa008800aa008800
def w135 : Nat := 0xaaaa8888aaaa8888
def w136 : Nat := 0xcccceeeecccceeee
def w137 : Nat := 0xffcc5544ffcc5544
def w138 : Nat := 0x7500750075007500
def w139 : Nat := 0x20aa20aa20aa20aa
def w140 : Nat := 0xa080a080a080a080
def w141 : Nat := 0xffffaa88ffffaa88
def w142 : Nat := 0x5577000055770000
def w143 : Nat := 0x5544554455445544
def w144 : Nat := 0xa0aaaaa0a0aaaaa
def w145 : Nat := 0xa0a08080a0a08080
def w146 : Nat := 0xfff0ccc0fff0ccc
def w147 : Nat := 0xf000c000f000c000
def w148 : Nat := 0xceeeceeeceeeceee
def w149 : Nat := 0xa888a888a888a888
def w150 : Nat := 0xceceeeeececeeeee
def w151 : Nat := 0xa8a88888a8a88888
def w152 : Nat := 0xfc00cc00fc00cc00
def w153 : Nat := 0xcfccffcccfccffcc
def w154 : Nat := 0xffff8888ffff8888
def w155 : Nat := 0x2200220022002200
def w156 : Nat := 0xffff4444ffff4444
def w157 : Nat := 0xffffcc00ffffcc00
def w158 : Nat := 0xffff00ccffff00cc
def w159 : Nat := 0xfcccfcccfcccfccc
def w160 : Nat := 0xaaaaaa00aaaaaa00
def w161 : Nat := 0xcccc0000cccc
def w162 : Nat := 0xffffff00ffffff00
def w163 : Nat := 0xaaaa8080aaaa8080
def w164 : Nat := 0xeeee0000eeee0000
def w165 : Nat := 0xffc0ffc0c0c0c0c0
def w166 : Nat := 0xffffffff00000000
def w167 : Nat := 0xeac0c0c0c0c0c0c0
def w168 : Nat := 0xd5d5ffffc0c0c0c0
def w169 : Nat := 0xff00ff0000000000
def w170 : Nat := 0x55557f7f00000000
def w171 : Nat := 0xaa0080aaaa8080
def w172 : Nat := 0xeeee8080eeee8080
def w173 : Nat := 0x333b3f3f00000000
def w174 : Nat := 0xffd5c0c0d5d5c0c0
def w175 : Nat := 0x80aa8080aaaa8080
def w176 : Nat := 0xccc4c0c0c4c4c0c0
def w177 : Nat := 0xff55000055550000
def w178 : Nat := 0xeac0eac0c0c0c0c0
def w179 : Nat := 0x55ff0000ffff0000
def w180 : Nat := 0xaa000000bf3f0000
def w181 : Nat := 0xffffffffc0c0c0c0
def w182 : Nat := 0xaa00aaaa0000aaaa
def w183 : Nat := 0xaa00aaaa8000aaaa
def w184 : Nat := 0xaa008000aa008000
def w185 : Nat := 0xeecc0000eecc0000
def w186 : Nat := 0xaa00800000000000
def w187 : Nat := 0x55ff7fff00000000
def w188 : Nat := 0xeecc8000eecc8000
def w189 : Nat := 0xbbbbb3b3aaaa8080
def w190 : Nat := 0xcccc0000ffff0000
def w191 : Nat := 0xaa008000ff00ff00
def w192 : Nat := 0xee008000ee008000
def w193 : Nat := 0xeeeecccceeeecccc
def w194 : Nat := 0x555500007f7f0000
def w195 : Nat := 0xffc0c0c0ffc0c0c0
def w196 : Nat := 0xcc44cc4444444444
def w197 : Nat := 0x3f3f3f3f00000000
def w198 : Nat := 0xaa80808080808080
def w199 : Nat := 0x5555404055554040
def w200 : Nat := 0xcccccccc00000000
def w201 : Nat := 0xeac0eaeac0c0eaea
def w202 : Nat := 0xffffc0c0ffffc0c0
def w203 : Nat := 0xaa00aaaaaaaaaa
def w204 : Nat := 0xbbbb0000bbbb0000
def w205 : Nat := 0xee444444ee444444
def w206 : Nat := 0xaa0000aaaa0000
def w207 : Nat := 0xbb00bb0080008000
def w208 : Nat := 0xbbbbbbbb80808080
def w209 : Nat := 0xaa00ffff8000c0c0
def w210 : Nat := 0xaa00aa0000000000
def w211 : Nat := 0x55ff55ff00000000
def w212 : Nat := 0x5555aaaa5555aaaa
def w213 : Nat := 0x55ffffff00000000
def w214 : Nat := 0x55ffaaaa55ffaaaa
def w215 : Nat := 0xffffffffaaaa0000
def w216 : Nat := 0xeac0c0c0eac0c0c0
def w217 : Nat := 0x55ffaaff00000000
def w218 : Nat := 0xff55ffaa5555aaaa
def w219 : Nat := 0xeaeac0c0eaeac0c0
def w220 : Nat := 0x5555ffff4040c0c0
def w221 : Nat := 0xff00ff00c000c000
def w222 : Nat := 0xc0eac0c0eaeac0c0
def w223 : Nat := 0xaa80aa8080808080
def w224 : Nat := 0xff55aaaa5555aaaa
def w225 : Nat := 0xfff5f0f0f5f5f0f0
def w226 : Nat := 0xa0f0f0a0a0f0f0
def w227 : Nat := 0xa0a0f0f0a0a0f0f0
def w228 : Nat := 0xea00eaea0000eaea
def w229 : Nat := 0x2a002a2a2a2a2a
def w230 : Nat := 0xff00c0ffffc0c0
def w231 : Nat := 0xff0000ffff0000
def w232 : Nat := 0xaa00aa0080008000
def w233 : Nat := 0xaaaaaaaa80808080
def w234 : Nat := 0xff00003fff0000
def w235 : Nat := 0x2a002a2a00002a2a
def w236 : Nat := 0xc0ffc0c0ffffc0c0
def w237 : Nat := 0x55550000ffff0000
def w238 : Nat := 0xeecccccceecccccc
def w239 : Nat := 0x3333333300000000
def w240 : Nat := 0xaaaa808000000000
def w241 : Nat := 0xff55c04055554040
def w242 : Nat := 0xaa00aa2a00002a2a
def w243 : Nat := 0xaa80aaaa8080aaaa
def w244 : Nat := 0x3333ffff0000c0c0
def w245 : Nat := 0xaa808080aa808080
def w246 : Nat := 0xff550000d5550000
def w247 : Nat := 0xeeee0000c0c00000
def w248 : Nat := 0xffff0000c0c00000
def w249 : Nat := 0xeeeeaaaaeeeeaaaa
def w250 : Nat := 0xccee00aaeeeeaaaa
def w251 : Nat := 0x33bb0000bbbb0000
def w252 : Nat := 0x2aaaaa2a2aaaaa
def w253 : Nat := 0x44cc4444cccc4444
def w254 : Nat := 0xeaeaeaeac0c0eaea
def w255 : Nat := 0x4444000044440000
def w256 : Nat := 0xaaaaaaaa
def w257 : Nat := 0xeeee4444eeee4444
def w258 : Nat := 0xaa000000aa000000
def w259 : Nat := 0xff44ff4444444444
def w260 : Nat := 0xffff000055550000
def w261 : Nat := 0x44444444ffff4444
def w262 : Nat := 0xaaaaaaaa0000aaaa
def w263 : Nat := 0xff44000044440000
def w264 : Nat := 0x44ff4444ffff4444
def w265 : Nat := 0x55ff0000ffffaaaa
def w266 : Nat := 0xd5ffc0c0d5ffc0c0
def w267 : Nat := 0x3f3f00003f3f0000
def w268 : Nat := 0x55ffffff0000aaaa
def w269 : Nat := 0xeac00000eac00000
def w270 : Nat := 0x55ff55ff40c040c0
def w271 : Nat := 0x4444cccc4444cccc
def w272 : Nat := 0xaaaa0000
def w273 : Nat := 0x55ffffff00aaaaaa
def w274 : Nat := 0x5555ffffaaaa0000
def w275 : Nat := 0xaa00aaaaaa00aaaa
def w276 : Nat := 0xff550000ff550000
def w277 : Nat := 0xff55ffff00000000
def w278 : Nat := 0xff55ff5500000000
def w279 : Nat := 0xff00ffff00000000
def w280 : Nat := 0x5555ffff00000000
def w281 : Nat := 0xaa005500aa005500
def w282 : Nat := 0x5555aaaa00000000
def w283 : Nat := 0xffffffff5555aaaa
def w284 : Nat := 0x5555aaaa
def w285 : Nat := 0xaaaa555500000000
def w286 : Nat := 0xea00c000ea00c000
def w287 : Nat := 0xaaaa000080800000
def w288 : Nat := 0xeeeeccccaaaa0000
def w289 : Nat := 0xcccc8888cccc8888
def w290 : Nat := 0xff00aaffffaaaa
def w291 : Nat := 0xcccc4444cccc4444
def w292 : Nat := 0xff00ffaa0000aaaa
def w293 : Nat := 0xff55ff0055550000
def w294 : Nat := 0x4c4c0c0c4c4c0c0c
def w295 : Nat := 0xd5d5c0c0d5d5c0c0
def w296 : Nat := 0x55550000aaaa0000
def w297 : Nat := 0x55555555aaaaaaaa
def w298 : Nat := 0xffff5555ffffaaaa
def w299 : Nat := 0x55550000aaaa
def w300 : Nat := 0xaaaa000055550000
def w301 : Nat := 0xaaaaaaaaaaaaaa
def w302 : Nat := 0xcccc0000eeeeaaaa
def w303 : Nat := 0xea00eaeaeaeaea
def w304 : Nat := 0xeaeaeaea0000eaea
def w305 : Nat := 0x2a2a2a2a00002a2a
def w306 : Nat := 0xc0c0c0c0ffffc0c0
def w307 : Nat := 0xaaaaaaaa00000000
def w308 : Nat := 0x3f00003f3f0000
def w309 : Nat := 0xaa00aa2aaa2aaa
def w310 : Nat := 0xffff0000
def w311 : Nat := 0xffffffffcccc0000
def w312 : Nat := 0xeeee0000aaaa0000
def w313 : Nat := 0xc0eac0eaeaeaeaea
def w314 : Nat := 0xffff00aaffffaaaa
def w315 : Nat := 0xffc00000c0c00000
def w316 : Nat := 0xaaffaaaaffffaaaa
def w317 : Nat := 0x44444444cccc4444
def w318 : Nat := 0x2222aaaa2222aaaa
def w319 : Nat := 0xaa00aa8800008888
def w320 : Nat := 0xaacceeaaaaeeee
def w321 : Nat := 0x50f05050f0f05050
def w322 : Nat := 0x8888000088880000
def w323 : Nat := 0x7777000077770000
def w324 : Nat := 0xffffffff44444444
def w325 : Nat := 0x3f003f003f003f00
def w326 : Nat := 0xffffffff55ff0000
def w327 : Nat := 0xaa000000ffff0000
def w328 : Nat := 0xffff0000aaaa0000
def w329 : Nat := 0xeac0eac0eac0eac0
def w330 : Nat := 0xaa00eeccaa00eecc
def w331 : Nat := 0x55ff55ff55ff0000
def w332 : Nat := 0xaaaaaaaaaaaa0000
def w333 : Nat := 0xaa00aa00ffffaa00
def w334 : Nat := 0xa0a00000a0a00000
def w335 : Nat := 0x5050f0f05050f0f0
def w336 : Nat := 0xffffffffaaaaaaaa
def w337 : Nat := 0xaaaaaaaaaaaa
def w338 : Nat := 0xaaaa000000000000
def w339 : Nat := 0xaa000000aa0000
def w340 : Nat := 0xff000000ff0000
def w341 : Nat := 0x5555ffff0000aaaa
def w342 : Nat := 0xffff5555aaaa0000
def w343 : Nat := 0xa0a0a0a0f0f0f0f0
def w344 : Nat := 0x2a2a00002a2a0000
def w345 : Nat := 0x22220000aaaa0000
def w346 : Nat := 0xffffaaaaaaaaaaaa
def w347 : Nat := 0xaaaaaaaaffffaaaa
def w348 : Nat := 0x55550000ffffaaaa
def w349 : Nat := 0xffffaaaa55550000
def w350 : Nat := 0x8888cccc8888cccc
def w351 : Nat := 0xaa00ff00aa00ff00
def w352 : Nat := 0xffffffff55550000
def w353 : Nat := 0xaaaaffff00000000
def w354 : Nat := 0xffff000000000000
def w355 : Nat := 0xcccccccc88888888
def w356 : Nat := 0xff000000aa000000
def w357 : Nat := 0xcccccccc44444444
def w358 : Nat := 0xff00000055000000
def w359 : Nat := 0xc0c0c0c0eaeaeaea
def w360 : Nat := 0xccccaaaaeeee
def w361 : Nat := 0xeaea0000eaea0000
def w362 : Nat := 0xeeeeeeeeaaaaaaaa
def w363 : Nat := 0x33330000ffff0000
def w364 : Nat := 0xcccccccccccc0000
def w365 : Nat := 0xcccccccc0000cccc
def w366 : Nat := 0xaaaaeeeeaaaaeeee
def w367 : Nat := 0xaaaa2222aaaa2222
def w368 : Nat := 0xff00ffcc0000cccc
def w369 : Nat := 0xaa000000aaaaaaaa
def w370 : Nat := 0xcc00cccc0000cccc
def w371 : Nat := 0xaa00aa00aa000000
def w372 : Nat := 0xaa00aa000000aa00
def w373 : Nat := 0xffffffffffff0000
def w374 : Nat := 0x5555555500000000
def w375 : Nat := 0xcccccccc
def w376 : Nat := 0xaaaa0000ffff0000
def w377 : Nat := 0x22222222aaaaaaaa
def w378 : Nat := 0xffffff00000000
def w379 : Nat := 0x5555555555550000
def w380 : Nat := 0xaaaaffffaaaaaaaa
def w381 : Nat := 0xaaaa0000aaaaaaaa
def w382 : Nat := 0xffff00000000

def s0_T : Nat := 0x2424242424242424
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,5],[0,1,3,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x4,0x20]
def s0_QM : List Nat := [0x1,0x2,0x8,0x10,0x40,0x80]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[4,5,0,1,2,3,6,7,8,9,10,11,14,12,13]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w0,w1],[w0,w1,w4],[w5,w0,w1],[w6,w7,w8],[w9,w1,w10],[w0,w11,w8],[w0,w12,w8],[w0,w13,w8],[w14,w0,w8],[w1,w15,w8],[w16,w1,w8],[w17,w1,w8],[w18,w1,w8],[w19,w20,w0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w21,w0,w1,w8],[w0,w1,w22,w8],[w6,w0,w1,w8],[w7,w0,w1,w8],[w9,w0,w1,w8],[w0,w1,w8,w10],[w23,w0,w1,w8],[w24,w0,w1,w8],[w0,w25,w1,w8],[w0,w1,w8,w26],[w19,w0,w1,w8],[w20,w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 18 [0xb0ba987611005432,0x1b1b3b2]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 12 [0xba9876105432]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 0xe4e4e4e4e4e4e4e4
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x4,0x20,0x40,0x80]
def s1_QM : List Nat := [0x1,0x2,0x8,0x10]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_2 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0xd8d8d8d8d8d8d8d8
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x8,0x10,0x40,0x80]
def s2_QM : List Nat := [0x1,0x2,0x4,0x20]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_2 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0xe8e8e8e8e8e8e8e8
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x8,0x20,0x40,0x80]
def s3_QM : List Nat := [0x1,0x2,0x4,0x10]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x7474747474747474
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x4,0x10,0x20,0x40]
def s4_QM : List Nat := [0x1,0x2,0x8,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_2 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 0x1a1a1a1a1a1a1a1a
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x2,0x8,0x10]
def s5_QM : List Nat := [0x1,0x4,0x20,0x40,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w0,w27],[w15,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w22,w8],[w7,w0,w8],[w0,w25,w8],[w20,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [0x10]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x3210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0x1212121212121212
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,4],[0,2,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x10]
def s6_QM : List Nat := [0x1,0x4,0x8,0x20,0x40,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w22,w26],[w6,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w1,w22,w8],[w6,w1,w8],[w0,w1,w26],[w20,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 4 [0x1010]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x3210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x7a7a7a7a7a7a7a7a
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x8,0x10,0x20,0x40]
def s7_QM : List Nat := [0x1,0x4,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w0,w28],[w29,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w21,w0,w8],[w6,w0,w8],[w0,w25,w8],[w20,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [0x10]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x7272727272727272
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x2,0x10,0x20,0x40]
def s8_QM : List Nat := [0x1,0x4,0x8,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_2 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 0x7878787878787878
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,6],[0,1,2,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x8,0x10,0x20,0x40]
def s9_QM : List Nat := [0x1,0x2,0x4,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4]]
def s9_d_1 : List (List Nat) := [[w21,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w21,w0,w8],[w21,w1,w8],[w21,w8],[w6,w0,w8],[w7,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 2 [0x0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 5 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 5) (nx := s9_x_2) (decHints s9_P 5 [0x43210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x3838383838383838
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5],[0,1,2,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x8,0x10,0x20]
def s10_QM : List Nat := [0x1,0x2,0x4,0x40,0x80]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[w1,w30],[w31,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w21,w1,w8],[w7,w1,w8],[w1,w8,w10],[w23,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [0x10]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [0x3210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0x1414141414141414
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x4,0x10]
def s11_QM : List Nat := [0x1,0x2,0x8,0x20,0x40,0x80]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 63 2 6 64 65 4095 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w22,w10],[w7,w24]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w0,w22,w8],[w7,w0,w8],[w0,w1,w10],[w24,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 4 [0x1010]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [0x3210]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0x7c7c7c7c7c7c7c7c
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x4,0x8,0x10,0x20,0x40]
def s12_QM : List Nat := [0x1,0x2,0x80]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 5 3 8 4681 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w27,w1],[w14,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w21,w1,w8],[w7,w1,w8],[w9,w1,w8],[w24,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [0x10]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [0x3210]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0x2a402a402a402a40
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,5,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[6,9,11,13],[0,1,2,3,4,5,7,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x40,0x200,0x800,0x2000]
def s13_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x80,0x100,0x400,0x1000,0x4000,0x8000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0xbfe0]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 0xeec4eec4eec4eec4
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,6,7,9,10,11,13,14,15],[0,1,3,4,5,8,12])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x4,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s14_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x100,0x1000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0xc480c480c480c480
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[7,10,14,15],[0,1,2,3,4,5,6,8,9,11,12,13])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x80,0x400,0x4000,0x8000]
def s15_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x800,0x1000,0x2000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 0xee80ee80ee80ee80
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[7,9,10,11,13,14,15],[0,1,2,3,4,5,6,8,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s16_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x1000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x3e0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 0xe400e400e400e400
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[10,13,14,15],[0,1,2,3,4,5,6,7,8,9,11,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x400,0x2000,0x4000,0x8000]
def s17_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x1000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 4095 4 12 4096 68736258049 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 0xec88ec88ec88ec88
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s18_B s3_B s3_L (by decide +kernel)
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,7,10,11,13,14,15],[0,1,2,4,5,6,8,9,12])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x8,0x80,0x400,0x800,0x2000,0x4000,0x8000]
def s18_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x1000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x3e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 0xfd88fd88fd88fd88
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,7,8,10,11,12,13,14,15],[0,1,2,4,5,6,9])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x8,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s19_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x200]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 0x7f407f407f407f40
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[6,8,9,10,11,12,13,14],[0,1,2,3,4,5,7,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s20_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x80,0x8000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0x0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 0x3b2a3b2a3b2a3b2a
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,8,9,11,12,13],[0,2,4,6,7,10,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x2,0x8,0x20,0x100,0x200,0x800,0x1000,0x2000]
def s21_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x400,0x4000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 0x112a112a112a112a
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s22_B s6_B s6_L (by decide +kernel)
def s22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(1,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(1,1,2)]),(0,[(3,1,2)]),(1,[(3,1,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,5,8,12],[0,2,4,6,7,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x2,0x8,0x20,0x100,0x1000]
def s22_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,10,11,16,12,13,14,15,17,18,2,3,4,5,6],[7,8,9,19,20,21]]
def s22_d_2 : List (List Nat) := [[w0,w33,w25],[w25,w34,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 2 = s22_d_2.length := rfl
def s22_d_3 : List (List Nat) := [[w0,w1,w8,w35],[w0,w33,w1,w8],[w0,w36,w8,w32],[w37,w0,w8,w32],[w0,w38,w8,w32],[w39,w0,w8,w32],[w40,w41,w1,w8],[w1,w34,w8,w32],[w42,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 2) (nx := s22_x_2) (decHints s22_P 2 [0x32]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 9 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w21,w0,w1,w8,w32],[w0,w1,w22,w8,w32],[w6,w0,w1,w8,w32],[w7,w0,w1,w8,w32],[w43,w0,w1,w8,w32],[w0,w1,w8,w32,w44],[w40,w0,w1,w8,w32],[w41,w0,w1,w8,w32],[w0,w45,w1,w8,w32],[w0,w1,w8,w32,w46],[w47,w0,w1,w8,w32],[w48,w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 9) (nx := s22_x_3) (decHints s22_P 42 [0x32012b01101b0b10,0x401410108701653b,0x6b0110105b4b01a9,0x7b]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 12 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 12) (nx := s22_x_4) (decHints s22_P 25 [0x1e09487011e06532,0xe0100ab9b8ba01]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 0x1baa1baa1baa1baa
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s23_B s5_B s5_L (by decide +kernel)
def s23_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,5,7,8,9,11,12],[0,2,4,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x2,0x8,0x20,0x80,0x100,0x200,0x800,0x1000]
def s23_QM : List Nat := [0x1,0x4,0x10,0x40,0x400,0x2000,0x4000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x5e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 0x1322132213221322
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s24_B s6_B s6_L (by decide +kernel)
def s24_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,5,8,9,12],[0,2,3,4,6,7,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x2,0x20,0x100,0x200,0x1000]
def s24_QM : List Nat := [0x1,0x4,0x8,0x10,0x40,0x80,0x400,0x800,0x2000,0x4000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x7e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0xbfa0bfa0bfa0bfa0
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[5,7,8,9,10,11,12,13,15],[0,1,2,3,4,6,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def s25_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x4000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 0x3724372437243724
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff,5,[0,1,2],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,5,8,9,10,12,13],[0,1,3,4,6,7,11,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x4,0x20,0x100,0x200,0x400,0x1000,0x2000]
def s26_QM : List Nat := [0x1,0x2,0x8,0x10,0x40,0x80,0x800,0x4000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x8fe0]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 0x2724272427242724
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xff00ff00ff00ff,5,[0,1,2],false) := mkSlice (w := 0) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,5,8,9,10,13],[0,1,3,4,6,7,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x4,0x20,0x100,0x200,0x400,0x2000]
def s27_QM : List Nat := [0x1,0x2,0x8,0x10,0x40,0x80,0x800,0x1000,0x4000,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0xafe0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 0x5f085f085f085f08
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,8,9,10,11,12,14],[0,1,2,4,5,6,7,13,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x8,0x100,0x200,0x400,0x800,0x1000,0x4000]
def s28_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x80,0x2000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 0x1fa01fa01fa01fa0
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s29_B s10_B s10_L (by decide +kernel)
def s29_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(1,0,2)]),(1,[(0,0,1)]),(2,[(2,0,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[5,7,8,9,10,11,12],[0,1,2,3,4,6,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x20,0x80,0x100,0x200,0x400,0x800,0x1000]
def s29_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x2000,0x4000,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,6,4,3,5,7,8,9]]
def s29_d_2 : List (List Nat) := [[w22,w49,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_2 : LevelN true s29_T 2 s29_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0x4]) s29_cfg (LevelN_nil true s29_T 1) rfl rfl (by decide +kernel)
def s29_x_2 := toC16 s29_d_2
theorem s29_n_2 : 1 = s29_d_2.length := rfl
def s29_d_3 : List (List Nat) := [[w0,w1,w49,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 1) (nx := s29_x_2) (decHints s29_P 1 [0x3]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w43,w0,w1,w8,w32],[w0,w1,w8,w32,w44],[w40,w0,w1,w8,w32],[w41,w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 1) (nx := s29_x_3) (decHints s29_P 12 [0x216120321512]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 4 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 4) (nx := s29_x_4) (decHints s29_P 18 [0x3e098733e00e1211,0x1e022e1]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 0x1724172417241724
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0xff00ff00ff00ff,5,[0,1,2],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (0xff00ff00ff00ff00,4,[0,1,2],true) := mkSlice (w := 8) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
def s30_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],true),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5555555555555555,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[(1,0,1)]),(3,[(0,0,1)]),(2,[(1,1,2)]),(0,[(0,0,2)]),(4,[(1,0,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,5,8,9,10,12],[0,1,3,4,6,7,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x4,0x20,0x100,0x200,0x400,0x1000]
def s30_QM : List Nat := [0x1,0x2,0x8,0x10,0x40,0x80,0x800,0x2000,0x4000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 12 12 1023 6 10 1024 1127000493261825 1152921504606846975 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[3,2,0,1,4,5,12,9,6,13,8,7,10,11,14,15]]
def s30_d_2 : List (List Nat) := [[w50,w10,w46]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0xa]) s30_cfg (LevelN_nil true s30_T 1) rfl rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 1 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[w0,w50,w8,w46]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 1) (nx := s30_x_2) (decHints s30_P 1 [0x6]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w0,w1,w50,w8,w32],[w9,w0,w1,w8,w46]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 7 [0x706460b1]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 2 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w6,w0,w1,w8,w32],[w9,w0,w1,w8,w32],[w20,w0,w1,w8,w32],[w0,w1,w8,w46]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 2) (nx := s30_x_4) (decHints s30_P 72 [0x40233281150400,0x2332140560110054,0x154451b91841e145,0x3e00e10812332101,0xe30e21e01e32b779,0x1]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 4 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 4) (nx := s30_x_5) (decHints s30_P 19 [0x3b1101e241190640,0x4e24b22]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 0x724072407240724
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xff00ff00ff00ff,5,[0,1,2],false) := mkSlice (w := 0) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s31_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s31_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s31_B s4_B s4_L (by decide +kernel)
def s31_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2],false),(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,1)]),(0,[(2,0,1)]),(2,[(1,0,1)]),(2,[(1,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(2,[(3,0,1)]),(0,[(1,0,1)]),(1,[(2,0,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,5,8,9,10],[0,1,3,4,6,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x4,0x20,0x100,0x200,0x400]
def s31_QM : List Nat := [0x1,0x2,0x8,0x10,0x40,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 15 15 2047 5 11 2048 17600780175361 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[1,0,2,3,4,16,15,17,7,18,19,6,21,28,10,9],[20,22,23,24,25,29,32,5,26,27,30,31,11,8,13,14],[12,33,34,35]]
def s31_d_1 : List (List Nat) := [[w17,w51],[w52,w46]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_1 : LevelN true s31_T 1 s31_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 0) rfl rfl (by decide +kernel)
def s31_x_1 := toC16 s31_d_1
theorem s31_n_1 : 2 = s31_d_1.length := rfl
def s31_d_2 : List (List Nat) := [[w24,w17,w46],[w17,w53,w46],[w54,w17,w46],[w0,w51,w26],[w55,w26,w46]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_2 : LevelN true s31_T 2 s31_d_2 := levelStep_fast (nl := 2) (nx := s31_x_1) (decHints s31_P 4 [0x5656]) s31_cfg s31_l_1 s31_n_1 rfl (by decide +kernel)
def s31_x_2 := toC16 s31_d_2
theorem s31_n_2 : 5 = s31_d_2.length := rfl
def s31_d_3 : List (List Nat) := [[w0,w8,w56,w46],[w57,w0,w8,w46],[w23,w6,w8,w46],[w6,w58,w8,w46],[w0,w50,w8,w46],[w48,w0,w11,w8],[w17,w0,w8,w46],[w17,w8,w26,w46],[w17,w8,w32,w46],[w17,w8,w46],[w18,w8,w26,w46],[w0,w10,w26,w46],[w24,w0,w26,w46],[w0,w53,w26,w46],[w54,w0,w26,w46],[w59,w1,w8,w46],[w60,w1,w8,w46],[w61,w54,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 5) (nx := s31_x_2) (decHints s31_P 15 [0x75a690475646044]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 18 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w0,w1,w8,w56,w32],[w57,w0,w1,w8,w32],[w23,w6,w1,w8,w32],[w6,w0,w8,w26,w32],[w6,w0,w8,w46],[w0,w1,w50,w8,w32],[w9,w0,w1,w8,w46],[w0,w1,w11,w8,w32],[w23,w0,w1,w8,w46],[w17,w0,w1,w8,w32],[w17,w1,w8,w26,w32],[w17,w1,w8,w32],[w18,w1,w8,w26,w32],[w0,w8,w26,w46],[w29,w0,w1,w8,w32],[w58,w0,w1,w8,w46],[w62,w0,w1,w8,w46],[w0,w1,w53,w8,w46],[w0,w1,w8,w46,w63],[w61,w0,w1,w8,w46],[w54,w0,w1,w8,w46]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 18) (nx := s31_x_3) (decHints s31_P 72 [0x781156000b270546,0xb0b07505b40aa489,0xb0e48b7b40b46b21,0x9b58b6b1bebdb9,0xb84c3c910011ab2b,0x10bb3b1c80c2b01f,0xbbab]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 21 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w6,w0,w1,w8,w32],[w9,w0,w1,w8,w32],[w23,w0,w1,w8,w32],[w0,w1,w8,w26,w32],[w20,w0,w1,w8,w32],[w0,w1,w8,w46]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 21) (nx := s31_x_4) (decHints s31_P 128 [0x201cbcb135630200,0xb02300acb0097200,0x230e24132c122035,0x4b122056b0232c1b,0x4b7b4b1e237214b,0xeb252db9b8b0b0b9,0x11e02b3b03030e02,0xc10e03ab22313b3b,0x81b0a5e03035c131,0xe02b0080c8fb87b,0x8c7c6cbb0e1]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 6 = s31_d_5.length := rfl
def s31_d_6 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 6) (nx := s31_x_5) (decHints s31_P 19 [0x1a0901e127250620,0x4e15b1]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 0x770077007700770
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s32_B s11_B s11_L (by decide +kernel)
def s32_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,5,6,8,9,10],[0,1,2,3,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x10,0x20,0x40,0x100,0x200,0x400]
def s32_QM : List Nat := [0x1,0x2,0x4,0x8,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x2e0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 0x7fa07fa07fa07fa0
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s33_B s7_B s7_L (by decide +kernel)
def s33_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[5,7,8,9,10,11,12,13,14],[0,1,2,3,4,6,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s33_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x8000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x8e0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 0x2fa02fa02fa02fa0
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s34_B s10_B s10_L (by decide +kernel)
def s34_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[5,7,8,9,10,11,13],[0,1,2,3,4,6,12,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x20,0x80,0x100,0x200,0x400,0x800,0x2000]
def s34_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x1000,0x4000,0x8000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x5e0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 0x1550155015501550
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s35_B s11_B s11_L (by decide +kernel)
def s35_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[4,6,8,10,12],[0,1,2,3,5,7,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x10,0x40,0x100,0x400,0x1000]
def s35_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w0,w1,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x7e0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 0xeec48080eec48080
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s36_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s36_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s36_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s36_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s36_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s36_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (0xf000f000f000f000,4,[0,1,4],false) := mkSlice (w := 12) s36_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (0xf0f00000f0f0000,3,[0,1,3],false) := mkSlice (w := 16) s36_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_8 : SliceProp true s36_R s36_T (0xcc00cc00cc00cc,3,[0,2,4],false) := mkSlice (w := 2) s36_B s2_B s2_L (by decide +kernel)
def s36_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xf000f000f000f000,4,[0,1,4],false),(0xf0f00000f0f0000,3,[0,1,3],false),(0xcc00cc00cc00cc,3,[0,2,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_8
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[7,15,18,22,23,25,26,27,29,30,31],[0,1,2,3,4,5,6,8,9,10,11,12,13,14,16,17,19,20,21,24,28])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x80,0x8000,0x40000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s36_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x10000,0x20000,0x80000,0x100000,0x200000,0x1000000,0x10000000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 9 9 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,1,7,8,6,3,4,2,5,9,11,13,10,12,14,15],[16,17]]
def s36_d_4 : List (List Nat) := [[w7,w0,w25,w32,w64],[w65,w0,w1,w32,w64],[w9,w43,w0,w1,w64],[w66,w0,w1,w8,w64],[w67,w0,w1,w8,w68],[w16,w0,w1,w32,w64],[w69,w0,w1,w8,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 6 [0x12031]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 7 = s36_d_4.length := rfl
def s36_d_5 : List (List Nat) := [[w21,w0,w1,w8,w32,w64],[w7,w0,w1,w8,w32,w64],[w9,w0,w1,w32,w64],[w43,w0,w1,w8,w64],[w70,w0,w1,w8,w32,w64],[w67,w0,w1,w8,w32,w64],[w0,w25,w1,w32,w64],[w0,w71,w1,w8,w32,w64],[w0,w1,w8,w68,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 7) (nx := s36_x_4) (decHints s36_P 67 [0x4a1b511936051315,0x6434a332b60040e2,0x43983b50b2605120,0x74b6423242825511,0x6673420b]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 9 = s36_d_5.length := rfl
def s36_d_6 : List (List Nat) := [[w0,w1,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 9) (nx := s36_x_5) (decHints s36_P 34 [0x1e02b01e1a11b889,0xb1e01e14b13b770b,0x1e06b01e11e08775]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def s37_T : Nat := 0x113b2a2a113b2a2a
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,17,25),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s37_B s22_B s22_L (by decide +kernel)
def s37_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,3,5,9,11,13,16,17,19,20,21,24,28],[0,2,4,6,7,8,10,12,14,15,18,22,23,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x2,0x8,0x20,0x200,0x800,0x2000,0x10000,0x20000,0x80000,0x100000,0x200000,0x1000000,0x10000000]
def s37_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x100,0x400,0x1000,0x4000,0x8000,0x40000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_6 : List (List Nat) := [[w0,w1,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [0x1efe0]) s37_cfg (LevelN_nil true s37_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T : Nat := 0x3b7f2a403b7f2a40
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xffff0000ffff,6,[0,1,2,3],false) := mkSlice (w := 0) s38_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false) := mkSlice (w := 4) s38_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s38_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s38_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s38_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_5 : SliceProp true s38_R s38_T (0xffff0000ffff0000,4,[0,1,2,3],true) := mkSlice (w := 16) s38_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_6 : SliceProp true s38_R s38_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s38_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_7 : SliceProp true s38_R s38_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s38_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_8 : SliceProp true s38_R s38_T (0xcc00cc00cc00cc,3,[0,2,4],false) := mkSlice (w := 2) s38_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_9 : SliceProp true s38_R s38_T (0x5050505050505050,3,[1,3,4],false) := mkSlice (w := 4) s38_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_10 : SliceProp true s38_R s38_T (0xf000f000f000f0,3,[0,1,4],false) := mkSlice (w := 4) s38_B s4_B s4_L (by decide +kernel)
def s38_Z : List SliceD := [(0xffff0000ffff,6,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],true),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xcc00cc00cc00cc,3,[0,2,4],false),(0x5050505050505050,3,[1,3,4],false),(0xf000f000f000f0,3,[0,1,4],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_10
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(2,[(1,0,2)]),(0,[(1,0,3)]),(2,[(2,0,2)]),(0,[(3,0,3)])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[6,9,11,13,16,17,18,19,20,21,22,24,25,27,28,29],[0,1,2,3,4,5,7,8,10,12,14,15,23,26,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x40,0x200,0x800,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x8000000,0x10000000,0x20000000]
def s38_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x80,0x100,0x400,0x1000,0x4000,0x8000,0x800000,0x4000000,0x40000000,0x80000000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 15 15 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[3,0,1,6,2,8,7,4,5,11,13,15,9,16,10,12],[14,17,18]]
def s38_d_5 : List (List Nat) := [[w0,w1,w8,w32,w72],[w73,w0,w1,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 10 [0x5753553656]) s38_cfg (LevelN_nil true s38_T 4) rfl rfl (by decide +kernel)
def s38_x_5 := toC16 s38_d_5
theorem s38_n_5 : 2 = s38_d_5.length := rfl
def s38_d_6 : List (List Nat) := [[w43,w0,w1,w8,w32,w64],[w0,w1,w8,w32,w44,w64],[w40,w0,w1,w8,w32,w64],[w41,w0,w1,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 2) (nx := s38_x_5) (decHints s38_P 107 [0xb831337227544300,0x5530061b65611380,0x274040e9030e0653,0x4403018014b0e020,0xa06001081007220a,0x30e23754430e0a1b,0x33b3b551881332b7,0x35b55060]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_x_6 := toC16 s38_d_6
theorem s38_n_6 : 4 = s38_d_6.length := rfl
def s38_d_7 : List (List Nat) := [[w0,w1,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 4) (nx := s38_x_6) (decHints s38_P 22 [0xe17b6b2b0b1e21e4,0x11e21e11e41e2421,0x5e]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def s39_T : Nat := 0x117f2a40117f2a40
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false) := mkSlice (w := 4) s39_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (0xcccccccccccccccc,7,[0,2,3,4],false) := mkSlice (w := 2) s39_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s39_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (0xffff0000ffff,6,[0,1,2,3],false) := mkSlice (w := 0) s39_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4 : SliceProp true s39_R s39_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s39_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_5 : SliceProp true s39_R s39_T (0xffff0000ffff0000,5,[0,1,2,3],true) := mkSlice (w := 16) s39_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_6 : SliceProp true s39_R s39_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s39_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_7 : SliceProp true s39_R s39_T (0xcccc0000cccc,5,[0,2,3],false) := mkSlice (w := 2) s39_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_8 : SliceProp true s39_R s39_T (0xf0f00000f0f0,5,[0,1,3],false) := mkSlice (w := 4) s39_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_9 : SliceProp true s39_R s39_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s39_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_10 : SliceProp true s39_R s39_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s39_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_11 : SliceProp true s39_R s39_T (0xf000f000f000f00,4,[0,1,4],false) := mkSlice (w := 8) s39_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_12 : SliceProp true s39_R s39_T (0x3030303030303030,4,[0,3,4],false) := mkSlice (w := 4) s39_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_13 : SliceProp true s39_R s39_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false) := mkSlice (w := 5) s39_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_14 : SliceProp true s39_R s39_T (0x8888888888888888,4,[2,3,4],false) := mkSlice (w := 3) s39_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_15 : SliceProp true s39_R s39_T (0xf0f00000f0f00000,4,[0,1,3],true) := mkSlice (w := 20) s39_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_16 : SliceProp true s39_R s39_T (0xcc00cc00cc00cc,3,[0,2,4],false) := mkSlice (w := 2) s39_B s4_B s4_L (by decide +kernel)
def s39_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0xcccccccccccccccc,7,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xffff0000ffff,6,[0,1,2,3],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],true),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xcccc0000cccc,5,[0,2,3],false),(0xf0f00000f0f0,5,[0,1,3],false),(0x5555555555555555,4,[1,2,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xf000f000f000f00,4,[0,1,4],false),(0x3030303030303030,4,[0,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0x8888888888888888,4,[2,3,4],false),(0xf0f00000f0f00000,4,[0,1,3],true),(0xcc00cc00cc00cc,3,[0,2,4],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_16
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(3,[(0,0,3)]),(1,[(0,0,2)]),(7,[(2,0,2)])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[6,9,11,13,16,17,18,19,20,21,22,24,28],[0,1,2,3,4,5,7,8,10,12,14,15,23,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x40,0x200,0x800,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x10000000]
def s39_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x80,0x100,0x400,0x1000,0x4000,0x8000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 20 20 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[3,4,5,6,0,7,1,9,2,8,13,11,14,10,12,18],[16,15,20,17,21,22,23,19,24]]
def s39_d_6 : List (List Nat) := [[w43,w0,w1,w8,w32,w64,w72],[w0,w1,w8,w74,w32,w64],[w0,w1,w8,w75,w32,w64],[w76,w0,w1,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 81 [0xb62ba1b330101027,0x22a2b48481b2b63,0xb6b5b77101022022,0x2482b842b4863b62,0x4483b6671e202202,0xcb222b7011001108,0x6b]) s39_cfg (LevelN_nil true s39_T 5) rfl rfl (by decide +kernel)
def s39_x_6 := toC16 s39_d_6
theorem s39_n_6 : 4 = s39_d_6.length := rfl
def s39_d_7 : List (List Nat) := [[w43,w0,w1,w8,w32,w64],[w41,w0,w1,w8,w32,w64],[w0,w1,w8,w32,w64,w77],[w78,w0,w1,w8,w32,w64],[w79,w0,w1,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_7 : LevelN true s39_T 7 s39_d_7 := levelStep_fast (nl := 4) (nx := s39_x_6) (decHints s39_P 270 [0x73b5b6761b3b70e1,0x27b0713180b474a8,0xb74b3734b708b27,0xb0b373733e10b373,0xb8b1e14b10b4baa4,0xe1a0ba0b1e11b4b1,0x4433833b36360e34,0x3232303131883343,0xe1311e30b2e31b30,0x1e10b0ea1b0b1e32,0x1e1a0ba0b1e11e1b,0x1e07e52e021e09e3,0x821e01e960e26252,0xe2129b21e0428242,0x526260e20e020010,0xb21210e282424282,0x373739393535020a,0x1e91e07e50e020e0,0x60e2bb0e230e25e0,0x11e0824242825262,0x3e51e01e11e91e50,0xe014e01e11e01e1]) s39_cfg s39_l_6 s39_n_6 rfl (by decide +kernel)
def s39_x_7 := toC16 s39_d_7
theorem s39_n_7 : 5 = s39_d_7.length := rfl
def s39_d_8 : List (List Nat) := [[w0,w1,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_8 : LevelN true s39_T 8 s39_d_8 := levelStep_fast (nl := 5) (nx := s39_x_7) (decHints s39_P 24 [0xbab09b117b1e41e6,0xb105e45e61e4640b,0xd]) s39_cfg s39_l_7 s39_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 9 := lowSearch s39_B s39_l_8 (by decide +kernel)

def s40_T : Nat := 0x1bffaa001bffaa00
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,24,26),(2,25,29),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false) := mkSlice (w := 4) s40_B s29_B s29_L (by decide +kernel)
def s40_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[9,11,13,15,16,17,18,19,20,21,22,23,24,25,27,28],[0,1,2,3,4,5,6,7,8,10,12,14,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x10000000]
def s40_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x4000,0x4000000,0x20000000,0x40000000,0x80000000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_6 : List (List Nat) := [[w0,w1,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_6 : LevelN true s40_T 6 s40_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [0x24fe0]) s40_cfg (LevelN_nil true s40_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 7 := lowSearch s40_B s40_l_6 (by decide +kernel)

def s41_T : Nat := 0x1377224413772244
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,25,29),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false) := mkSlice (w := 4) s41_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s41_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (0xffff0000ffff0000,5,[0,1,2,3],true) := mkSlice (w := 16) s41_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_3 : SliceProp true s41_R s41_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s41_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_4 : SliceProp true s41_R s41_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s41_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_5 : SliceProp true s41_R s41_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s41_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_6 : SliceProp true s41_R s41_T (0xf0f00000f0f,5,[0,1,3],false) := mkSlice (w := 0) s41_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_7 : SliceProp true s41_R s41_T (0xf0f00000f0f0,5,[0,1,3],false) := mkSlice (w := 4) s41_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_8 : SliceProp true s41_R s41_T (0x3030303030303030,4,[0,3,4],false) := mkSlice (w := 4) s41_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_9 : SliceProp true s41_R s41_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false) := mkSlice (w := 5) s41_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_10 : SliceProp true s41_R s41_T (0x3300330033003300,4,[0,2,4],false) := mkSlice (w := 8) s41_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_11 : SliceProp true s41_R s41_T (0x2222222222222222,4,[2,3,4],false) := mkSlice (w := 1) s41_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_12 : SliceProp true s41_R s41_T (0xf0f00000f0f00000,4,[0,1,3],true) := mkSlice (w := 20) s41_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_13 : SliceProp true s41_R s41_T (0xf000f000f000f000,4,[0,1,4],false) := mkSlice (w := 12) s41_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_14 : SliceProp true s41_R s41_T (0xf000f000f000f0,3,[0,1,4],false) := mkSlice (w := 4) s41_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_15 : SliceProp true s41_R s41_T (0xf000f000f000f,3,[0,1,4],false) := mkSlice (w := 0) s41_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_16 : SliceProp true s41_R s41_T (0x5050505050505050,3,[1,3,4],false) := mkSlice (w := 4) s41_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_17 : SliceProp true s41_R s41_T (0x505050505050505,3,[1,3,4],false) := mkSlice (w := 0) s41_B s8_B s8_L (by decide +kernel)
def s41_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],true),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xf0f00000f0f,5,[0,1,3],false),(0xf0f00000f0f0,5,[0,1,3],false),(0x3030303030303030,4,[0,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0x3300330033003300,4,[0,2,4],false),(0x2222222222222222,4,[2,3,4],false),(0xf0f00000f0f00000,4,[0,1,3],true),(0xf000f000f000f000,4,[0,1,4],false),(0xf000f000f000f0,3,[0,1,4],false),(0xf000f000f000f,3,[0,1,4],false),(0x5050505050505050,3,[1,3,4],false),(0x505050505050505,3,[1,3,4],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_17
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(10,[(0,1,2)]),(10,[(2,0,1)]),(8,[(0,0,1)]),(11,[(0,0,1)]),(11,[(0,0,2)]),(1,[(1,0,1)]),(1,[(3,0,1)]),(6,[(1,0,1)]),(6,[(2,0,1)]),(0,[(2,0,1)]),(6,[(0,1,2)]),(8,[(3,0,1)]),(10,[(0,0,1)]),(1,[(2,1,2)]),(9,[(1,0,2)]),(1,[(1,1,2)]),(6,[(1,1,2)]),(6,[(3,1,2)]),(9,[(1,0,1)]),(9,[(1,0,1),(1,0,2)]),(6,[(0,0,2)]),(6,[(0,0,2),(1,0,2)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,1,3)]),(0,[(3,1,3),(0,0,2)]),(6,[(3,0,2)]),(6,[(2,0,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(13,[(1,1,2)]),(8,[(2,0,1)])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[2,6,9,13,16,17,18,20,21,22,24,25,28],[0,1,3,4,5,7,8,10,11,12,14,15,19,23,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x4,0x40,0x200,0x2000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x10000000]
def s41_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x80000,0x800000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 49 49 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[6,2,10,3,8,4,9,5,1,11,13,0,12,14,16,18],[15,7,22,17,21,19,30,38,49,32,58,59,61,69,71,40],[46,50,51,52,54,56,57,62,63,66,67,68,34,36,25,55],[60,64,65,70,47,72,76,83,53,39,23,33,79,80,81,84],[85,87,88,90,91,94,105,107,20,44,73,74,75,77,78,82],[86,41,92,93,96,98,100,101,102,104,106,108,110,111,112,43],[26,35,89,95,97,99,103,109,113,114,115,116,117,118,119,120],[27,45,37,24,28,29,31,48,42,121,122,123,124]]
def s41_d_3 : List (List Nat) := [[w0,w36,w80,w32],[w81,w0,w82,w32],[w81,w0,w83,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 1 [0x73f]) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
def s41_x_3 := toC16 s41_d_3
theorem s41_n_3 : 3 = s41_d_3.length := rfl
def s41_d_4 : List (List Nat) := [[w84,w1,w85,w64],[w86,w0,w1,w85,w64],[w87,w0,w1,w85,w64],[w88,w1,w22,w32,w64],[w0,w1,w89,w32,w64],[w90,w58,w1,w64],[w91,w0,w1,w32,w92],[w93,w58,w1,w32,w64],[w94,w0,w1,w32,w92],[w95,w9,w1,w32,w92],[w0,w1,w36,w96,w32],[w0,w1,w36,w97,w32],[w0,w36,w98,w32,w64],[w0,w1,w99,w32,w64],[w43,w0,w100,w32,w92],[w101,w43,w1,w64],[w102,w0,w1,w103,w32],[w102,w0,w1,w104,w32],[w81,w0,w8,w32,w105],[w106,w58,w1,w32,w64],[w0,w1,w107,w46,w64],[w0,w1,w108,w32,w64],[w109,w0,w1,w110,w92],[w0,w1,w111,w32,w92],[w112,w0,w1,w32,w92],[w0,w1,w82,w32,w64],[w0,w1,w83,w32,w64],[w81,w0,w113,w8,w32]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 3) (nx := s41_x_3) (decHints s41_P 28 [0xda6b1dbbbb2babab,0x2d084b6db2da6db2,0xc6c3d6b3b6b40e9b,0x7]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_x_4 := toC16 s41_d_4
theorem s41_n_4 : 28 = s41_d_4.length := rfl
def s41_d_5 : List (List Nat) := [[w0,w1,w103,w114,w64],[w115,w0,w1,w103,w64],[w0,w1,w85,w110,w64],[w0,w1,w116,w85,w64],[w0,w1,w85,w8,w64,w117],[w118,w0,w1,w85,w8,w64],[w0,w1,w85,w103,w64],[w119,w0,w1,w103,w64],[w84,w1,w22,w32,w64],[w120,w0,w1,w22,w32,w64],[w76,w1,w22,w8,w32,w64],[w0,w1,w121,w8,w32,w64],[w84,w6,w1,w32,w64],[w120,w6,w0,w1,w32,w64],[w6,w0,w122,w8,w32,w64],[w0,w1,w123,w32,w64],[w0,w1,w124,w32,w64],[w90,w0,w1,w46,w64],[w48,w90,w0,w1,w64],[w90,w0,w1,w32,w92],[w9,w58,w1,w32,w64],[w125,w0,w1,w32,w92],[w9,w0,w1,w126,w32,w92],[w127,w0,w1,w36,w32,w64],[w128,w0,w1,w36,w32,w64],[w0,w1,w129,w36,w32,w64],[w130,w0,w1,w36,w32,w64],[w0,w1,w36,w103,w32,w64],[w131,w0,w1,w36,w32,w64],[w43,w0,w1,w100,w32,w64],[w127,w43,w1,w44,w64],[w127,w43,w0,w1,w32,w92],[w43,w1,w8,w44,w64,w72],[w132,w43,w1,w8,w64],[w43,w1,w103,w44,w64],[w29,w43,w1,w32,w64],[w43,w0,w1,w133,w64],[w102,w0,w1,w8,w32,w64],[w43,w0,w1,w103,w32,w92],[w134,w0,w1,w8,w32,w92],[w102,w0,w1,w8,w32,w92],[w43,w135,w1,w8,w32,w92],[w43,w0,w1,w104,w32,w92],[w43,w0,w1,w8,w126,w92],[w43,w0,w1,w98,w32,w64],[w48,w0,w136,w8,w32,w64],[w0,w1,w8,w32,w105,w64],[w0,w1,w8,w75,w46,w64],[w0,w1,w8,w32,w137,w64],[w138,w0,w1,w32,w64],[w139,w0,w1,w32,w64],[w1,w34,w103,w32,w64],[w42,w1,w103,w32,w64],[w140,w58,w1,w32,w64],[w58,w1,w8,w32,w64,w141],[w142,w58,w1,w8,w32,w64],[w58,w1,w103,w32,w64],[w143,w1,w103,w32,w64],[w144,w0,w1,w32,w46,w64],[w144,w48,w0,w1,w32,w64],[w145,w135,w0,w1,w32,w92],[w109,w0,w1,w8,w32,w92],[w135,w0,w1,w110,w32,w92],[w84,w0,w1,w32,w92],[w146,w0,w1,w32,w92],[w95,w0,w1,w8,w32,w92],[w0,w1,w147,w126,w32,w92],[w0,w1,w148,w32,w64],[w149,w0,w1,w32,w64],[w0,w1,w150,w32,w64],[w0,w1,w107,w32,w64],[w151,w0,w1,w32,w64],[w0,w1,w152,w32,w64],[w88,w0,w1,w32,w64],[w0,w1,w153,w32,w64],[w0,w1,w113,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 28) (nx := s41_x_4) (decHints s41_P 624 [0xb44aa1e4aa3b3b44,0xe626623e43b5b2b2,0x2b0b60b61e2db2b0,0xb2b6db2b1e6d0f6c,0xb5b7c2b669b9b2b9,0xb665b664b5b5b665,0x65b5b2b2b7b7b5b7,0xb683f661e4b66aa6,0xb8c66db2b6abab63,0x3b8830b82ba2bdd1,0x3b1babab2b2b663b,0x2b9b88662b0e613b,0x3f42b93f00669b9b,0x88bbbb2b2b0e64a,0xba2baa9ca3bab3f0,0xb2b2baa3b2b88bbb,0xdeb00bbbb6b6bbbb,0x9a0b0ba000ebbeb4,0xb3e9ac3b9ca3baa9,0x1beb00bceb006b6,0x69ba2d4abfb9eb0e,0x9b8b6aba0c9b9bbb,0x1c4ba6aba5d85b0b,0x2b62dacc0b0161b8,0xe6dc2b9ba3b0b62b,0x9bed2b6d62b2b9b0,0xb9b6d0f2bed62b2b,0xb2bed9bebdcab6b9,0x2662b5b6223365b5,0x65b2b2b5b4b65b0e,0x64b4b64b5b4b5b5b,0x21e966995b3b881e,0x180b222b2b22881e,0x6b6b04b7d11b07d,0x9114bec11b0211ec,0xcb4b3b01b1b2b41c,0x80b833b0b8fc312b,0xbab1e43b2b001e48,0xf2b2b4400881e42,0xb442b2b1e65e43be,0xbbaa442b2b1e43b5,0x3ba0d3b9ca3baa3b,0x8baa8b8bbbbbad0f,0xb8b4b0e8ba3b3b8b,0xa1e4b661ea4b4ba4,0x2b1b63b8d1b2c66a,0x9d03c06beb1b6b2b,0xd9d6b6babab003c2,0x6b00f0f9d001eaba,0x6bfb06b1b9d1e06b,0xababaa883b3b9d1b,0x3ba688aa004a4c3f,0xb9b3b9baa3b9b006,0xb2b7b0e1b883b3b9,0x2c2b01f3b2b88002,0xe1b001b1b42f1b2b,0xb7b03b1b02b2b881,0xb3b2b7b0e1b7b3b3,0xb1b4b1b2b4b884b2,0x3b11f1e1b02b1b01,0xe1b2b2b3b8c0088,0xb2b2b1b1b3b3be0f,0x30b8bd00884b1]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_x_5 := toC16 s41_d_5
theorem s41_n_5 : 76 = s41_d_5.length := by decide +kernel
def s41_d_6 : List (List Nat) := [[w0,w1,w8,w114,w64],[w115,w0,w1,w8,w64],[w0,w1,w8,w32,w154],[w21,w0,w1,w103,w32,w64],[w0,w1,w85,w8,w32,w64],[w0,w1,w85,w8,w64],[w119,w0,w1,w8,w64],[w0,w1,w22,w110,w32,w64],[w0,w1,w22,w103,w32,w64],[w79,w0,w1,w22,w8,w32,w64],[w155,w0,w1,w8,w32,w64],[w6,w0,w1,w110,w32,w64],[w6,w0,w1,w103,w32,w64],[w79,w6,w0,w1,w8,w32,w64],[w0,w1,w8,w32,w156],[w7,w0,w1,w103,w32,w64],[w0,w1,w50,w32,w64],[w90,w0,w1,w32,w64],[w9,w43,w0,w1,w32,w64],[w40,w9,w0,w1,w32,w64],[w9,w0,w1,w32,w46,w64],[w48,w9,w0,w1,w32,w64],[w9,w0,w1,w32,w92],[w43,w0,w1,w36,w8,w32,w64],[w0,w1,w36,w8,w32,w64],[w127,w43,w0,w1,w32,w64],[w43,w0,w1,w8,w32,w64,w72],[w43,w1,w8,w44,w64],[w20,w43,w0,w1,w32,w64],[w43,w0,w1,w8,w32,w64,w92],[w43,w0,w1,w8,w32,w92],[w81,w43,w0,w1,w8,w32],[w43,w0,w1,w110,w32,w64],[w43,w0,w1,w103,w32,w64],[w0,w1,w103,w32,w44,w64],[w40,w0,w1,w103,w32,w64],[w41,w0,w1,w110,w32,w64],[w41,w0,w1,w103,w32,w64],[w0,w1,w8,w74,w32,w64],[w0,w1,w136,w8,w32,w64],[w0,w1,w8,w75,w32,w64],[w78,w0,w1,w8,w32,w46,w64],[w78,w48,w0,w1,w8,w32,w64],[w29,w0,w1,w32,w64],[w0,w1,w133,w32,w64],[w20,w0,w1,w32,w92],[w1,w34,w8,w32,w64],[w42,w1,w8,w32,w64],[w0,w1,w8,w32,w157],[w0,w45,w1,w103,w32,w64],[w58,w0,w1,w8,w32,w64],[w58,w1,w8,w32,w64],[w143,w1,w8,w32,w64],[w0,w1,w103,w32,w46,w64],[w0,w1,w8,w32,w158],[w47,w0,w1,w103,w32,w64],[w48,w0,w1,w103,w32,w64],[w135,w0,w1,w8,w32,w64],[w0,w1,w103,w32,w92],[w0,w1,w8,w126,w32,w64],[w135,w0,w1,w8,w32,w92],[w0,w1,w110,w32,w92],[w0,w1,w104,w32,w92],[w0,w1,w8,w126,w32,w92],[w84,w0,w1,w32,w64],[w0,w1,w159,w32,w64],[w144,w0,w1,w32,w64],[w0,w1,w98,w32,w64],[w120,w0,w1,w32,w64],[w160,w0,w1,w8,w32,w64],[w76,w0,w1,w8,w32,w64],[w0,w1,w122,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := levelStep_fast (nl := 76) (nx := s41_x_5) (decHints s41_P 2209 [0xe51e93e31e4943e5,0x1e4db43e33e51e33,0xe21e4241e51e21e3,0x49e51e91e4941e51,0x1e21e4941e51e46c,0x11e42452e17e51e1,0x8441b1b48448b47e,0xe1406c5b44dba448,0x4b8b3b3b0e460040,0x3575372444b8b1e4,0x4e2623237224e752,0x107780b0b60b882b,0xb22b65b2e67c2601,0x692928e725e72722,0xb1e68c699299292e,0xfe31e64d69c2bdd2,0xe6ac64e22e6be700,0x226bcfd0e60e4642,0x7c268aa668861e26,0x3dfd4401b6063363,0x7b68b4b0e60e4646,0xd5b681b1b668861e,0x4fbfd01106aca664,0xb6b0fd45d1710c74,0xb2b0b882b22b2232,0xe2992201102980b0,0x83b66442b5b5e291,0x1b1b023328aa3ba8,0x21c8b3b8b3b46640,0x83b664452f8b443e,0x5baa5b81b1b3b1b8,0x8b4b3b3b46640110,0x9144cc8b7b7b8b7b,0x56b08b45dc3b73b1,0x452e17e51e17e71e,0xb1b4844647e11e42,0x40e1405b4a488441,0x4b1e464b66464400,0xb460b641e60e44b,0x94940e81e01e64,0xb67e01e66d60e09,0xe80e67d660b0e6,0x2baeca2b1e07e63e,0x80b82b84e00d00fc,0x5b1e62b96760b60b,0x901b1b07749947a6,0x8a0e0b681e97a1e7,0x601b1b07749947a8,0x1e7a9763b1e6a967,0xca00faa99441e93b,0xe91d00f6a6868a8e,0x9a9a494797972ca0,0x2b6882b01b1b0449,0x1b1b0449a9779866,0xbfc2b5b5b2b99440,0x6b000e94a49962f5,0x9948d2e00d5e0900,0xb1b3c0e094945e94,0x329f0fad52b22bb1,0x532329223765b927,0xf5e22b291e299253,0x7980b0b11f0b8801,0x21fbd22011073237,0xb0e62b31f0ea0b66,0x669b2bad2baacb2,0x6a10fa6bb3b02bcb,0x12b1bcbcb20f9b2b,0x10f63e265b5b30f0,0xd2b30f2b341f31e6,0x3e33e21e32322e6e,0x48482b81e31e6cd6,0xb226640f95b9942b,0x6522522cb5b50f25,0xe260e262201b1b06,0x251f112b01106b01,0x2b65b61f60fcb73b,0x1f6b0020f5225223,0x72f1170f2906b6b6,0xb2e2980f91e29922,0xcb0271f61f90f22c,0xcb2cbcb2cbcb9cb0,0xbd3f6b00cb522522,0xe291e2990e2906b6,0xb60b882b4224333,0xa2b2201b1b03680b,0x2b362230e261e31e,0xb1b882b45bbd40ea,0x5b0e15b06681b1b2,0x6acda63b5b4b8b00,0x2bcb60f7b5b5b81f,0x1e6cda0e64b0e62b,0xaa0e4b4644ba4b4b,0x106a661b61b86868,0xe1ba84a4b45ba01,0xb3b8b4b01106688a,0x4b4ba4b8b4ba66a3,0xe0b6846243366aa,0xaa1e62061b036886,0x3a2b360e23220e36,0x61b1b68467b4662b,0xa3e64b01105b6886,0x2b2b7b7b5b7b5b7b,0x9595960e73737766,0xb60b80b82b8910e,0x91995050997e162b,0xb1b891e1a0f0e911,0x1e12b332b883d0e0,0x301b5b111b3d519,0x2b582f55b1b3b2b3,0x80b82b842f12b91f,0xf47e11b2b0b1b0b,0xb073b92f13191f30,0x2b35b45a0f2b1216,0x3e40b40b440e86b0,0x69640f93e43e0a1f,0x5e44e04001e41e09,0x441e01e250f24a2f,0x80e04003e40b440b,0x2e042e05054ce00e,0xe203e51e91e21e54,0x1f2e424de704fe51,0x21e4941e51e21e4b,0xc1f2e424de51e91e,0xe21e4941e51e21e4,0x1e42452e17e51e11,0x4c1f48bb1f4647e1,0x1b1b48444b5b7b5b,0x40040e1405b48844,0x2533442b2b1e4a0e,0xe380b0ba0b883b52,0x992ca91e20110392,0x293b93b9392e39aa,0x1fa1e2a8b332230e,0xf3bb2f3b92e31ead,0x3e33e21e3233e2e1,0x1e37e71e31eab0fa,0x3e33e21e322e61e7,0xc0f00f1e31e6f1f6,0xf1fa6a6b0fa8b7ba,0xa4b4ba5ba4a44b4b,0x1e41ba1b81b8a8a,0xe11e31e4941e5011,0xe13e352e11e33e51,0x441b1b48448b4647,0xe7b0040e140a488,0xb665b44aa44a2e4a,0x81b1b2b1b882baa8,0xb5b4b02f5b011044,0x42b2b4b4ba4a45b4,0xb1b0b883b5005114,0x9192e12b332b80b0,0xb8b910e90e193b1e,0xf01b1e047b7b4111,0x1b001e17b4b4b60,0x1b2e01014b44b40e,0xb73b72b1b5b2e101,0x82b8212203030e22,0x126e1220b1b0b80b,0x6b00c2f50051121e,0x912f2270f06b6b1b,0xf11e90e1980f1e91,0x32f1e04224111b22,0x2009b1b1b22f1e20,0xf2e06b2e024240e0,0x1b1e047b7b41e2d2,0xb001e17b4b4b90f0,0x2e01014b44b40e01,0xf970f1b3c2e1011b,0xe205050e271f9e2,0x26b1b6b06b0f2f01,0x3faa0e821e121e12,0xb3e00baa60b60ea0,0xa6a6aa61c3bbc63,0x2244e032f001ea1e,0xe81e01e21ea13fa4,0xb20e02002242240,0xf1b1b0e87e00b442,0xb0e00b033f5e1b23,0x3e063b63b63b63b0,0xe01b0002f7bc0f7b,0x1e1b43f1b47b7b44,0x40e81e07b4b4b81f,0xf1b2e01b0e04b44b,0xb0e01b00b01e1be3,0xf1b1bf3f2e1b1e00,0xb0e00b00e80e1b04,0x2baa2b4bccfb4b0,0x16e01b002baa2b1e,0xb0b1b0b883b52251,0x331b3b221e11e380,0xb14f51e133212211,0x80b0b1b0b883b53,0x2b1b3b3b0c1e1033,0x1b8be0f18b1b112b,0x11b1d73b73bdc211,0xd0e0b1b821e11e21,0x1225121e10330881,0x20e]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_x_6 := toC16 s41_d_6
theorem s41_n_6 : 72 = s41_d_6.length := by decide +kernel
def s41_d_7 : List (List Nat) := [[w21,w0,w1,w8,w32,w64],[w0,w1,w22,w8,w32,w64],[w6,w0,w1,w8,w32,w64],[w7,w0,w1,w8,w32,w64],[w9,w0,w1,w32,w64],[w43,w0,w1,w8,w32,w64],[w0,w1,w8,w32,w44,w64],[w40,w0,w1,w8,w32,w64],[w41,w0,w1,w8,w32,w64],[w0,w1,w8,w32,w64,w77],[w78,w0,w1,w8,w32,w64],[w20,w0,w1,w32,w64],[w0,w45,w1,w8,w32,w64],[w0,w1,w8,w32,w46,w64],[w47,w0,w1,w8,w32,w64],[w48,w0,w1,w8,w32,w64],[w0,w1,w8,w32,w64,w92],[w0,w1,w8,w32,w92],[w161,w0,w1,w8,w32,w64],[w81,w0,w1,w8,w32],[w0,w1,w110,w32,w64],[w0,w1,w103,w32,w64],[w0,w1,w8,w32,w64,w162],[w79,w0,w1,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_7 : LevelN true s41_T 7 s41_d_7 := levelStep_fast (nl := 72) (nx := s41_x_6) (decHints s41_P 1408 [0xb50b0b5581e5955,0xc25535db31e58855,0x5750055157c11e56,0x792727227447942e,0x21e48c2e424de579,0xe727e72e5775751e,0x9952525945645793,0xb0b770b78877995,0x74d377379cdd7787,0x6464ac677171700e,0xe52fb23d6464bc6,0xb0b940b488990e7,0x91900e932320c989,0x7947965757755091,0x945945797970e279,0x245d8b9959952525,0xf53f48b41c8b53f4,0xb5581e57552cc252,0x3530e588550b50b0,0xe5005515dc11e525,0x424de55e724e7572,0x880e0b1e21e46d2e,0xc797902e8ec5e87d,0x8d92c9707070d7f,0xf0fad520e34e03c0,0xb68801f2b520c2b,0x2b0e782b0b0b4c6,0x2797220cb12b111f,0x733bd37374c67fc6,0x1f5b64c6273b73b7,0xb210f31f22933922,0xf5b4c63330fa20fc,0xe732b32b4c65b641,0x7372e3bd3734e721,0x22e35322e322e61e,0xb3830b38384e34e,0x31305e31e6cd60b3,0x8350e320e34c1e31,0x3e388330b30b0b33,0x670d670e27203131,0x26273b73b372e37a,0xfa3e33e21e323226,0xe797574e3a6a640,0x88770b70b0b77875,0xe727071710e74c77,0x93292e61e7370e39,0x63350f6992992923,0xe732b32b1e651f0e,0x90e06b00173e171b,0xb2e092e15102e11e,0x10b1810b18184e16,0x2e132e160f2e10b,0xb118150e170f0e1,0xe130e188110b10b,0x6b070079790e172f,0x6b00172e173b73b7,0xe02e190f980f90e0,0xe0b71f2e87e16b3,0x1f599502e881f2e8,0xa0f0525251e09222,0xf59582f570e53e05,0x2233921e4943e591,0xb50b0b55850e31e9,0x592f11e525588550,0x5e50e3533e500551,0x2321e4a1f0e43324,0x92e39a442ca52253,0xc1f372e3b1f3a2f3,0x353245245980f91d,0x8384e3225225323e,0x4d1fa0b30b3830b3,0x372e3131305e3a4a,0xb30b0b338353390e,0x3313b2f14e388330,0x91e3931e4941e500,0x3e33e5352e33e51e,0x2720c21e31e4e1f4,0xb240b488220e3227,0x21212020e5820b0,0x32963f448d5b5225,0x5245990f962f9232,0x1e25225350e35524,0x63f45b4b0f5b2433,0x1f06b1e059953232,0xe1f1f102e1019223,0x15125250056b0572,0x1016b2e01010101e,0xb181815c102e1c0f,0x102e1010b10b1810,0xc059950e132e102f,0x2f92210f05c6b6b3,0x25a0f055c6b5911c,0x5c6b06b12f1e025,0x121132f5c6b1122f,0xb118151190e170e,0xe130e188110b10b,0x206b1e01e55c0e12,0x2e0152e17e51e11e,0x9957e05c3e07e16b,0xb0592220f06b1e05,0xac26b2e025250056,0xf3330f8d2f1e825d,0x3320e8e2f881e050,0x2e80e0b0e012f002,0x1e86d1cbc8c30300,0x51f40fcd41f8f2f,0x1fa1f0e803f88011,0x8001c0f10b0fe1fd,0x1e201100e0b13f2e,0x123f2e11e306b1e0,0x2e11e30e06b0072e,0x8184e13e322e1510,0x3e1310b10b1810b1,0x3f0e133f0e174e13,0xb10b0b118150e14,0x2ccfb20e10118811,0x1e12b332b06b1e0,0xe02e123320e06b0,0x138e16b033]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_x_7 := toC16 s41_d_7
theorem s41_n_7 : 24 = s41_d_7.length := rfl
def s41_d_8 : List (List Nat) := [[w0,w1,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_8 : LevelN true s41_T 8 s41_d_8 := levelStep_fast (nl := 24) (nx := s41_x_7) (decHints s41_P 40 [0x1e0bdd0b8c7c6cdb,0xb00cfb0bcac4d9c,0xc7d06ddccc1c5d2e,0x8d2e0b2c0b0d0fce,0xad3c01e0b]) s41_cfg s41_l_7 s41_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 9 := lowSearch s41_B s41_l_8 (by decide +kernel)

def s42_T : Nat := 0x277224402772244
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,25,29),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false) := mkSlice (w := 4) s42_B s31_B s31_L (by decide +kernel)
def s42_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[2,6,9,13,16,17,18,20,21,22,25],[0,1,3,4,5,7,8,10,11,12,14,15,19,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [0x4,0x40,0x200,0x2000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x2000000]
def s42_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x80000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_7 : List (List Nat) := [[w0,w1,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [0x20fe0]) s42_cfg (LevelN_nil true s42_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 8 := lowSearch s42_B s42_l_7 (by decide +kernel)

def s43_T : Nat := 0x777770007777700
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,24,28),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s43_B s32_B s32_L (by decide +kernel)
def s43_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[8,9,10,12,13,14,16,17,18,20,21,22,24,25,26],[0,1,2,3,4,5,6,7,11,15,19,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000]
def s43_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x800,0x8000,0x80000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_5 : List (List Nat) := [[w0,w1,w8,w32,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_5 : LevelN true s43_T 5 s43_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [0x6e0]) s43_cfg (LevelN_nil true s43_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 6 := lowSearch s43_B s43_l_5 (by decide +kernel)

def stop_T : Nat := 0x113b7f7f2a2a4040
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,49,57),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,9,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xcccccccccccccccc,8,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xffffffff00000000,7,[0,1,2,3,4],true) := mkSlice (w := 32) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xffff0000ffff0000,7,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xf000f000f000f000,7,[0,1,4,5],false) := mkSlice (w := 12) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,7,[0,2,4,5],false) := mkSlice (w := 10) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xf000f000f000f0,6,[0,1,4,5],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,6,[0,2,4,5],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xf000f000f000f00,6,[0,1,4,5],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xff000000ff000000,6,[0,1,2,5],false) := mkSlice (w := 24) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xf0f00000f0f00000,5,[0,1,3,5],false) := mkSlice (w := 20) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0x303030303030303,5,[0,3,4,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,5,[0,3,4,5],false) := mkSlice (w := 2) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xff00ff0000000000,5,[0,1,2,4],true) := mkSlice (w := 40) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0x3030303030303030,5,[0,3,4,5],false) := mkSlice (w := 4) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,5,[1,3,4,5],false) := mkSlice (w := 5) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xf0f0f0f000000000,5,[0,1,3,4],true) := mkSlice (w := 36) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x8888888888888888,5,[2,3,4,5],false) := mkSlice (w := 3) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,5,[0,1,3,5],false) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,5,[1,2,4,5],false) := mkSlice (w := 9) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xf000f0,5,[0,1,4],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xf000f000,5,[0,1,4],false) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xcc00cc00,5,[0,2,4],false) := mkSlice (w := 10) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0xcc00cc,5,[0,2,4],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xf000f000f000f,4,[0,1,4,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xff000000ff,4,[0,1,2,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xff000000ff00,4,[0,1,2,5],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0x55005500550055,4,[1,2,4,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xff000000ff0000,4,[0,1,2,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,4,[0,1,3,4],true) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xff00ff00000000,4,[0,1,2,4],true) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0xcccccccc00000000,4,[0,2,3,4],true) := mkSlice (w := 34) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0x5500550055005500,4,[1,2,4,5],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xffff000000000000,4,[0,1,2,3],true) := mkSlice (w := 48) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0x300030003000300,4,[0,4,5],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0x202020202020202,4,[3,4,5],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0xc000c000c000c00,4,[0,4,5],false) := mkSlice (w := 10) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0x808080808080808,4,[3,4,5],false) := mkSlice (w := 3) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0x303000003030000,4,[0,3,5],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0x3000300030003000,4,[0,4,5],false) := mkSlice (w := 12) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0xa000a000a000a000,4,[1,4,5],false) := mkSlice (w := 13) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0xf0000000f000000,4,[0,1,5],false) := mkSlice (w := 24) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0x8800880088008800,4,[2,4,5],false) := mkSlice (w := 11) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0xf0000000f0000000,4,[0,1,5],false) := mkSlice (w := 28) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0xf000f00000000000,4,[0,1,4],true) := mkSlice (w := 44) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (0xf0f000000000000,3,[0,1,3],true) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (0xf0000000f0,3,[0,1,5],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (0xcc000000cc,3,[0,2,5],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(0xff00ff00ff00ff00,9,[0,1,2,4,5],false),(0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false),(0xff00ff00ff00ff,8,[0,1,2,4,5],false),(0xcccccccccccccccc,8,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false),(0xffffffff00000000,7,[0,1,2,3,4],true),(0xffff0000ffff0000,7,[0,1,2,3,5],false),(0xf000f000f000f000,7,[0,1,4,5],false),(0xcc00cc00cc00cc00,7,[0,2,4,5],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],false),(0xff00ff00,6,[0,1,2,4],false),(0xf000f000f000f0,6,[0,1,4,5],false),(0xcc00cc00cc00cc,6,[0,2,4,5],false),(0xff00ff,6,[0,1,2,4],false),(0xf000f000f000f00,6,[0,1,4,5],false),(0xff000000ff000000,6,[0,1,2,5],false),(0xf0f00000f0f00000,5,[0,1,3,5],false),(0x303030303030303,5,[0,3,4,5],false),(0xc0c0c0c0c0c0c0c,5,[0,3,4,5],false),(0xff00ff0000000000,5,[0,1,2,4],true),(0x3030303030303030,5,[0,3,4,5],false),(0xa0a0a0a0a0a0a0a0,5,[1,3,4,5],false),(0xf0f0f0f000000000,5,[0,1,3,4],true),(0x8888888888888888,5,[2,3,4,5],false),(0xf0f00000f0f0000,5,[0,1,3,5],false),(0xaa00aa00aa00aa00,5,[1,2,4,5],false),(0xf000f0,5,[0,1,4],false),(0xf000f000,5,[0,1,4],false),(0xcc00cc00,5,[0,2,4],false),(0xcc00cc,5,[0,2,4],false),(0xf000f000f000f,4,[0,1,4,5],false),(0xff000000ff,4,[0,1,2,5],false),(0xff000000ff00,4,[0,1,2,5],false),(0x55005500550055,4,[1,2,4,5],false),(0xff000000ff0000,4,[0,1,2,5],false),(0xf0f0f0f00000000,4,[0,1,3,4],true),(0xff00ff00000000,4,[0,1,2,4],true),(0xcccccccc00000000,4,[0,2,3,4],true),(0x5500550055005500,4,[1,2,4,5],false),(0xffff000000000000,4,[0,1,2,3],true),(0x300030003000300,4,[0,4,5],false),(0x202020202020202,4,[3,4,5],false),(0xc000c000c000c00,4,[0,4,5],false),(0x808080808080808,4,[3,4,5],false),(0x303000003030000,4,[0,3,5],false),(0x3000300030003000,4,[0,4,5],false),(0xa000a000a000a000,4,[1,4,5],false),(0xf0000000f000000,4,[0,1,5],false),(0x8800880088008800,4,[2,4,5],false),(0xf0000000f0000000,4,[0,1,5],false),(0xf000f00000000000,4,[0,1,4],true),(0xf0f000000000000,3,[0,1,3],true),(0xf0000000f0,3,[0,1,5],false),(0xcc000000cc,3,[0,2,5],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(44,[(0,1,2)]),(5,[(0,0,1),(0,0,3)]),(5,[(0,0,1)]),(0,[(0,0,1),(0,0,3)]),(3,[(0,0,3)]),(28,[(0,0,2)]),(29,[(0,0,2)]),(0,[(3,0,1),(3,5,3)]),(8,[(0,0,2)]),(12,[(2,0,2)]),(8,[(0,0,2),(2,0,2)]),(3,[(2,0,3)]),(2,[(0,0,3)]),(5,[(0,0,4)]),(15,[(3,0,1)]),(15,[(3,0,1),(0,1,2)]),(5,[(3,0,1)]),(5,[(3,0,1),(0,1,2)]),(44,[(0,0,1)]),(1,[(3,0,1)]),(12,[(2,0,1)]),(41,[(0,0,2)]),(26,[(0,0,1)]),(1,[(1,1,4)]),(41,[(0,0,1)]),(28,[(2,0,2)]),(29,[(2,0,2)]),(6,[(0,3,4),(3,5,0)]),(1,[(3,0,1),(0,2,4)]),(5,[(0,0,3),(3,5,4)]),(1,[(0,0,2),(3,5,3)]),(3,[(0,0,2),(3,5,3),(1,1,3)]),(41,[(3,0,1)]),(43,[(3,0,1)]),(48,[(1,0,2)]),(15,[(3,0,3)]),(5,[(0,0,3)]),(1,[(0,0,2)]),(1,[(0,0,2),(0,0,3)]),(0,[(3,0,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(1,[(2,0,3),(0,0,2)]),(2,[(3,0,3),(3,5,2)]),(2,[(3,0,3)]),(12,[(1,1,2)]),(28,[(1,1,2)]),(48,[(1,0,1)]),(41,[(3,0,2)]),(5,[(0,0,3),(0,1,2)]),(28,[(3,1,2)]),(1,[(0,0,3)]),(26,[(0,0,2)]),(2,[(0,0,3),(1,5,4)]),(15,[(1,0,3)]),(0,[(0,0,3)]),(26,[(3,0,2)]),(5,[(3,0,4)]),(5,[(3,0,4),(0,3,4)]),(6,[(0,0,4)]),(1,[(2,0,4),(0,0,3)]),(5,[(0,1,2)]),(5,[(0,1,4)]),(5,[(0,3,4)]),(1,[(0,0,3),(0,2,3)]),(1,[(0,0,3),(0,2,4)]),(10,[(1,0,3)]),(13,[(1,0,3)]),(1,[(1,0,3)]),(1,[(0,2,4),(1,0,3)]),(1,[(2,0,4),(3,5,3),(2,0,3)]),(1,[(2,0,4),(2,0,3)]),(1,[(2,0,3)]),(1,[(0,2,4),(3,5,0),(2,0,3)]),(1,[(2,0,3),(0,2,4)]),(1,[(3,0,3)]),(15,[(2,0,3)]),(1,[(0,2,3),(3,0,3)]),(1,[(0,2,4),(3,0,3)]),(0,[(1,0,4)]),(1,[(1,0,4)]),(0,[(1,0,4),(0,5,3)]),(1,[(1,0,4),(0,5,3)]),(0,[(2,0,4),(3,5,3)]),(0,[(2,0,4),(3,5,3),(0,1,2)]),(1,[(2,0,4),(3,5,3)]),(1,[(2,0,4)]),(0,[(2,0,4)]),(29,[(1,0,2)]),(28,[(1,0,2)]),(12,[(1,0,1)]),(28,[(1,0,1)]),(5,[(0,1,2),(3,5,0)]),(29,[(2,0,1)]),(14,[(0,0,3)]),(3,[(1,1,3)]),(3,[(1,1,3),(0,5,0)]),(15,[(0,1,2),(1,0,1)]),(3,[(1,1,3),(0,5,0),(0,2,4)]),(3,[(3,1,3)]),(29,[(0,0,1)]),(3,[(1,1,4)]),(28,[(3,0,1)]),(28,[(3,0,2)]),(29,[(1,1,2)]),(0,[(0,1,3),(3,5,0)]),(1,[(0,1,3)]),(1,[(0,1,3),(0,2,4)]),(1,[(0,2,3)]),(1,[(0,2,3),(3,5,0)]),(1,[(0,2,4)]),(1,[(0,2,4),(3,5,0)]),(1,[(0,2,4),(3,5,3)]),(1,[(1,3,4),(0,5,0)]),(1,[(1,3,4)]),(1,[(2,3,4),(3,5,0)]),(0,[(2,3,4),(3,5,0)]),(1,[(2,3,4)]),(0,[(2,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[6,14,17,19,21,25,27,29,32,33,34,35,36,37,38,40,41,42,43,44,45,46,48,49,51,52,53,56,60],[0,1,2,3,4,5,7,8,9,10,11,12,13,15,16,18,20,22,23,24,26,28,30,31,39,47,50,54,55,57,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x40,0x4000,0x20000,0x80000,0x200000,0x2000000,0x8000000,0x20000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x1000000000000000]
def stop_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000,0x8000000000,0x800000000000,0x4000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 173 173 34359738367 29 35 34359738368 (ofL [34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[17,9,15,10,23,6,31,8,24,41,12,5,21,28,25,14],[26,47,33,19,44,3,40,13,16,4,53,2,11,29,46,7],[22,0,48,75,52,50,1,30,51,39,18,59,54,20,60,35],[43,72,79,63,32,34,110,37,115,66,27,49,36,38,80,74],[98,58,81,78,89,62,173,97,113,174,45,67,175,176,142,90],[117,179,186,146,183,177,180,193,71,106,92,178,187,192,42,204],[105,88,194,196,201,203,205,181,191,195,198,206,147,231,93,86],[184,185,188,190,199,207,208,209,111,69,189,200,202,212,182,214],[226,227,228,99,242,264,65,215,108,95,210,211,216,217,225,229],[232,234,235,241,244,245,247,252,253,255,256,258,263,70,271,274],[282,284,87,197,218,220,222,224,230,236,238,239,243,246,144,257],[260,266,270,278,279,281,283,94,296,308,100,213,64,148,221,223],[237,240,248,249,254,259,267,269,272,277,120,285,286,288,289,295],[297,303,311,314,315,330,350,351,165,91,140,164,152,76,107,219],[233,250,251,154,261,262,265,268,77,273,275,276,280,287,290,291],[292,130,293,294,299,304,305,306,307,309,310,316,317,318,319,320],[323,327,332,334,335,338,340,346,353,354,356]]
def stop_d_3 : List (List Nat) := [[w163,w164,w165,w166],[w163,w71,w167,w166],[w163,w71,w168,w169],[w170,w163,w71,w165],[w171,w25,w172,w166],[w163,w172,w165,w166],[w173,w0,w174,w64],[w175,w25,w164,w166],[w163,w176,w177,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [0x6b6b]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 9 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w7,w0,w174,w64,w166],[w163,w1,w178,w64,w166],[w179,w163,w25,w1,w166],[w180,w0,w25,w71,w181],[w78,w0,w176,w177,w166],[w16,w182,w1,w64,w181],[w16,w183,w1,w64,w181],[w184,w163,w25,w164,w166],[w163,w22,w165,w64,w166],[w163,w25,w164,w169,w166],[w163,w25,w1,w177,w166],[w184,w163,w25,w185,w166],[w163,w1,w167,w64,w166],[w186,w163,w25,w71,w166],[w187,w163,w25,w71,w166],[w184,w163,w25,w188,w166],[w184,w163,w25,w172,w166],[w184,w189,w25,w64,w166],[w184,w163,w25,w190,w166],[w163,w71,w168,w32,w166],[w163,w1,w168,w169,w64],[w191,w163,w25,w71,w166],[w170,w163,w25,w71,w169],[w170,w163,w1,w165,w64],[w163,w25,w192,w172,w166],[w163,w25,w172,w169,w166],[w171,w163,w25,w71,w166],[w163,w71,w169,w165,w166],[w163,w71,w165,w166],[w163,w193,w165,w64,w166],[w0,w1,w174,w64,w181],[w194,w0,w1,w195,w181],[w0,w196,w174,w64,w166],[w197,w0,w1,w174,w64],[w198,w1,w174,w64,w166],[w199,w1,w174,w64,w166],[w0,w176,w174,w64,w166],[w0,w200,w174,w64,w166],[w197,w0,w1,w201,w64],[w175,w25,w22,w64,w166],[w0,w176,w177,w202,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 9) (nx := stop_x_3) (decHints stop_P 33 [0xf1afb0fe3ff7f8c,0xf6b11f11fe3fe0fe,0xfa1f21f6b21f6b11,0xdc1d02f6ba1f6b02,0x1fb0f6b6b1ddc21f,0xc2fb1f6]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 41 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w203,w0,w204,w25,w64,w166],[w70,w0,w25,w205,w64,w166],[w206,w7,w0,w25,w64,w166],[w203,w7,w70,w25,w64,w166],[w70,w25,w205,w64,w166],[w0,w207,w208,w25,w64,w181],[w7,w0,w25,w177,w64,w166],[w7,w182,w0,w25,w64,w166],[w66,w163,w25,w1,w166],[w209,w0,w25,w1,w64,w181],[w210,w163,w25,w1,w64,w166],[w211,w163,w25,w1,w64,w166],[w180,w0,w25,w1,w64,w181],[w212,w213,w0,w1,w8,w166],[w214,w0,w1,w8,w166,w215],[w70,w0,w1,w216,w64,w181],[w212,w217,w0,w1,w8,w166],[w212,w0,w1,w8,w218,w166],[w0,w1,w219,w165,w64,w166],[w220,w0,w25,w1,w169,w64],[w220,w0,w25,w1,w221,w64],[w0,w25,w222,w1,w64,w166],[w223,w70,w25,w1,w64,w166],[w78,w0,w25,w1,w177,w166],[w0,w1,w8,w177,w224,w166],[w78,w19,w0,w1,w177,w166],[w78,w0,w1,w177,w225,w166],[w78,w226,w0,w1,w177,w166],[w227,w182,w0,w1,w64,w166],[w182,w25,w1,w15,w64,w166],[w0,w25,w1,w228,w64,w166],[w229,w0,w1,w64,w202,w166],[w230,w16,w0,w1,w64,w166],[w231,w16,w0,w1,w64,w181],[w16,w232,w233,w1,w64,w181],[w16,w233,w1,w68,w64,w181],[w234,w16,w0,w1,w64,w181],[w235,w0,w25,w1,w64,w166],[w16,w182,w25,w1,w64,w166],[w16,w0,w236,w1,w64,w166],[w184,w163,w25,w22,w64,w166],[w237,w163,w25,w1,w32,w166],[w163,w25,w22,w169,w64,w166],[w203,w163,w25,w1,w64,w166],[w163,w0,w1,w165,w64,w166],[w184,w163,w25,w238,w64,w166],[w66,w184,w163,w25,w1,w166],[w186,w163,w25,w1,w64,w166],[w187,w163,w25,w1,w64,w166],[w184,w163,w25,w193,w64,w166],[w184,w163,w25,w71,w166],[w239,w184,w163,w25,w64,w166],[w240,w163,w25,w71,w32,w166],[w163,w1,w168,w32,w64,w166],[w191,w163,w25,w1,w64,w166],[w170,w163,w25,w71,w32,w166],[w170,w163,w25,w1,w169,w64],[w163,w25,w172,w32,w166],[w163,w25,w71,w169,w166],[w171,w163,w25,w1,w64,w166],[w163,w1,w169,w165,w64,w166],[w163,w1,w165,w64,w166],[w0,w71,w165,w202,w166],[w0,w25,w1,w177,w202,w166],[w0,w25,w1,w241,w64,w166],[w223,w0,w1,w64,w202,w166],[w242,w0,w25,w1,w64,w166],[w243,w0,w25,w1,w64,w166],[w244,w0,w25,w169,w64],[w0,w25,w1,w177,w64,w181],[w182,w0,w25,w1,w64,w181],[w194,w0,w25,w1,w68,w181],[w233,w0,w1,w195,w64,w181],[w244,w0,w25,w221,w64],[w245,w0,w1,w64,w181],[w0,w25,w1,w246,w64,w181],[w183,w0,w25,w1,w64,w181],[w0,w25,w247,w32,w64,w181],[w0,w25,w164,w32,w248,w181],[w203,w25,w249,w64,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 248 [0x2b8dfb78d0e3c9ca,0x3d6dfb3d3c3cfb6d,0xb0ffb9ca5bbb3cfb,0xf6b6d76f76f6dfb,0xe0f62f76f6d6b6b0,0x21ff7f660df8c11f,0x6b1d80f6b6d6d2c2,0xba1f8c0e4b5b1c8c,0x6b62f5b02f00facf,0x3fe3fac02f5b61f8,0x8c91f1af1af9b1f4,0x76f8c8c1dc2f5b4b,0x11f63f6d76f6d53f,0xbb1f76fe3f12f71f,0x3f12f71f6d73f1e6,0x76fd2f83f6b6b6df,0xc1f22fdb6b71f95d,0xfe2f72f6b822f72f,0xf3f1e9e2f82f6bc1,0x790df86f1e9790df,0x71f1df2f790dff2f,0x92f04f6be2fdc93f,0xb91f6b6b1ddc1e6b,0x6b1d14f6b04f93f6,0x6b92f6b1d82fdc8c,0x8cbb8c6b6bdcdc6b,0xbb32fbb6b6b92f6b,0xbfb91fbbbb6b6bbb,0xc1e8cbb5c5cac8cf,0xb02fa2fdcdc1ebbd,0x42f85bccbb5b42f4,0x1ebbdc1e8cbb5c5c,0x90df2ecc6bccdcdc,0xf2af6d1e6b6d80fc,0xc9c8c8c2b2c61fa2,0xb5b3c3c1e8c9c9c3,0x5]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w231,w0,w25,w249,w64,w166],[w203,w0,w25,w250,w64,w166],[w182,w0,w25,w71,w64,w166],[w0,w25,w196,w177,w64,w166],[w203,w251,w0,w25,w64,w166],[w203,w0,w1,w174,w64,w166],[w0,w25,w1,w174,w64,w166],[w0,w1,w174,w64,w166],[w252,w0,w25,w1,w64,w166],[w0,w25,w1,w201,w64,w166],[w253,w182,w0,w25,w64,w166],[w175,w0,w25,w1,w64,w166],[w197,w0,w1,w254,w32,w64],[w0,w1,w8,w174,w64,w166],[w0,w176,w177,w64,w166],[w0,w1,w201,w8,w64,w166],[w182,w1,w15,w8,w64,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 41) (nx := stop_x_4) (decHints stop_P 42 [0x9c9cb2f7d9c3ca9c,0xffb03fa2f1cb2ffb,0xf0e9cc3fb3fa3fb0,0x1c24f4b05ffbfbf4,0xc08f9cc3fa1f9c1c,0xcac5b5bacacbdac9,0xa]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 97 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w21,w0,w1,w8,w177,w64,w166],[w255,w0,w25,w169,w64,w166],[w43,w0,w204,w25,w64,w166],[w256,w0,w204,w25,w32,w64,w166],[w0,w204,w25,w169,w64,w166],[w203,w0,w204,w1,w8,w64,w166],[w7,w43,w70,w25,w64,w166],[w70,w0,w25,w257,w32,w64,w166],[w70,w0,w1,w205,w8,w64,w166],[w7,w258,w70,w0,w25,w64,w166],[w256,w7,w70,w25,w32,w64,w166],[w7,w70,w0,w25,w169,w64,w166],[w70,w0,w1,w8,w259,w64,w166],[w206,w7,w0,w1,w8,w64,w166],[w203,w7,w70,w1,w8,w64,w166],[w70,w25,w257,w32,w64,w166],[w70,w1,w205,w8,w64,w166],[w7,w258,w70,w25,w64,w166],[w7,w70,w25,w32,w64,w166,w215],[w7,w70,w25,w169,w64,w166],[w7,w67,w25,w169,w64,w166],[w7,w0,w25,w32,w260,w64,w166],[w7,w25,w15,w169,w64,w166],[w16,w7,w25,w169,w64,w166],[w0,w208,w25,w32,w64,w166],[w7,w0,w25,w169,w64,w181],[w0,w208,w25,w32,w64,w181],[w7,w0,w25,w221,w64,w181],[w69,w7,w0,w25,w64,w166],[w7,w0,w25,w259,w64,w166],[w203,w7,w0,w25,w64,w166],[w7,w0,w25,w165,w64,w166],[w231,w7,w0,w25,w64,w166],[w261,w0,w25,w32,w64,w166],[w7,w262,w0,w25,w32,w64,w166],[w0,w1,w8,w263,w64,w166],[w7,w0,w1,w8,w177,w64,w166],[w264,w0,w1,w8,w64,w166],[w7,w182,w0,w1,w8,w64,w166],[w66,w70,w0,w1,w8,w166,w215],[w265,w0,w1,w8,w64,w166],[w0,w25,w1,w266,w64,w166],[w66,w0,w25,w1,w202,w166],[w267,w66,w0,w25,w1,w166],[w66,w0,w25,w1,w64,w181],[w66,w0,w25,w71,w64,w166],[w66,w262,w0,w1,w8,w64,w166],[w268,w0,w1,w8,w64,w166],[w0,w25,w1,w269,w64,w166],[w43,w163,w25,w1,w64,w166],[w270,w0,w25,w1,w64,w181],[w43,w0,w25,w1,w248,w64,w181],[w271,w258,w0,w25,w64,w166],[w271,w0,w25,w32,w64,w166,w215],[w271,w0,w25,w169,w64,w166],[w67,w213,w70,w0,w1,w8,w166],[w272,w213,w0,w1,w8,w64],[w213,w70,w0,w1,w8,w77,w166],[w67,w258,w0,w1,w8,w166,w215],[w258,w0,w1,w8,w77,w166,w215],[w214,w70,w0,w1,w8,w166],[w212,w258,w0,w1,w8,w166],[w273,w70,w0,w1,w8,w64,w166],[w70,w0,w1,w216,w8,w64,w166],[w258,w0,w1,w219,w8,w64,w166],[w258,w70,w0,w1,w8,w64,w181],[w70,w0,w25,w1,w216,w64,w166],[w258,w0,w25,w1,w219,w64,w166],[w258,w70,w0,w25,w1,w64,w181],[w258,w70,w0,w25,w71,w166],[w274,w0,w1,w8,w32,w64],[w275,w70,w1,w8,w64,w166,w215],[w70,w0,w1,w8,w276,w166,w215],[w70,w0,w1,w8,w277,w64,w215],[w70,w0,w1,w8,w278,w64,w215],[w212,w0,w1,w8,w32,w166,w215],[w70,w0,w25,w71,w32,w166,w215],[w70,w0,w1,w8,w279,w64,w215],[w212,w280,w0,w1,w8,w32,w166],[w206,w280,w0,w1,w8,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 97) (nx := stop_x_5) (decHints stop_P 981 [0x1ebb0e4cbb3cbb7b,0x1e3c5b5bbbbb5b9c,0x9c1b0ebb9c9c3ebb,0xc9c1e3c9c9973c77,0xb5b1b1b991b1b773,0x79c9b9cbb2b2b995,0xe9c00f3c3cb0f9c7,0xd1d9c1d5b5bbbbb0,0xb0f6a8bbbbb9c9c1,0x77fb1b1bfb1b3c1b,0x993cfb1e3cfb993c,0x3c8dab99fb3d1b1b,0xc0c0e1b18ffb1b1b,0xe0f3be0f3b3b27b6,0x3c2b0e3ce3f73c8d,0x11fa3c8d2cfb9bfb,0xc3c3c21ffb2bd1f,0xdfb11f78d62b8b8b,0xfb1b1b9b9b21f2b8,0xb18ffb1e9b1b1bfb,0x3b3b18ffb9b9b1bf,0xb2efba1f6dfbfb3d,0x1e3cfb8da1ffb6d3,0xfb6d0dfb0e3cfb6d,0xfb3d3d6dfb3d3c3c,0x3c3cfb1dfb1d3c0e,0x1dfbfb3c3c0efb1d,0x773c3cfbfb1d1dfb,0xfb1dfb2e3c1d2e3c,0x3c3cfbfb1d1dfb1d,0xbbb7afb1bfb9c2b0,0xc3c1ebb3c0ebb77b,0x32fbbbb1d1d3cfb3,0xbfbfb8c40fbb3cbb,0xababbbbb1d1d3eb,0xbb2af000e99bbb90,0xbbd1fbb9b5e09b9b,0xbb0e5cbb2b2b9b9b,0xbbbd1fbb1dbb2bbb,0xbbb1d1d8c2bbb8cb,0x900fcfcbb2b1d1e2,0xc02af000e99bbb90,0xd1f2e09b9bbb02f5,0xb2b9b9bbbd1fbb9b,0xdbb2cbbbb0e5cbb2,0x2cbb8cbbbbd1fbb1,0x1d2c0e2bbb1d1d8c,0xb77e3f80f2ea2b2b,0x5be3f3c1c1caa2b2,0xc80f3ce3f80f3c5b,0xb2b1dbbaabbbbaa2,0xb0ebb3c1daabbbb2,0x1f8c8c2ea771d1d2,0xf3c1c1caa7761f1,0x2b3c21f8c3c5b5bb,0xbb0e1cbbaa2b8c2b,0xbb8cbbbb5b5b1d1e,0x2bbb1daa1d1d8c8c,0x72bbb71d1d0e2bbb,0xaa1d1db1f11f1d1d,0x5b5b9c9c1c1caa77,0xab0e2b1dfbfb1d1d,0x5b5b30f7d5c5cab,0x1f5e9b7d30f9b9b0,0xc0c7acd9b9bd1fd,0x8b38b8b66acfb1d6,0x1ffb670faa8b8b36,0xdadad330c0c8b8b6,0x30c0c336b1ffb1d1,0xc3c7c6b3c7c1e3b3,0xe6b1e3c6b4b6b4b3,0xc1c7c6d6b6b3c6d1,0xcccc550df6d5b5b1,0xb43f6d550df43f6b,0xd3e6b00f0e6bc2f6,0x2e6bfb1c1c550df6,0x9c6b6dfb9c9c6bfb,0x6b6b4b4bfb6d6b6b,0x6b34f62f5b5b2c6d,0x5b5b6b43f6d2c43f,0x5b6d2c6b5b5b6b6b,0xc3c2b2b1ea6b6b77,0xa2c0e6b1c1c6b7c3,0xc3322628b6c5b5ba,0xc7c7c3c7c1e3b0c0,0xc3ccccc6bcccc3c3,0xc7c6d6b6b3ecc1c1,0x96b4c4c6b5b5b3cc,0xf6b560df6b6b95d9,0x95d8e95d53f91fc2,0xf5b62f5b2b4b4b5d,0xc62f62f5b5b63f62,0xc660df1e5b0e62f2,0xbbb62f5b5b660df2,0x9c3c1c1caa77c7c5,0xc7cfb6de3ffb5b5b,0xbfb40fb3d6d0dfb7,0xb9c0ebb4c4c77bbf,0xbfbfb1ebb8cfb5b5,0xb63af10f6620cbbb,0xb69cfb67bfb7b667,0x12f68b7b7b71f22f,0x3b3b7b7b12f4e27b,0xf7b1e23c7c3b7b7b,0xcc6c220c6c3c7c71,0xa243f4b6b9c6b21c,0x6dafbcc6b43f6b4b,0x80f73f6b6d6b4ccc,0xf1ca6b6d43f4b6b,0xb6d2c43f73f6b4b8,0xc9c80f2e6b80f6d6,0x9c80f6b6b0d9c3c9,0xc6b6b9c3d3c0ea9c,0x669d3d80f3c9c9c3,0x638b68b0e69cfb9d,0xe9c3dcd27b7b538b,0xf0d67b7b238b66b0,0xb9c7bfb7b667b63a,0xfb69cfb0e67]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w212,w281,w0,w1,w8,w166],[w282,w212,w0,w1,w8,w32,w166],[w212,w0,w1,w8,w32,w166,w283],[w284,w212,w0,w1,w8,w32,w166],[w212,w285,w0,w1,w8,w32,w166],[w212,w0,w1,w8,w169,w166],[w0,w25,w1,w286,w219,w64,w166],[w0,w25,w1,w219,w169,w64,w166],[w220,w0,w25,w1,w32,w64,w166],[w70,w233,w25,w1,w32,w64,w166],[w70,w0,w25,w1,w169,w64,w181],[w287,w0,w25,w1,w32,w64,w181],[w220,w0,w25,w1,w32,w64,w181],[w70,w233,w25,w1,w32,w64,w181],[w70,w0,w25,w1,w221,w64,w181],[w70,w0,w25,w1,w32,w248,w181],[w70,w25,w249,w32,w64,w166],[w70,w0,w25,w71,w68,w166],[w70,w0,w25,w71,w169,w166],[w70,w0,w25,w288,w32,w64,w166],[w0,w25,w288,w32,w64,w166],[w206,w0,w25,w1,w64,w166],[w203,w70,w0,w25,w1,w64,w166],[w70,w0,w25,w1,w165,w64,w166],[w182,w70,w1,w8,w64,w166],[w70,w0,w1,w8,w177,w166],[w203,w24,w70,w1,w8,w64,w166],[w203,w19,w70,w0,w1,w64,w166],[w0,w25,w289,w169,w64,w166],[w290,w0,w25,w1,w64,w166],[w0,w25,w291,w169,w64,w166],[w78,w0,w25,w71,w169,w166],[w0,w25,w1,w292,w64,w166],[w78,w203,w0,w25,w1,w64,w166],[w78,w0,w1,w8,w177,w166],[w227,w0,w1,w293,w64,w166],[w294,w0,w1,w169,w64,w166],[w203,w227,w0,w1,w64,w166],[w231,w227,w0,w1,w64,w166],[w227,w262,w0,w1,w32,w64,w166],[w0,w1,w295,w68,w64,w166],[w0,w1,w295,w169,w64,w166],[w0,w25,w1,w293,w64,w166],[w67,w182,w0,w1,w8,w64,w166],[w67,w182,w1,w8,w64,w166],[w296,w297,w0,w1,w8,w32,w64],[w297,w0,w1,w8,w32,w64,w298],[w299,w297,w0,w1,w8,w32,w64],[w297,w300,w0,w1,w8,w32,w64],[w301,w0,w1,w8,w260,w64,w166],[w0,w25,w302,w32,w64,w166],[w303,w0,w25,w1,w64,w166],[w231,w0,w25,w1,w15,w64,w166],[w262,w25,w1,w15,w32,w64,w166],[w0,w25,w1,w304,w32,w64,w166],[w16,w0,w1,w169,w64,w202,w166],[w16,w0,w1,w169,w64,w181],[w16,w233,w1,w32,w64,w181],[w16,w0,w1,w68,w64,w181],[w16,w0,w1,w221,w64,w181],[w16,w0,w1,w32,w248,w64,w181],[w16,w0,w1,w195,w64,w166],[w229,w0,w25,w1,w64,w166],[w16,w0,w1,w165,w64,w166],[w231,w16,w0,w25,w1,w64,w166],[w305,w0,w25,w1,w32,w64,w166],[w16,w262,w25,w1,w32,w64,w166],[w16,w0,w306,w1,w32,w64,w166],[w184,w163,w0,w25,w1,w64,w166],[w163,w307,w25,w1,w32,w64,w166],[w163,w0,w25,w1,w169,w64,w166],[w184,w163,w25,w1,w64,w166],[w240,w163,w25,w1,w32,w64,w166],[w170,w163,w25,w1,w32,w64,w166],[w163,w25,w71,w32,w166],[w163,w25,w1,w169,w64,w166],[w199,w25,w1,w169,w64,w166],[w0,w25,w71,w169,w202,w166],[w203,w0,w25,w1,w64,w202,w166],[w0,w1,w165,w64,w202,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 97) (nx := stop_x_5) (decHints stop_P 948 [0xb7b23c7cf3f7b1e2,0xf27b7b28db945127,0x6d223c7c3b3b7b83,0x2f6b1d4c80f1ca6b,0xb05b5cac1c8c4c7d,0xb91bdb22feb1c4ca,0x1d6b22f5cac5bbb2,0x5b4bfc04b5b0fc8c,0xac5bbb2b9985cc1f,0x85c5c8c1d6bc1f5c,0xb1b3c9c1b9b0e99b,0x3c9c9b9b1e1b3e91,0xb0e79c88dbdb9b9c,0xb3c88dcdc76b79c9,0x6b9c1e81e6b9c0e9,0xe9c3c0e79c9c8c0e,0xc9c3c9c9c3c6b6b1,0xb6b9c9c0d8c9c8c8,0xd0e9cd99000d3d06,0x9babab1b1bcdcd9c,0xeac72f8daccdcd9b,0xffb4c4cacac4cfb1,0xeac9c9c0d0eac11,0x8c21f5bac8cafb1c,0x5b4dacccbba4bd2f,0xb8b8b8c0de2f1d6b,0x8b7b6ad69cfb2e67,0x9c7bfb7b60e8b68b,0x1cac5b9c669cfb66,0x7cbb3cbbbb5bac9c,0x773ebb4c4c0e6b0e,0x1c1cbbbb6b6b5b5b,0x1e3c4c4c1c1c6b6b,0x8d77bbbb7cac1e6b,0x771ebb4c4c6b6b8c,0x9c6bbbbb6b6b5b5b,0x8d3c3c1e6b7c0e6b,0x8d6b6b1ddc1e6b8c,0xc3e6b00f6bac8d1d,0xaac1c4c4c1c1caca,0x86f7b668c8d82f8c,0x4f93ff2f82f8b8b,0x3c1e4b663b3b3c7c,0x663bcc4b4b9c9c3c,0x92f63bbd3c7c4b4b,0xc6b69c6b4b4bcccc,0xb7c889b9b3c9b4bc,0x83c4c4c9b4c881e6,0x6bfb83cfb6b7c9b8,0x6b0e7c6b7c3c3c7c,0x7c9c3c4c4c8c4c6b,0x1c1e3c0efb8c7c8c,0xac8cacfbac3c3c1c,0x4cacfb7cac7c9c7c,0xe6ad6692fac70f4c,0x91b943cbcb39cfb1,0x6638b8b6c3cbcb3,0xabab3e95c5c1e90,0xc7cac8c1c1c1edc0,0xe3c7c7c4c4cfbaca,0x14f7cac7c8c8cac1,0x1c0ab01ca1da2fac,0x2f8c6b7c42f00f4c,0xc5c5c8c8c5c4b4bb,0xcbb8c8cbb5b5b8c8,0x3f8c8c81f6b6b8c8,0x4b4b03f13f81f8c1,0xfa3f095d03e9ebeb,0xfb3f5d95d0e98828,0xf5b4b4b81f81f28,0x5b1e6b80f5b5b9b8,0x6b80fbb9b80fbb5b,0x3f9b8880fb3f881e,0x5c4b4b6b13f4b4b1,0x5b5b8c8c5c5c8c8c,0x6b6b8c8cbb8c8cbb,0xf81f8c13f8c8c81f,0x8dc95c4b4bc3f13,0x9b40f1c0e4b13ffc,0xb40fbbdcdc881e1c,0xc40f9b1e8ccccbb9,0xc4cfb0eac8cacccc,0xc8c42facac8c40f4,0x4b4bacac40f8c8ca,0xb6b6b1e1c8c40f1c,0xccccbb8c40fbb5b5,0x4b40f8c40f8c6b6b,0x1ca24f05ff4fac4b,0x81f4c1cbcab03f1d,0x6b4c9b5c1b81f0eb,0x80f6d08fcc6da43f,0x44f6b91f95ddb80f,0xaf5b5c4bac1cbb79,0x8c25f8c15f91f1d1,0x4af6b6b6d96f1e6b,0x6db6f38fa6fc2f6b,0x6d6b6b00f6b80f6b,0x5dc6f6d6b6b48f6b,0x4f35f44fdb6ba6f9,0x45f74f64f6b5d985,0x48f6b0e9d6f991e8,0x8874fdcdc35f1e6b,0xb23f6b5e99e8dbdb,0x6b55fa6f1d1af1e6,0xaf6b00f6b45fdc8c,0xb23f6b1d1e6b65f5,0xc6b7c1e6bdcdc6b6,0xc3e6b3c3c7c7c3c3,0xcbb8c3c3c6b6b7cd,0x4fbb6b6b23f6b0e8,0x2f0ebb6b0ebb75f8,0x42fbbbb6b6bbbbb3,0xc8c7c15f58face6f,0xc6b42ff6f1d84fa1,0xbbb6b6b65f6b25f8,0x1c1c6b1c6bbb75f6,0x1c6bcc6bccdcdc6b,0x5b5b1e4b6b1c1c6b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w230,w0,w25,w1,w64,w166],[w267,w0,w25,w71,w169,w166],[w308,w0,w25,w1,w64,w166],[w203,w267,w0,w25,w1,w64,w166],[w244,w0,w25,w32,w64,w166],[w0,w25,w71,w169,w64,w181],[w203,w0,w25,w1,w64,w181],[w231,w0,w25,w1,w64,w181],[w232,w233,w0,w25,w1,w64,w181],[w194,w0,w25,w1,w32,w64,w181],[w233,w0,w25,w1,w68,w64,w181],[w244,w0,w25,w32,w64,w181],[w0,w25,w71,w221,w64,w181],[w0,w1,w195,w64,w181],[w309,w0,w25,w1,w64,w181],[w234,w0,w25,w1,w64,w181],[w0,w25,w22,w32,w248,w64,w181],[w0,w25,w249,w68,w64,w166],[w0,w25,w249,w169,w64,w166],[w310,w0,w25,w249,w32,w64,w166],[w0,w25,w71,w169,w64,w311],[w203,w0,w25,w71,w64,w166],[w0,w25,w71,w165,w64,w166],[w231,w0,w25,w71,w64,w166],[w262,w0,w25,w71,w32,w64,w166],[w0,w25,w312,w32,w64,w166],[w245,w0,w25,w1,w64,w166],[w203,w0,w25,w313,w1,w64,w166],[w0,w25,w313,w1,w64,w166],[w203,w0,w25,w196,w64,w166],[w203,w0,w25,w1,w64,w314,w166],[w203,w0,w25,w1,w177,w64,w166],[w0,w25,w1,w177,w64,w166],[w223,w0,w25,w1,w64,w166],[w0,w25,w1,w315,w64,w166],[w231,w0,w316,w25,w1,w64,w166],[w231,w182,w0,w25,w1,w64,w166],[w182,w0,w25,w1,w64,w166],[w231,w0,w25,w236,w1,w64,w166],[w0,w25,w236,w1,w64,w166],[w0,w25,w1,w254,w32,w64,w166],[w317,w262,w0,w25,w32,w64,w166],[w203,w1,w249,w8,w64,w166],[w231,w0,w1,w249,w8,w64,w166],[w203,w318,w1,w8,w64,w166],[w231,w318,w0,w1,w8,w64,w166],[w203,w0,w1,w250,w8,w64,w166],[w182,w0,w71,w1,w8,w64,w166],[w319,w0,w1,w8,w64,w166],[w203,w320,w0,w1,w8,w64,w166],[w320,w0,w1,w8,w64,w166],[w0,w196,w1,w8,w177,w64,w166],[w203,w251,w0,w1,w8,w64,w166],[w226,w203,w0,w1,w177,w64,w166],[w226,w203,w0,w1,w64,w166],[w9,w0,w1,w8,w177,w64,w166],[w24,w0,w1,w8,w177,w64,w166],[w0,w25,w1,w8,w177,w64,w166],[w19,w0,w1,w177,w64,w166],[w0,w1,w177,w225,w64,w166],[w226,w0,w1,w177,w64,w166],[w253,w182,w0,w1,w8,w64,w166],[w321,w182,w0,w1,w8,w64,w166],[w24,w182,w0,w1,w8,w64,w166],[w182,w0,w25,w1,w8,w64,w166],[w19,w182,w0,w1,w64,w166],[w182,w0,w1,w103,w8,w64,w166],[w179,w262,w0,w1,w8,w64,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 97) (nx := stop_x_5) (decHints stop_P 875 [0xc4c1c1c6b6b07fac,0xf6b1d84fb2f6b4,0xbb6b6b9cacac1e6b,0xbb8c9cbb8c6b6b77,0xccccc6bac68fac7e,0xc3e6bac6b1dfb4c4,0x1b1b8ca1cfbfb0ea,0x1e9bb992e0abab00,0xbb85fdcbbbb9b3e0,0x2bbb8c8cbb9b9bbb,0xbb2bbb5c5c6b8c8c,0xb85fdc0ebb1e2bbb,0xbac8c5b5bbb2b6b2,0x8c8c4b4b94facac2,0x2b8c1e5bacac8c2b,0xb5b6b6b17fac5bac,0x5b1d2b03f6b4b4b5,0x4b6bac5bac2b6b1e,0xa3f8c5b5bcc62fac,0xb95f5b4bfc0ebf7f,0xf95f86b5bbb5b5b4,0xe0fcfc0099a5fb3,0xbb9bdc2e01e9bb99,0xb9b9bbbbb27fdcbb,0xc6b8c8c2cbb8c8cb,0xb1e2bbbbb2bbb5c5,0x2b2b6b2c27fdc0eb,0xc0e6bb5fcc9b2e2c,0x2c80fdcdca5f1e8c,0xb2c9b2c3e85b5b2c,0xe5b2c2b2c1e4b0e5,0xac2cac8c5b5b1e80,0xc2c8c8c4b4b78fac,0xbac2c8c1e5bacac8,0x4b5b5b6b6b88fac5,0xb1e5b1d2cc3f6b4b,0xfc6af6bac5bac2c6,0xcbbbb9b9b2b2c7af,0x79b770e3c8e9b0e3,0x9b31f31fbbbb5b5b,0xf0e3cbbbb8c3c31f,0xe8c0e3c9c3cc5f31,0x1f5b5b73c770e3c4,0x1fbb7d1bbbbbd5f3,0x9c8c2bbb8c31f2b3,0x2b1ebb2bbb5c5cdc,0x8caabb2bdc2b5b1e,0xc3c779c9c8c98f8c,0x2b2b8c8c3c8cc5f8,0x8c5baa2b0e8c1c1c,0x8cbb8c8cbb5b5b2b,0xaa1cbb1cbb1c6b0e,0xbbb2bbbbb75f6bbb,0xb5b5b2bbb5baa0e2,0x6be5f9c72bbb76b6,0xc6b9c9cd5f77aa6b,0xbdc5baa2b0e6b1c1,0xcdb7a042b2b5b5b2,0xc5e91e1b0030f7d9,0xc9b9b5b5b1b1b3c9,0xc1c1c6bcccdcd3c9,0x80fcccc5b5b3c2ec,0x8afcc00fcc6b6b6d,0x2af6d6b6bccccb5f,0x1c8c8c1ca8c37fac,0x7f8c8c1eac8c8c1c,0x37f8c4b4bfbfbac3,0xfacaaac8caa37f8c,0x1c1c2b2baa2b2bf5,0xcfb5b5b47f8c2bac,0x8c06facacf5ffba8,0x2ffb1c1c61ffba8c,0xbfb57ffba8facac8,0x9cd90df94ffbe6ff,0xac5b5bacacfbbd1e,0xfb0ecc1c1cacccac,0x8c8ccccc5bcccc5b,0xeccf6faccc8ce2f,0xcc1dfb2af8c8af8c,0xccc1ccc1caccc9af,0xcdc6b6b1ecc6bcc1,0xc8d5bcccc5b6bccd,0x8df4faafacac1daa,0x5f14f5b5b1c1c16f,0x7facacfbfbb1f8d0,0x6bac8d7d8de5f7d1,0x6b1d84ff4fa4f24f,0x4b1c1c1e6bac6bac,0xcabbafdcdc6b6b4b,0x63b6bb30fab4c1cb,0x3b3b3c3cc5f3c7c6,0x660c0cad5f7ba633,0xb698f0c3b68d8d33,0x330c0c8b8be5f7d8,0xc0c1c8cac8dad7b,0xfb8cfb338b8bfbfb,0x47f68bf5f670fafb,0xccc8c8cac9cac61c,0xc1c7bacac4b4b66c,0xb670f667f9c670f1,0xc1cac9cfb1eacbd8,0xac5b5bacacf2f9c1,0xfb93f6acac1c1cac,0x6ac6acacb8facfb6,0xc6ac9cfb6ac5b5b6,0x6ac6b0e604f6c0fc,0xb7bc8f7bcafac16f,0xc1cacac8dacac7d8,0x38b8b6c9c9c5b5b1,0x67b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 228 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w7,w21,w0,w8,w169,w64,w166],[w322,w0,w1,w8,w169,w64,w166],[w323,w0,w1,w8,w169,w64,w166],[w21,w43,w70,w1,w8,w64,w166],[w21,w258,w70,w1,w8,w64,w166],[w21,w70,w1,w8,w32,w64,w166,w215],[w21,w70,w1,w8,w169,w64,w166],[w67,w21,w1,w8,w169,w64,w166],[w21,w0,w1,w8,w32,w260,w64,w166],[w69,w21,w0,w1,w8,w64,w166],[w203,w21,w0,w1,w8,w64,w166],[w231,w21,w0,w1,w8,w64,w166],[w7,w0,w33,w25,w64,w166],[w255,w0,w25,w32,w64,w166],[w255,w0,w1,w8,w169,w64,w166],[w43,w0,w204,w1,w8,w64,w166],[w256,w0,w204,w1,w8,w32,w64,w166],[w0,w204,w25,w32,w64,w166],[w0,w204,w1,w8,w169,w64,w166],[w7,w0,w25,w32,w64,w166,w324],[w7,w43,w70,w1,w8,w64,w166],[w7,w43,w0,w25,w64,w166],[w70,w0,w1,w257,w8,w32,w64,w166],[w7,w258,w70,w0,w1,w8,w64,w166],[w256,w7,w70,w1,w8,w32,w64,w166],[w7,w70,w0,w25,w32,w64,w166],[w7,w70,w0,w1,w8,w169,w64,w166],[w70,w1,w257,w8,w32,w64,w166],[w7,w258,w70,w1,w8,w64,w166],[w7,w70,w1,w8,w32,w64,w166,w215],[w7,w70,w25,w32,w64,w166],[w7,w70,w1,w8,w169,w64,w166],[w7,w67,w25,w32,w64,w166],[w7,w67,w1,w8,w169,w64,w166],[w7,w0,w1,w8,w32,w260,w64,w166],[w256,w7,w0,w25,w32,w64,w166],[w7,w25,w15,w32,w64,w166],[w16,w7,w25,w32,w64,w166],[w325,w7,w0,w25,w64,w166],[w7,w0,w25,w32,w64,w166,w181],[w7,w0,w25,w32,w64,w181],[w197,w7,w0,w25,w32,w64],[w7,w0,w25,w68,w64,w166],[w7,w0,w25,w169,w64,w166],[w310,w7,w0,w25,w32,w64,w166],[w69,w7,w0,w1,w8,w64,w166],[w7,w0,w1,w8,w259,w64,w166],[w0,w1,w8,w259,w64,w166],[w203,w7,w0,w1,w8,w64,w166],[w231,w7,w0,w1,w8,w64,w166],[w261,w0,w1,w8,w32,w64,w166],[w7,w262,w0,w1,w8,w32,w64,w166],[w66,w0,w1,w8,w64,w166,w326],[w66,w70,w0,w1,w8,w64,w166],[w66,w70,w0,w1,w8,w166],[w78,w66,w0,w1,w8,w166],[w256,w66,w0,w1,w8,w64,w166],[w66,w0,w25,w1,w64,w166],[w66,w0,w71,w1,w8,w64,w166],[w310,w66,w0,w1,w8,w64,w166],[w327,w0,w1,w8,w64,w166],[w211,w70,w0,w1,w8,w64,w166],[w78,w211,w0,w1,w8,w64,w166],[w256,w211,w0,w1,w8,w64],[w43,w70,w0,w1,w8,w64,w166,w215],[w43,w70,w0,w25,w1,w64,w166],[w78,w43,w0,w25,w1,w64,w166],[w227,w43,w0,w1,w64,w166],[w43,w0,w1,w8,w328,w64,w166],[w43,w0,w1,w8,w260,w64,w166],[w0,w25,w1,w329,w64,w166],[w43,w0,w25,w1,w64,w202,w166],[w267,w43,w0,w25,w1,w64,w166],[w43,w0,w25,w1,w64,w181],[w43,w0,w25,w71,w64,w166],[w330,w0,w1,w8,w64,w166],[w331,w0,w1,w8,w64,w166],[w43,w332,w0,w1,w8,w64,w166],[w333,w0,w1,w8,w64,w166],[w43,w262,w0,w1,w8,w64,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 228) (nx := stop_x_6) (decHints stop_P 2877 [0xabb7b77a3b776c77,0xb67b6771da3b7b3b,0xc8b8b0c4b4c4c4bb,0xb7b63360e0b63660,0x773b72279d0e6bbb,0xc4b4b60e4c64bbb,0xc630b0b3660c8b8b,0xe6f0fbb67c7c7b67,0x447b1172727229d1,0x3b7b3b47b777b422,0x17b7747c7b7c7c3b,0xa2a221e47b730df1,0x7b227b6b7bfb7ba2,0x7baa7b0d7b7c7c3e,0x3dcd1efb7b3d7c7b,0xfb7b7272720f0e7b,0x7b777b7b227b6b7b,0xfb7b1efb7b7b7c1e,0xb1e7c777c7c20f7b,0xc7c226b6b3b3b7b7,0x1fb40433b3bfbfb7,0x77b0ea0ca0ca7a7b,0x1c1c7ba3baa2b2b7,0xcb2c2ccb7c227b6b,0xca0c0ea7c7b3b0ea,0xbaa77b0f7b7b0ea0,0x7b7c7b7c1c1c7ba3,0xc7b3b1ea38b8b37c,0xbad8bad8baa2b2b7,0x1c6ba1daa77aa7b7,0xea38b8b362266b1c,0x3e72b2baafbfb1d0,0xb2e09b3e01c01c00,0xa5e1b9b1b3e03e75,0xb7e02b2eabb5ea0a,0xbc0e01b002b2c2c2,0xb5b4e09b7e0bc0bc,0xbbb00fe0de1b1e05,0x1e9b1ebbe0f2ebb9,0x3b0e4c3b4bbb0e3b,0xc3b0e8b3b0c4b4b,0x333b0e0b3b363b0c,0x6bbbbe0fbbbb1e3b,0xb70c70c60c10e3b6,0x1171713b61e3b673,0xb3114b4c4c4b4774,0x441b1b11f1b438b8,0xcb69b63b2b0b2b0b,0xab1b9bab1b9b21f3,0xfbb1b11f3c091b0,0xd1b1b9b1b1b9b1ba,0xb9bdb9b01b21f1b0,0xe09b9bbbbb9b9b09,0x9bbb05b0e9b5b9b0,0x9b9b09b09b09bbb0,0xf9c9bbb9bbb1e9b0,0x21e9ba0fbb9cbba1,0xbb7763b3b02f6727,0x68b0c0c64b4c4c4b,0x30b0b33b3b0c8b8b,0x66bb69c9ca1f9cfb,0xb0e09b2e01b03b3b,0x1b9b1b1b005b2b02,0xe2b2c5e0ab1bab1e,0xb2b9b72b7a7a2ca0,0x1b141fb13b1001e9,0x1e3bfb3b77fb1121,0xf1b4fb3d11773bfb,0xc1b1b4e7441b1b61,0x2e1b11f3e1b4c1b4,0x2ea3c5ea9aa0e75b,0x1b61f1b1b91e1b2b,0x2c2b9bb9bb1b2c5e,0xb2b2c2c2b2c2b2c9,0x118ffb157b13b8da,0x23b8dc2f5126b1f1,0x4f3b3b7b3b440df7,0x91f2cfb9bfb3b2b3,0xbdb91b1bb4fb1f1b,0x9901b9b0d1b9b3e1,0x1b1ba773c7aa34f0,0x1b91b92bd1fd1f2b,0xa0f3c1b1b61f3c1b,0x1f1b0d0e1b9b1e1b,0xd3c53f9b9b1e91b9,0xb26f71fa23b663f8,0x953f3b3b12ffb7b2,0xb5511fbfb1b1b119,0xfb88999b9b73f9b9,0x8ffb9b9b515fb18f,0x7b7bfb8df3ffb6d1,0xfb2e3b23b23b6b6b,0x6dfbfb3d3b3baa0d,0x49d2ffb3d1efb83f,0x91b73f9b9b3bfbfb,0xb9b9b1b9b9b1b91b,0xb9b1b9b1b1b9b1b1,0x3c83ffb91e9b99b1,0xd2ffb0e1bfba0f3c,0xb99b9b99b9b90dfb,0xfb5e9b99b9b99b99,0x1e9ba0f3cfb3c22f,0xfb1d6b6b7b7bfb1d,0x3b3bfbfb7723b23b,0xb3b3efb22f1d0efb,0xe1bab1b1bab1b1b3,0xe91e1b9b9e1b905f,0x1e3cc1f3c3e9b00f,0xc3b7c3b727271e9b,0xe3b773b3b220e3b3,0xfb3c3cc1f3c7cfb3,0xc2b52b168b3b3bfb,0x1b2b7a72ffb1fb6e,0xe72ba09901b2b2b,0x1b72f9b9bd1faa2c,0xb5b1b21f1e1b5c1e,0xb91f1b1b2c2b1b91,0x2c2b92c2b0e1b2b1,0xde0ab00ab5e00e2b,0xb5e1b9b4e1bde01b,0x9b1ebbe2f2ebb9bb,0xebb9bb01b00fc01e,0x9bbb10fe05e99b91,0xa1e9b1ebb82f2ebb,0xabb2ea0e7bb5ea0a,0xe04c04c000e72b2e,0xe99b93e05b2e09b3,0x2c2b7e02b2c2c2b1,0x9b2e05c00fc02b2c,0x86fd1f3e05b5b3e0,0xb992b99b2b2c0900,0xb02b2b3e01b91b92,0xbb1e2bf2f0e2b2c2,0x9b9b2b72b7a7a2ca,0xaf1e0fc1e01e9b2b,0x92e093f2e09bce0d,0x9b92cbb2b2b92c00,0x2c2b9b2c2b9e05e9,0xb2b2c2b04f2cbb2b,0x1e2b05b1e01e9bb,0x9bee0fc007e2b02b,0xe99b91e2b2c2b3e0,0xb0e71e2b2c2b7e01,0xa9baabb4cbb4cbbb,0x2b9b9bbb9b9bbb0e,0x1e9bbb5b2b2c2c5b,0xc2b3e9ba92f1eabb,0x9bbb0ea9baa2b2c2,0x2c2b2c9b2c2b9bbb,0x2b2c2c2b2b2ea0e7,0xabb4cbb4cbbbb0e7,0xbb1de0fbb0ea14fa,0xb5b0e2b5b2ba1f1d,0x1eabb82f8ce2f3cb,0x3c1d3c22f53faa2f,0xb0ea42faa1e2bc1f,0x2bf2f2b2b1dbb1db,0x1e2b0e7b2f2ea0e,0x1f009b9b03f9bd1f,0xba09b9b0a3f1b1bd,0x2b9b2b2baa2c0e72,0x5b9b9b2c2bdb5c0e,0x2b9b9b2b2c9b9b5b,0x2b9b1e2b2c2b9b2c,0xa3baa2b2b772ea2b,0x40df223b3c1c1c3b,0xdf0ea3bcb3b2ccb4,0x3b1ea92f3ca3b440,0xd3b0caabb3bbb3ba,0xa3b2b8b8b3b1d3b1,0x1daa14fbba3b1d2e,0x3bf0f3bbb1ea771d,0xb1d3b63fa0caa0ca,0xbb1e8b00fea1e8b3,0xbb3f2e8bf0fbbf0f,0xa1e8b6c0e8b6c2e8,0xba3baa77c3f71f2e,0x2f3b70f3b3c1c1c3,0xb12f0ea3b38b8b30,0xd8baaa2f3ca3b2b3,0x1fad8b1d8bf4f1da,0xc6ba1daa77aa05f7,0xd38b8b362266b1c1,0xaab2f1dafbfb0ea1,0xbab00babab0b2b2b,0x6c7d0cebbcbceb0a,0xb135530c0c30f0e,0x1e9b7d30f7d9b10b,0xb9b26f26f1e9b03f,0x8b8ba3f7a7b8bcd9,0xb0e3b30ecb3b1ecb,0xccb2c5b2c23b23bc,0x6cb1c5b1c5ba2ca2,0x6c223bcbcb0ccb0c,0xd3b23b2e20c20c2,0x3b3c1c1c67caa622,0xc3b7ccb6350dfcb2,0x62263c7c3b3e23b3,0x3b3b0c0e26266226,0x67c60e2ce3b0e20c,0xb3d624f63c63c67c,0xc3c5e3b3c2e3b7c3,0xb221e3c1e7c1e3c7,0x3c06fe3bde23b223,0xf21e3c1e7c1e3c7c,0xb223b3b08f3b350d,0xb1c1c5b2caa2ccbc,0x3cbcb33cb3b62265,0xccbcb3bcb0e3b2c3,0xc3c4c0e3c4c3c5b2,0x1ea3ca6b7c3c44f7,0x5b5b2c2c5b5b0e1c,0xc7c3c2ea3c7c3c6b,0xb2c2c5b3c7c6b3c7,0x6b6bc4f6b6b0e1c5,0x2c5b2c25f2c5b15f,0x2c5b1ea5b2ea96fa,0xaa6a0ca0ca775b2c,0x6a2263b7c3b62b2b,0xcb2c2ccbaa6b1c1c,0xc3cba21ea96f6ba,0x2c4af3b3b63cb30e,0xcbcb5b1c1c5b2caa,0x633cb63cbcb33cb2,0x3b260ecb2cb5b2c2,0xe31e5b1e2b290f3b,0x3b2b3b2b0c0e30c1,0x90f3b3b63b5b3b5b,0xb1e5b2b5b1e33b3b,0x6c28e31e5b1e33e2,0xf63b63b1e23b33b,0xc1c1c3c7caa7c3b9,0xc3b7c38b8b33b3b3,0x3c7c0e3b90f0e3b3,0xb3ba6f3b90f37c7c,0x3c7caa7c3b90f333,0x38b8b33b3b3c1c1c,0x3b90f7b3b90f3b22,0xe341f37c7c3c7c2e,0xb8b5b8b2b8b2b8b1,0x3bde341f8b41f8b5,0x5b1e2b1e5b2b5b9e,0xb63b2624f8b10f1e,0x6b4c1c4c1cfb1c38,0xc3c3cfb949946b4c,0x4b994b46b7cfb7c7,0x3d5b1b1b9490e744,0xb61f41b1b4495bfb,0x944994990e1b6b41,0xb1c1c6b0e4c6b1c4,0x9490e7444b994b46,0x46b5b6b30f5b1b1b,0x8d7c6b3c3c6b9499,0xb41b1b6b1b1b947c,0x1e4b4944994991b1,0x4b15e4b1b2e4b1e1,0xc0f2e3bc0f3b1e41,0x6b66b65e49e11e3b,0x633b30c30c60c18b,0x741b44e143b61e3b,0x1b1b4c4b4c4b4474,0xc60c1e8b38b8b311,0xbfb41f0e62620c20,0xbb769cfb7b61313f,0x1138b8b4c4b4c4b7,0x92ea4b91e4b8b8b3,0xb1e94b4c4b4b4c4b,0xa7e4b3e1c5b2c2c5,0x1ea5b2ea9a0e1c0e,0xb5b7c3ccc3c38fcc,0xb5b2c2c0e5b2c2c5,0xf6b84f6b6b95d1e4,0x6b3c1c3c1c6b1cc4,0xf6b3e94bf7f84f7c,0xe4b94b491b91bb6,0xbb99bb4b4b6b4b6b,0xd975d74c74c94c5d,0x5b760df6b5b4b4b5,0x1c7c3c6b3c1c1c6b,0x74c4c94b6b91b1b9,0xfb6b5b4b4b4c775d,0xbfb6b6b95d1e4b5b,0x4b1e9860dffb15f6,0xdbb99bb1e4b6b4b9,0x5b2c2b5b6e4b5d95,0x5f2c5b2c2c5b2c2c,0x4b48f2c5b2c2c5b2,0x92c2b2c2b2c4b91e,0x2c5b3e4b5b4b4b6e,0x5b2b92c2c2b2c2b9,0xe76b760df6bc6f0e,0xb2b2ea96fbea9aa0,0x4991b491b4bb494b,0xb4cbbbb42c42b499,0xc2b99bb99bb4cbbb,0xc5b2b0e72c2b2c92,0x22b2c2c2b5b2b2c2,0xca1e3b1ea6c0e26c,0xea30e3b33b0c0ea0,0xa1e3b1e23b21e3b1,0xe26c2e21e2c1e2be,0xc0ecb0ccb5e3b6c0,0x25e3b0c0ecb0ccb0,0xe21e5b2c5b1ecb1e,0xc20c5ecb1e21ecb1,0xd7b1e26c26c0c6c0,0xb4c4c4bbb777b220,0xb3d7b18b8b113314,0xc3b3d3d8b8b226b7,0x3cb5e3b6c8b8b3b6,0xb0c0ecb0ccb30ecb,0xc1e5b2c5b1ecb9e3,0xc5ecb1e5b1ecb1e2,0xb6c8b6c0c6c0c7b0,0x8b8b7d7b4af7b8b8,0x134b4c4c4bbb777b,0xf30f8b8b66122131,0x30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w318,w70,w1,w8,w32,w64,w166],[w322,w258,w0,w1,w8,w64,w166],[w322,w0,w1,w8,w32,w64,w166,w215],[w271,w258,w0,w1,w8,w64,w166],[w271,w0,w1,w8,w32,w64,w166,w215],[w271,w70,w0,w25,w32,w64,w166],[w271,w0,w25,w32,w64,w166],[w271,w0,w1,w8,w169,w64,w166],[w213,w70,w0,w1,w8,w64,w166],[w334,w258,w0,w1,w8,w64,w166],[w335,w258,w0,w1,w8,w64,w166],[w67,w258,w70,w0,w1,w8,w166],[w258,w70,w0,w1,w8,w64,w166,w215],[w258,w0,w1,w8,w64,w166,w215],[w272,w258,w0,w1,w8,w64,w166],[w9,w258,w70,w1,w8,w64,w166],[w24,w258,w70,w0,w1,w8,w64,w166],[w24,w258,w70,w1,w8,w64,w166],[w258,w70,w0,w1,w8,w77,w166],[w258,w70,w0,w1,w8,w64,w166,w336],[w258,w70,w0,w25,w1,w8,w64,w166],[w258,w70,w0,w25,w1,w64,w166],[w19,w258,w70,w0,w1,w64,w166],[w258,w70,w0,w71,w1,w8,w166],[w161,w258,w70,w0,w1,w8,w166],[w227,w70,w0,w1,w32,w64,w166],[w67,w70,w0,w1,w8,w68,w166],[w67,w70,w0,w1,w8,w32,w166,w215],[w67,w280,w70,w0,w1,w8,w32,w166],[w67,w70,w0,w1,w8,w169,w166],[w337,w70,w1,w8,w32,w64,w166],[w237,w70,w0,w1,w8,w32,w166],[w338,w0,w1,w8,w32,w64,w215],[w339,w70,w0,w1,w8,w64,w166,w215],[w40,w70,w0,w1,w8,w64,w166,w215],[w70,w0,w1,w8,w32,w77,w166,w215],[w70,w0,w25,w1,w32,w64,w166,w215],[w19,w70,w0,w1,w32,w64,w166,w215],[w70,w0,w71,w1,w8,w32,w166,w215],[w161,w70,w0,w1,w8,w32,w166,w215],[w70,w0,w1,w8,w68,w64,w166,w215],[w340,w70,w0,w1,w8,w64,w166,w215],[w70,w0,w1,w8,w169,w64,w215],[w70,w262,w1,w8,w32,w64,w166],[w70,w0,w1,w8,w32,w260,w166],[w272,w280,w0,w1,w8,w32,w64],[w280,w70,w0,w1,w8,w32,w77,w166],[w280,w70,w0,w1,w8,w169,w64],[w212,w70,w0,w1,w8,w32,w166],[w212,w0,w1,w8,w32,w166],[w70,w307,w1,w8,w32,w77,w166],[w70,w0,w1,w8,w169,w77,w166],[w341,w70,w0,w1,w8,w32,w64,w166],[w341,w0,w1,w8,w32,w64,w166],[w70,w0,w1,w8,w68,w64,w166,w336],[w256,w70,w0,w25,w1,w32,w64,w166],[w70,w0,w1,w8,w32,w64,w342,w166],[w0,w1,w8,w32,w64,w342,w166],[w343,w70,w0,w1,w32,w64,w166],[w70,w0,w25,w1,w219,w32,w64,w166],[w0,w25,w1,w219,w32,w64,w166],[w344,w0,w25,w1,w32,w64,w166],[w325,w70,w0,w25,w1,w64,w166],[w70,w0,w25,w1,w32,w64,w166,w181],[w70,w0,w25,w1,w32,w64,w181],[w197,w70,w0,w25,w1,w32,w64],[w70,w0,w25,w71,w32,w64,w166],[w70,w0,w25,w71,w32,w166],[w70,w0,w25,w200,w32,w64,w166],[w70,w0,w25,w1,w68,w64,w166],[w70,w0,w25,w1,w169,w64,w166],[w70,w1,w249,w8,w32,w64,w166],[w70,w0,w71,w1,w8,w68,w166],[w70,w0,w71,w1,w8,w169,w166],[w161,w70,w0,w1,w8,w169,w166],[w70,w0,w1,w288,w8,w32,w64,w166],[w0,w1,w288,w8,w32,w64,w166],[w345,w0,w1,w8,w32,w64,w166],[w206,w70,w0,w1,w8,w64,w166],[w206,w0,w1,w8,w64,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 228) (nx := stop_x_6) (decHints stop_P 2324 [0x6065548855056c50,0xe6969944662d2d06,0xcfb67b60c220c9d0,0xb610fcb66cc1c1cc,0x62b9cfb0d2e67b6c,0xcc662aa277c7c9d6,0x10fcb6aa3bcc1c1c,0x7c7c440dffbcb10f,0xb35f6dfb7b7b0dfb,0xb3fb0b10f8b66fbf,0x4bbfbfb4054f40ba,0x99db99b1b91b9ab4,0x9099bfb99b91b1b4,0xbbbfbbb35ffbfb09,0xe90dfb54ffb44fbb,0xffb9b9b1e949b941,0xc0bc0e0ab0ab00a0,0xbb1e05b2e09b9e0b,0x494949494bbbb49,0xebb64f2ebb9bbbde,0xc4c4b6627721e9b1,0xc0cbb0e8bbb0c4b4,0x7b7b30b0b36773b0,0xbbbbb64fbbbb8cfb,0xc23bbbbfbfb66bbf,0xe63b1e210f310f6,0x1ce1f0daa0d7d90f,0xf33650f74fe1f1c,0xe1f0d0d345f10f61,0xb74f90f90fd6fe1f,0xc0c220c661e0d7b7,0xcb60eccfbaacc7bc,0x60ecc7bcccbcc10f,0x4c0ecc69ccce1fcc,0xcccc9caacc21c1c2,0xcbcc10fcb61c1c3b,0xbcce1fcc3ccc6bcc,0xb220c2e26cc9ccc7,0x2274f62e23b3b7c3,0x3c7c3b7b3b7b623f,0x6623f0d624fd4f8b,0x350df10fd4f10fcb,0x3d30e10f63af10f6,0x2cb27b7b23f55f3d,0xc1ccca10fa2e3dcb,0xc66cb3bcb0e61cc,0xbaa67b60c0c60e26,0x610f0e6cc1c1cccf,0xbfb7b45f10f2e67b,0x1c21c22fb69cfb67,0xe27b6b7b6d7b1c2,0xc7be1f7b3c3c3e7b,0xb9c9c6b3c7b7b1c1,0xb4c00f00f6b9c0e6,0xb00f00f6b3b7b3b6,0x3b227b7b6d6b00f6,0xb3b3b1c1ce1f9c2e,0x5af27b2e26b9c9c6,0x55f65f27b22d6f7b,0xb7b23b7b3b3b7b7b,0x5f3bd4f327c3c7c3,0xcc3c6e6f6b4c30f7,0xc1c1ccc6dacc658f,0x3df6f6b6b6d6b7bc,0x7f0e6b4c6b6b9c9c,0xb6b0dfb0e7c0efb0,0xeafbfbccfb68fcc6,0x3d5b7c7c35ffbfb0,0xb34ffbfb6b6b5bfb,0x9c9c7c6b6b7c83ff,0x9cfb94f9cfb3d85f,0xfb1e9c1c9c1cfb3d,0xc0e3c0e00f4c3c3c,0xcfbaa9c00f00f0d9,0xcfbfb5b9c3d5b3c3,0x2e2fb9c3c00f00f3,0x3b0ea6220d0e63b6,0xbfb3b663b63d6aa6,0x9c94f9cfb229c9cf,0xe23b27c27c7c29c,0xfb3daa220dfb2e26,0xeb1bebfbfb6b6b0e,0xfc01db0e1b411bdb,0xb4b3b4bc0f3b60fc,0xb2e14bd64d6113b4,0x56c55863b688441d,0x553b1e23b3b9b3b5,0x83b7b6070df0e23b,0x3f0b263c7c1e23b8,0xb226c22662320e62,0x3b7b1e6221e3b7c3,0x6c53223c7c0e3b7b,0xe6557b69d8897b35,0xd0e6ec69cdc36632,0xe6966556356c539,0x7b3663cb6cbcb67b,0x9d69cfb9d69c7bfb,0x7f01f2e63af667b6,0x69cfb67b9d6fb7b1,0xa5f95f10f9d0e6fb,0x5f10f8b38b63d27f,0xf55f38b9d3d2b5fa,0xfcd27b7b157b7b78,0xfd2f5b5cfbac3d54,0x9cac3d6bfbfb4988,0xf63dcd3c9c9c5b5c,0x2fbfb49fb3d26688,0x4f38b6070df8b10f,0x26af95f10f8b266d,0x6fb6cd67b638b63d,0x8b68b3af664d5c5c,0xdc7bfb7b30d1e68b,0x6fb69cfb0e67b7b6,0xb2e650b6c0b59d0e,0x557b9d68897b60b0,0x7b69d0e6fb69cfb6,0x60e0b650b6c0b566,0xb56659d6dc7bfb7b,0x17f0d69d0e6969cf,0x69d66cbcb66cb7b6,0xaf7b215669cfb9d6,0x60e20d0b60d7b7b7,0xc5b5b6fb2b2b67b6,0xb7b663c5f0e63369,0xcfb0e67b7b69c7bf,0x557b2443e566fb69,0x5f27b1bdbdb1b1e4,0x147af7b78f7b2e26,0xe527b1b417b11db1,0xf2e21bdbdb1b1e41,0xe147ff5fe5f98fd5,0xe21b1bdbdb41b00f,0x2db1bdb1b1e21e41,0xb17b3b7b551e206f,0x17b3b7bdbdb447b7,0xb223b7b0e141b40e,0xb3b3b0e7b06f20e7,0x7c3c7c3b7b20e3b7,0xb513b30f6250b2e2,0xbcbceb0abab050b0,0xc0c30f0e6c3b0ceb,0x3e130b0b310b0b10,0xb3b01f3b30f441b4,0xbdb85c26d4f30f3c,0xfd5b94fb8fb6b945,0x10b13b3d991f5b5c,0xb4110b50b51e1265,0xcebbcebab0ab0441,0xc0c6c0cec0c3becb,0x550b50b3bec6c3b6,0x11b1beb1beb50b0b,0xbcb3d0fcfc0181b4,0x35c5c311cb333b3c,0xb0d8844dc1182e14,0x96b68feb95dfb883,0x9886bfb9db4489b8,0x8ebdbeb0e89b1e98,0xbc3e8fb89890e899,0x989abbc9bcab5dab,0x6b4c1c1ca8f5d988,0xc5b1bebeb41c4c4c,0xfb886b57f885b5c5,0xfbbcbc90eab5dbc8,0x891c4c4c6b4c1c1c,0x99b1e9885b5c5c5b,0x9889893e89890e89,0x4b1cfb1c6bfb885d,0xb6b96b994b6b4b1c,0xeb88eb886bfb0e86,0xd4d5b890090e75d0,0x9890e89b1e9885b4,0xb5b0fc5d98898988,0xf5c5cfb5b5c5c5b4,0x95d990d4aaf9b89a,0xb0e8fb6bfb6b16f4,0xf0090efc5d0eb88e,0x5b4b4b6b4b2c5b85,0x90e8baf5c5ca4f89,0x967f90e8999b1e98,0x85d9889890d0e898,0x5b4d5b8caf6bb8f8,0x86b0d5d980ddc94d,0x90efc5d0eb88eb8,0xb4b4b6b4b5b5b3d0,0x90e8999b1e90e895,0x80dbdb1e89898898,0xa9c001b0eab9c008,0xbdcdc2b44a776b7a,0xb4991b9c8f91b882,0x9445e8db848db88d,0xa0f86b8877f86b0d,0x81e92e89c89c6b9c,0xc1b4ab4abab60f99,0xf9c9ca0f6b6b94f9,0x1b498494880d9c88,0x49494994991b40e9,0xe989989989989898,0xba0f6b9c6b36f9c7,0xdeafcdd8f0099099,0x44a770d7aa3d009c,0x991b1b995b5c5c5b,0xb449b2e9db949b94,0xb884bdbdb0d0d9b9,0xfb9bbb9b0e7fbbb4,0x7c1c4c4c6b4c1c1c,0xbfb9b885bdcdc5b8,0x7cdbdb81e6bfb0e9,0xb8877f89b1e8dbdb,0x7f4b0e6bfb86bfb9,0xbbfb0e7fbbb4bfb5,0xfacfbac1c1cfb64f,0xdd5cfb5b7c7c1c46,0xfbfb6b6b5b5bfb5c,0xb7cfaffb22ffb53f,0x6ffb0bf9c9c7c6b6,0xd9cfb36f9cfb0d1,0x2d2d16006b6b0efb,0xb1bc8f1b455113b6,0x61b1b5151e11b441,0x3b0e76559b63b63b,0xb663b63d72766776,0xb22551e26889b9b3,0x760e262289b77f89,0x3b663b2e67763b0e,0xb66228c69c9cfbfb,0x27c0e29c9c36f9cf,0xb3efb771e260e23b,0x3d322fbfb8cfb6b6,0x91515cdcd26d8f0d,0xdeaf9cdab0bab0b9,0xc0ccdebbcbceb1ec,0xb15510c6c6ccd6c0,0x6cdcd9b9bab0b0ba,0xbcbceb0babab0b7b,0xbab660c6c6c0ceb,0x6cdcd9d6cd7bab0b,0x8f7b60c669d0e6cd,0xb67b62266287f66e,0xe8b1e69c6ac6fb6f,0xb9c7bfb7bc5f0d60,0xf8b8bfb69cfb0e67,0xe8b6c8b50f7e8be4,0x7b71f7bfb7b6c6c2,0xe8b67b70f6ac7bac,0x6fbfb61eac46fac1,0x5e8b6acac61e8b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w203,w70,w0,w1,w8,w64,w166],[w231,w70,w0,w1,w8,w64,w166],[w70,w1,w8,w32,w64,w346,w166],[w70,w347,w1,w8,w32,w64,w166],[w348,w0,w1,w8,w32,w64,w166],[w0,w1,w8,w32,w64,w349,w166],[w0,w25,w289,w32,w64,w166],[w0,w25,w1,w169,w64,w77,w166],[w0,w289,w1,w8,w169,w64,w166],[w203,w0,w1,w8,w64,w77,w166],[w290,w0,w1,w8,w64,w166],[w0,w25,w291,w32,w64,w166],[w0,w291,w1,w8,w169,w64,w166],[w78,w67,w0,w1,w8,w169,w166],[w78,w237,w0,w1,w8,w32,w166],[w78,w0,w1,w8,w32,w260,w166],[w78,w0,w25,w71,w32,w166],[w78,w0,w25,w1,w169,w64,w166],[w78,w0,w71,w1,w8,w169,w166],[w0,w1,w8,w292,w64,w166],[w78,w203,w0,w1,w8,w64,w166],[w350,w0,w1,w8,w169,w64,w166],[w227,w351,w0,w1,w64,w166],[w227,w0,w1,w32,w64,w166,w352],[w227,w0,w353,w1,w32,w64,w166],[w67,w227,w0,w1,w68,w64,w166],[w67,w227,w0,w1,w169,w64,w166],[w294,w0,w1,w32,w64,w166],[w227,w307,w0,w1,w32,w64,w166],[w256,w227,w0,w1,w32,w64,w166],[w227,w0,w1,w68,w64,w166],[w227,w0,w1,w169,w64,w166],[w227,w0,w1,w32,w354,w64,w166],[w310,w227,w0,w1,w32,w64,w166],[w351,w0,w1,w8,w64,w166,w352],[w67,w0,w1,w8,w68,w64,w166,w352],[w256,w67,w0,w1,w8,w68,w64,w166],[w0,w1,w295,w32,w64,w166],[w67,w0,w25,w1,w68,w64,w166],[w67,w0,w25,w1,w169,w64,w166],[w310,w67,w0,w1,w8,w68,w166],[w67,w0,w1,w8,w293,w64,w166],[w0,w1,w8,w293,w64,w166],[w203,w67,w0,w1,w8,w64,w166],[w231,w67,w0,w1,w8,w64,w166],[w337,w67,w0,w1,w8,w32,w64,w166],[w337,w67,w1,w8,w32,w64,w166],[w67,w262,w0,w1,w8,w32,w64,w166],[w67,w262,w1,w8,w32,w64,w166],[w237,w262,w0,w1,w8,w32,w64,w166],[w297,w0,w1,w8,w32,w64],[w0,w25,w355,w32,w64,w166],[w0,w25,w1,w32,w328,w64,w166],[w69,w0,w1,w8,w64,w166,w336],[w0,w1,w8,w68,w328,w64,w166],[w0,w1,w8,w356,w328,w64,w166],[w0,w25,w357,w32,w64,w166],[w0,w25,w1,w32,w260,w64,w166],[w0,w1,w8,w358,w260,w64,w166],[w0,w1,w8,w68,w260,w64,w166],[w0,w25,w359,w1,w32,w64,w166],[w256,w0,w25,w71,w32,w64,w166],[w0,w302,w1,w8,w32,w64,w166],[w360,w0,w1,w8,w32,w64,w166],[w256,w69,w0,w1,w8,w64,w166],[w0,w25,w1,w361,w32,w64,w166],[w0,w25,w1,w15,w68,w64,w166],[w0,w25,w1,w15,w169,w64,w166],[w310,w0,w25,w1,w15,w32,w64,w166],[w16,w0,w1,w32,w64,w202,w166],[w16,w0,w1,w32,w64,w166,w181],[w16,w0,w1,w32,w64,w181],[w16,w0,w25,w1,w68,w64,w166],[w16,w0,w25,w1,w169,w64,w166],[w310,w16,w0,w25,w1,w32,w64,w166],[w325,w0,w25,w71,w64,w166],[w163,w0,w25,w1,w32,w64,w166],[w163,w25,w1,w32,w64,w166],[w199,w25,w1,w32,w64,w166],[w0,w25,w71,w32,w202,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 228) (nx := stop_x_6) (decHints stop_P 3181 [0xe60c60c8b0c8b68b,0xa0e7b2287f67b7b0,0x33b3b8c1c1c7b8ca,0xb12f7b337b0e8b7b,0xd7b3b7b70f3b97f7,0x8b68b8c8c1bffaf0,0x8f7b0e60c60c8b0c,0xb1c1c6fbaa62e26e,0xfbfb3360e8b63266,0x26269cfb60e26b6b,0x10e41b43316113b6,0x616553b6113b611b,0x51e11b140b0b113b,0x1f63b63b6441b415,0xceb0abab00b550b0,0xdf0e6c3b0cebbcb,0xb0b130b0b30c0c97,0xbd3f3bd0f1b44e10,0x1b41150b50b1e13,0xbecbcebbcebab0ab,0xc3b6c0c6c0cec0c3,0xb0b550b50b3bec6,0xb441b440e01b5e05,0x41b441b4dbdb8441,0xb4e0bcdbdbbc001b,0xab0dbdbabae0db0d,0x7fbb88dbdb8842e0,0xc6b6bdb8db81ebba,0xc6b7c0e6b0e7c3c3,0xe6b4b6b4b1e6b3c3,0xc76b7bb7a7f6bbb2,0xc6b1c6b1c6b6b7cd,0x6b6b3c3c56f6bac1,0xe3b73b75b5c5c5b,0xc4b4c4c4b2e20e7c,0xb0b372270c8b8b0,0xbb7cbbbba7fbbbb3,0x70f3bad1e2ecec22,0xc3b2250f3b50f70f,0xc3bf8f1e3b70f3b7,0xc3b1c3ca3ba7c3c7,0xb0c8b38b8b33b7b1,0xc0e20c25e8b0c0e8,0xb7c3b7c6c0e26c20,0x1e8b1e23b3c3b3c3,0x1e26bac3c3c56f6b,0xe01e21e8b1e21e8b,0x4bbbb49bbab00ab5,0xbc00494984dbdb88,0x9e0dbdb4e0bcdbdb,0x885b2e0ab0dbdbab,0x81ebbb7fbb88dbdb,0x8d7b7b77b76db8db,0xb0c4b4c4c4b1e28c,0xb30b0b372270c8b8,0x8dbb22bbbbb7fbbb,0x3b1e23b206f3b2e2,0x8f7b223c7c3e3b7c,0x533cbcb7b7bcb66f,0x7b7d7d0e7b20f995,0xb0b0bec0e7b6620f,0xbec9c70dfdc557b7,0x88db98820f7b20f7,0xb88db88db0e488db,0x91b4940e8488db8d,0xb8849494994991b4,0x6b66f6b5e99e8dbd,0x6bbb4b6b6b4bfb2e,0xac6b1cb7fbb6b0e7,0xb6b6b1c1c6b6b09f,0xd1d8d6b6b5b5c5c5,0xf6b6b7c6b6b19f8,0x6b6b66f6b1d1e6b0,0x2777c2621e6bdcdc,0xb0e1d228c8d3b3b2,0x7b8d7b226b1d66f6,0xe4f8b6b7b00f7b1d,0x9f6b1e8b1e21e8b,0xe21e8b6bac00f00f,0x20c21e8b1e25e8b1,0xb1e26c0e26c20c0e,0xe7b8b8b7b0e0c7b8,0xb3b8c1c1c7b8caa0,0xbf70f2e7b38b8b33,0x70f3b3b7b7b8d222,0x8c8cf70df19f7d7b,0x4c4b4bbb3b3b7227,0xc8b8b0c4b4c4cbb,0x7c3b3b30b0b36776,0xfbfb7cbb66bbbb1e,0x1b41b1e11e1b3b3b,0xe3bc0f3b1e43e19e,0xb65e49e11e3bc0f2,0xbebdbeb0e1b46b66,0x3bdcfc0fc0445e11,0xb3b4bc0f4d3b3b4d,0xb11db6db0e64b3b4,0x7e10e1b4dbeb1be,0x3b4bc0f3bbd0fcfc,0x44116dbdb63b4b4b,0x4cdbdb663bbd3bbd,0xb3bbb3b32f3bdbdb,0xb83bc0fcc3b0e4b3,0xb9b9b8db8bd3bdc3,0x83bdb8db3b6b61e3,0xf0e3b4c3c3b686b6,0x3b29f63b3bbb3b32,0x3b4d3b63bc0fcc3b,0x3e3b7c3c7c3b3cbd,0x4b0eeb1e03b3b0e6,0xe1b1e4b1b4b9e01e,0x2e4b9b4b5e01e4b5,0xbeb89b89b1e4b39f,0xfcfc014d1b4dbeb1,0x4b4b3b4bc0f3bbd0,0xbd14d3e16dbdb63b,0x4debdb1beb3bbd3b,0xd0e4b3b3b0fcfc01,0xb4116dbdb6c0f3b4,0x3b4d3bdc0e14d111,0x2f3bbb9e4b9b6e4b,0x3b6b6b3bc0fcc3b3,0xcc3bdc3bbd8dbdb8,0xfbb8dbdb8ccbb32f,0xc0fcc0e4b32fbb32,0x4bdb8db86b6bcc6b,0x32f3bbb9e4b39f6e,0xb3bfc0f3bc0fcc3b,0x3b4d3bbd3b6b3b63,0x6bb32f6ccbb32fcc,0xc6c0fcc32f4d4dbb,0x86b64d60e4b4bf6c,0xc169d61beb1beb9b,0xc0f6ccfc0fc0861d,0x869d6884b64bcc4b,0xeb1b1bebdb680edb,0xb6cc0fcfc05bf116,0x8dbdb86c0fcc60e4,0x8dbdb69d6889d69b,0xc1e3b10f3b10f11,0x4e1423b20c20c10f,0xc1b1c1ba4a0e41b4,0xbdcac11cb6cb0e61,0x56266bf38b3b10f8,0xfcb3dc5b5662d0f6,0x8441b1b41b1b446b,0xb41b441b0e41b41b,0x9bc41b41b41b8441,0x492e41b1bbc1b4bc,0x6b2e9884e91e492e,0x3c8bf7c7c3c887bf,0xdbdb8fb8fb7c3c7c,0x9b4b4b887bf87c4b,0xc6b1cbb773c79bbb,0xdc5b87c1c1c7c0e4,0x7c0e9b3c9b885b7c,0x5e80edb8db7c1e6b,0x6bfb86bfb83c7c9b,0xb7c7c8bf8c7c4b6b,0xb773c7e0fbb3c4b4,0x1c7c7c49fac7c1cb,0x6b5b5c5c5bfb7c1c,0xe7cc1f7c3c3c7c6b,0xcfb8c3c3c6b7c6b0,0xb7c8c7c9c8c8cfb8,0xb0e6363633c3cfbf,0xe32669b61e561e27,0xe26889b9b366360,0x3b7c0e3b1e269cfb,0x3c3b3bac3c3b3b7c,0xb8b3b63b0c63b29f,0x7c63e3b3c3b7cbd8,0x3c3b7c3b7c22663c,0xc8b8b0c8b3b3c3b,0xac1e8b3b70f3b68b,0x61e8b7cac3c3c49f,0xb6ac3c65e8b6fb7c,0xe8b6c2e8b50f2e8,0xb6c7f3bc7f1e8b6c,0xb3b7caa0e3b22663,0x7b3b3bf3c3b0e1c3,0x1e3b3c3b7c38b8b3,0x60c8b3c7c3bbd70f,0xfd7f0e60c8b68b0c,0xe1c66fbaa62e2659,0xb38b8b3264bf6b60,0x69cfb0e266b6bfbf,0xd6cb3dc5b562d0f2,0x65569d889ec6ec69,0xcec9d0e69cdc333e,0xb69d65267b8b5bf5,0x688990b0b3e6ec67,0xb59d0e69cfb559d,0xb7b67b33cb7b8b6,0xdfcb2e31e1b1e41e,0xd21dfc21df9bfa21,0x41e31e1b41b00fe1,0x1e3cb31e1b1e31e,0x41b441b440e01b3e,0xbc001b5c1b41b41b,0xe0ab0407fe0bc00,0x2b5c5c3e2b2c2bab,0xb0e41b1b2b5c5c0e,0xd9eb9eb992e1bdb1,0xab4ab0ab090994d4,0xc4c1cdc1c4944994,0xb7cdc7cdc4c7c4c1,0xcb5c5cdb5c5c81b1,0xd4f2c3b0ecb1e3cb,0x5b2c0ecb3bcbcb3b,0x4f1c3b1c5ba3ba2c,0x535d4f63bcb23b2d,0xc67ec769cdc3b3b3,0xc60cec64c4b4c4be,0x68b8b6c8b6c0c6c0,0x8b8b58b8b58b8bec,0xc3b3bcb7bcb6d4f6,0xc1cccec6aeca69cd,0xe8b6c8b8bec61cc,0xbcb8b8bcb8b8bec6,0x2c2bab00ab3e08b8,0x5c5c2b494942b2b4,0x9b07fe0bc00bc004,0x3e2b2c2bab0e0ab0,0xfb2b5c5c0e2b5c5c,0x5bdb5ba80dffb72f,0xebdcdc5c5cdcfb1b,0xb0ab0dc02edcebdc,0xc1cdc1c1edcabdca,0xc5c1edc4cdc4c1c4,0x1df65c5cdb1b5c85,0x9cdc7b66cbadcbe2,0xb1ccc1ccc66aeca6,0x8b8bec60e8b6c8b8,0x6bf68b8bcb8b8bcb,0x7ec769cdc7b65353,0xc6c0c60c4c4b4c4b,0x8bec68b8b6c8b6c0,0xb94d8b8b58b8b58b,0xe5c94d1e9eb5beb5,0xd5cdd5c4ddc0e4d1,0xcbcbc5c0eab4dbc4,0xb4d1c1c4d0e4c4d1,0xb4d5c1b4debdcdbd,0x4ddcdc4d4d5d9ebe,0x9f9dc009902b2b4d,0xcaa2c0e72ba00996,0xb2c1b1b44dcdbdbd,0xc2b1b5c2b442b992,0xb5b2b95b442b0e92,0xb51e913130e2b2c5,0x6c0cebbcbceb5aba,0xb0b3ab0b0bab0c6c,0x80df31f9969f9930,0x3553470df470dff,0xc0cebbcbceb0abab,0xbab0b0c0cec0e6ce,0x99ec0e950b0b50ba,0xb3cb30e0c3cb3eec,0xb1c1c5b2caa2ccbc,0xe30ecb3b6bf227b5,0x6bf7b2c2c33cb7b0,0xb4485b2c0ecb3bcb,0xb8dbeb4eb49b41b1,0xeb8eb0e1b841b44e,0xabdb9dbab4ab04e8,0xb4c1c1cfb4944984,0xc5c5b1b1b1c4c4c6,0x4b4b8fb6bfb885b5,0x4b9bbb9b3cbb4b7c,0x4b9b4b881e6b7c4b,0x9b4c73c74c1e4b7c,0xb1c1c7c7c9b8874c,0xc7c5b8dbdb81c1e6,0x4b4b6b37f4b4b5bd,0xbe2fbb3c3cbb4b7c,0xb3c4b6b6b7c7c4b4,0xc4c73c74c1e4b7c4,0x1c7c7c8c7c8c74c3,0xbfb1cabfac7c7c1c,0x37f5b5c5c5b7c6b6,0xc0fccbf1b4b4bbbf,0xb9b37f4bdbf1b1b5,0xb99dbebebfd5bdb2,0x4841b889884b9dbd,0x1b1b891e84b90990,0x4b85d98098080808,0x81f8ebeb4be7f4b8,0x5b94b95c0990ebeb,0x45b41b5b5b0e95b,0x1b81f1e9884b9099,0x5dfc0fc905d9491b,0xf4b4b13f5d09905d,0x3f4b81f2e4bebf81,0xfc002eeb0e881f81,0x1e4b94bdaf090fc9,0xfc002b0e95b99889,0xe891e4b94b090fc9,0xc901e4b1e9fbf991,0xb5dfc0fc905dfc0f,0xe4b831df2e4b79f4,0xc4b4b881f8931df1,0xc4c9b0e740f4c4b7,0xb81c1e6b1c1c40f4,0x7c4b5bdcdc5b8dbd,0xf9bbb9b40fbb4b4b,0x6b4b9b4b881e6b40,0xf13f4b4b84b4b89f,0xb4b40f9b884b4b79,0x4c4b7c4b4b6b40f4,0xc40f4c4c8c0e740f,0xfb1c99fac8cac1c1,0x4b5b5c5c5bfb6b6b,0xfbb8c40fbb4b4b7c,0x40f4b6b6b8c40f82,0xbe7f4b4b0cf40f4b,0xf8c4b4bebf81f4b4,0xb4b1cf40f40f8c40,0x4cf3cf42cf5c95c4,0x5b5c2b40f4b0fceb,0xa0e7bb2ea81f9bfd,0x80e093e02b2ea86e,0x4c002b2c2c2b1e89,0x85b2e00e79e04c00,0xb5d0eb88ebdbdb1e,0xc1c1c141df0090ea,0x90eeb841c4c4c6b4,0xe91e85b5c5c5b1b,0xb6f6b99b0e9690df,0x989dbdb8896b6b99,0x1e8dbdb9dc9241df,0x86b5cf885d988989,0xb9b95d690df5d91e,0xdb8db81e6b441df6,0x641dfdcdc541df98,0xd94e8dbdb4e80edb,0xe8dbdb6cf8985d95,0x88690df5d95d9b90,0xe6b841df6b88dbdb,0xb441b441bdb8db81,0x41b441b41b1b41b1,0xdb41b41b4dbdb1b4,0x82e44e8dbdb4e80e,0xbdb881e490e4dbdb,0x3c6b3c941df6b88d,0xb0e093e0db8db86b,0xdbdb6cf8981ebb9b,0x85e0dbdb001e90e8,0x88dbdb881e0fc9e0,0xdb8db81ebba9fbb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w25,w1,w169,w64,w202,w166],[w267,w0,w25,w71,w32,w166],[w267,w0,w25,w1,w169,w64,w166],[w233,w0,w25,w1,w32,w64,w166],[w0,w25,w71,w32,w64,w166,w181],[w0,w25,w200,w32,w64,w181],[w0,w25,w1,w169,w64,w181],[w0,w25,w1,w32,w248,w64,w166],[w233,w0,w25,w1,w32,w64,w181],[w0,w25,w71,w32,w64,w181],[w0,w25,w1,w68,w64,w181],[w0,w25,w1,w221,w64,w181],[w0,w25,w1,w32,w248,w64,w181],[w197,w0,w25,w71,w32,w64],[w0,w25,w249,w32,w64,w166],[w0,w25,w71,w32,w64,w166,w311],[w0,w25,w71,w68,w64,w166],[w0,w25,w71,w169,w64,w166],[w310,w0,w25,w71,w32,w64,w166],[w0,w25,w362,w32,w64,w166],[w363,w0,w25,w32,w64,w166],[w69,w0,w25,w1,w64,w166],[w0,w25,w1,w195,w64,w166],[w203,w0,w25,w1,w64,w166],[w0,w25,w1,w165,w64,w166],[w231,w0,w25,w1,w64,w166],[w332,w0,w25,w1,w32,w64,w166],[w0,w25,w364,w32,w64,w166],[w262,w0,w25,w1,w32,w64,w166],[w0,w25,w306,w1,w32,w64,w166],[w0,w25,w365,w32,w64,w166],[w0,w1,w249,w8,w68,w64,w166],[w0,w1,w249,w8,w169,w64,w166],[w310,w0,w1,w249,w8,w32,w64,w166],[w318,w0,w1,w8,w68,w64,w166],[w318,w0,w1,w8,w169,w64,w166],[w310,w318,w0,w1,w8,w32,w64,w166],[w0,w71,w1,w8,w169,w64,w311],[w203,w0,w71,w1,w8,w64,w166],[w231,w0,w71,w1,w8,w64,w166],[w262,w0,w71,w1,w8,w32,w64,w166],[w0,w366,w1,w8,w169,w64,w166],[w367,w0,w1,w8,w169,w64,w166],[w0,w1,w8,w368,w64,w166],[w161,w203,w0,w1,w8,w64,w166],[w0,w1,w312,w8,w32,w64,w166],[w369,w0,w1,w8,w64,w166],[w0,w347,w1,w8,w68,w64,w166],[w262,w0,w1,w8,w68,w64,w166],[w203,w0,w196,w1,w8,w64,w166],[w203,w0,w1,w8,w64,w314,w166],[w203,w0,w1,w8,w177,w64,w166],[w0,w1,w8,w177,w64,w166],[w231,w0,w316,w1,w8,w64,w166],[w231,w182,w0,w1,w8,w64,w166],[w182,w0,w1,w8,w64,w166],[w231,w0,w370,w1,w8,w64,w166],[w371,w332,w0,w1,w8,w64,w166],[w317,w262,w0,w1,w8,w32,w64,w166],[w372,w262,w0,w1,w8,w64,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 228) (nx := stop_x_6) (decHints stop_P 2635 [0x1df84f1d84fe7f4b,0x841df6b5cf8c6bb4,0xf4b941df6b7c6b6b,0x6b2e4b7cf84f4b00,0xba9f6bbb4b4b6b4b,0x76b74c74c6b4c6bb,0x6b1c6b1c6b6bdcdc,0xb1e4bd41df6bac1c,0xe0801e8985b5c5c5,0xe093e07e80ab0ab0,0x8fe01e91ebb9bb0,0xb7c6bfb1ebb8cfbb,0x776b74c4c6b4b6b6,0xcfac6b6b1c1c6b4c,0xb5b5c5c5b4b4b1c9,0x4bfb6b051dffb1df,0x6bbb1e4b6b0e4b9c,0xb6b6bdcdc6bbb8cf,0xeb5b5beb5c5c4b4,0x1c1c8af0090eab5d,0xbdbfb1c4c4c28f4c,0xf3e91b90eeb94fbd,0x2e95c5c95c5c99aa,0xdddd28f8af5d95d,0x92b992b892b2c099,0xfc02b02b2b7e0494,0xfdc0db1e05b5b3e0,0xe2bacf2b2b88151d,0x2e872b7a7a2cabb1,0x1e5b0e095e0db8db,0xfe095c5c2e95bfd,0x2e5bfc009b6e05b0,0x9bfd5b5c5c5b5bfd,0xb4bebf1e4b9b5c5c,0x51df0e2b5bf2f2e2,0x5cdd8c6b6b16f5b3,0x5b9e4b5c4b4b8c5c,0xe2bacf2b5b2b2b5b,0xb2b2b0e5b5c5cdd2,0x5c5cdc0e4bbcf2b5,0xdc1bfb6bfb9bfb6b,0xeb8eb885c5c8fb1b,0xbdcabdbab09b02e8,0xc4c1cdc1cdc9b88a,0xc5c6bdc884c6b4c1,0x85c5c8db80eeb885,0x5b8af2bebeb95c5c,0xdf0090efc5d0eb5b,0x4b4b28f4b2c5b551,0xf3e9651df88a4f5b,0xc95c5c9967f1e9fb,0xdf5d95d9dd0e95c5,0xe091e0dddd28f751,0x2cbb2b2b92c0e090,0x2b02fe01e91e898,0xc3e8851df2e0fc3e,0xe8bb2b2c2b951df2,0x2c2b2c4b79f1e4b1,0x5b6b0e2c5b9b2c2b,0xb80fdcdc751df1e8,0x4bccf2c0e4b5b4b4,0xc3e85b2c2b5b5b7e,0xc5b0e4b0e5b2b9b2,0x1e4b1e86b2c5b2c2,0xc2b2c2b2c4b831df,0xbb51df0e2c5b04f2,0x5c5cdd8c6b6bb8f5,0x5b5b9e4b5c4b4b8c,0xc2b951df2c5b2c2b,0xe5b5c5cdd2c2c2b2,0x4bc51df2c5b2c2c0,0x931df86b5c5cdc0e,0x9a4f6bc6f9bd51df,0x8eb885c5c8caf9dc,0xfc0fc09b0dc1e8eb,0x2cdc5bdc9b88fcdc,0x6bdc884b6b4b5b4b,0x1e2b85c5c0e85c5c,0x1e83e2b05b2e02b0,0x81e2b2c2b0e093e0,0xb03e8fc06fe01e89,0x1bc8f5e1b1e090e1,0x9bb091b01b1b06e,0xb9909909909909bb,0xb1bab1e1babab5e1,0xbb9bbbb9f3c1e1b5,0xf3cbb3cbbc9f3c3c,0xb2c099b061df9b31,0xdb7e0494992b992,0xb2c5b2b02b0e02b0,0xa7a2ca2b2bdcf0e2,0xdbabdbab9b2b72b7,0xbb9bb9f9bbb1e800,0xdbdb77f8a6b1ea9b,0xdb4c882b2c2c2b88,0xdb8db80ea8aa4cdb,0x2b2c2c5b2b4e75e8,0xc88db82b2ea0e75b,0xf8cbbbb8c8cbbdb2,0xaecf1eae0fbb8cc9,0x2b9c66f6b6b36f9c,0xaa4cbbbb4cbbbb1e,0xba9f6bbb0ea361df,0xe2bacf2b2b8cf6bb,0xdcf2b5b2b0e71ea0,0xe7fcf2ea5b5b0e2b,0x80561df44dc1e2b0,0x2ba005b0eab5b008,0xdfdbdb82baa2c0e7,0xdb5c89c2b2c9b061,0x5b5b2b9b5b82b3e8,0x8dbdb0e2b882c82b,0x1b5b8e1b1e01b1b0,0xfd5b091b01b1b01e,0x5b095b090905b5b0,0xb2e1b661df4e1b5b,0xe5bfd2e5bab0e1ba,0xb9b09b1bcd1b9cd7,0xb5b0e01e5b09bcdd,0xd1e5b0990ab0e5ba,0x5b01e5b99b99b5bf,0x5b09b09b05b5b0fd,0xe1c9e5bfd4e5b09b,0x6b4c6b6b2ea3e6b0,0x5b5b2c2c5b5b4c0e,0x5b3e6b92f2ea3e6b,0x5b1e6b0e1c5b2c2c,0x2ea6ba2c5b2c6b2c,0xe4b5b2c2c5b1ea5b,0x1dfcc9b2ea4b89f1,0xc2c5b1e8cc0e6b76,0xe4b82e4b3e1c5b2,0xa1c1caa1e4bccf2c,0xe4b4c4b1ea5b2ea8,0x85b5b2c2c5b5b4c0,0x1df861dfac0e1c1e,0x61df2ea8c99fac96,0x1dfacb61df46faca,0xb2b2b4c5bd61dfc6,0x2f2ea7c8c7c8c4c5,0xb5b5b7c19f7cfafa,0x1df8c0e1c5b5b2b2,0x1df2b5b051df8cb4,0xb2eaecfa2b5b2b35,0x1e4b5b2b2b5b1ea5,0x1dfcc42f2ea4b0cf,0x6b0bfcc99facace6,0x3e1c5b2b2b5b8c6b,0xa2b5b7e4b7cf4b4b,0x5b2ea361dfa1c1ca,0xaccc6bf61dfcc1ea,0xb5b4c2e4b4c4b9cf,0xc071df46fac5b2b2,0x1df6b271df171dfa,0xea6b9cfac471df37,0xc5b2b2b4c5b0e1c1,0x2f2ea6b1cfbbf6b4,0xb2b2b5bfb6b6bfbb,0xbcf2b5b1e6b0e1c5,0xa5b2eafcfa2b5b2b,0xdb5b5b2b2b5b5b1e,0xb0eab0d0eb88ebdb,0xc4c6b4c1c1c3d009,0xb5c5c41bdbdb41c4,0xb6b3d0e9b0d9b881,0x9b3e8dbdb5c5cdbd,0xe01b3e06b0d880d,0x2b8dbdb81e2b2c2b,0xbcdbdbbc002b5c5c,0xdbdbab9e0dbdb4e0,0xbdb88ab0e0ab0ab0,0x82b2b5c5c2b2b88d,0x71dfeb5c5cdb5cdb,0x1df0eab7d0eb2cf5,0xc7d4c1c1c30f0067,0x5c45bdbdb5b1c4c4,0xfa3f7d3cfcbf1bdb,0xf7d1e5cfbfb7d30,0xf0e7d561df7ddd3,0x2cf1b4d4cf80e7d3,0x5c6be90df9bf7f1b,0x4dbc85cdd5c2e81e,0x4c4d1cbcbc5c0eab,0xeb8ebeb81c1c4d0e,0x4d4d88ebeb85cdb8,0xe01b3e0884d4d88,0xc5c2b1e91e2b2c2b,0x7fe0bc00bc002b5,0x2b2c2bab0e0ab05b,0x2b5c5c0e2b5c5c3e,0xb3b60e3b9b1e3bbb,0x9b9bb9f9b9b75753,0xb20c0c3b4b4c4c4b,0xb3753b5773b0c223,0x9b31f31f3b3b38b8,0xe3bf0f1e3bbb31f,0x23b3b63b771df31f,0x4b3c3cc9f3c7c727,0x3b8b0c0c3b4b4c4c,0x3723b2773b0c8b8b,0xb3b871df31f30b0b,0x1df31f3b7dab10b3,0x57756631f2b3cb06,0x570c220c4b4c4c4b,0x7b9bbb7b38b8b375,0xd7b20f7b9b9b660e,0xc4b4c4c4b2772667,0xb0b372270c8b8b0,0x71df2e7bf0fbb7b3,0x7ba71df7b8d8d669,0x7b20f0440b9ab20f,0x2b61d68c2b68c8c6,0xe2b8b8b2b4d5c5c6,0x2b61e2bdcfbb2b32,0xb71df8baa9d2b62b,0xdf8c3b7b77668c8b,0x8c3b971df8c7b771,0xc1c1c8ca8c2b2b8c,0xca332b0e8b8c3aa8,0xc71df6a8c1eaecf8,0x1df677aa6a0ca0ca,0xc1c6a2266a71df87,0xa332b0e8b63aa6b1,0x44322ba21eafcf6b,0xf561df7d0b657a0,0xe21e3bbb3bbb223,0x3b4c4b4b3b3b77bb,0x3b8b0c0c3b4b4c4c,0xb32772723b0c8b8b,0xbb7763e23c7c30b0,0x8b0c0c7b4b4c4c4b,0xb0b327720c8b8b7b,0x227b7bbb7bbb7b30,0xff0fbb1ea1e2fbfb,0x21e8bd71df8bbbf0,0x21e8b00fea1e8b1e,0xc20c0ea0ca1e8b1e,0x1dffb8b1e26c0e26,0xb8b8bfb8cf71dfe7,0x1c1c8ca8c7b3b3b7,0xfbfbaa38b8b3aa8c,0xea8caa2b2b8c8c77,0x4ab0ab02e1515140,0xceb441b1b661df1b,0x6c3b6c0c0c6ebbcb,0x1b1b30b0b3110c6c,0x1e2b0e36cd3b63b6,0xb0c0e30c33e21e5b,0xb5b3e31e21e5b3e2,0xe31e21e31e21e5b2,0x8b8b3b63b3b8b8b5,0x3b4b4c4c4b3b77bb,0x335530c223b20c0c,0xf51f8b8b3c7c355,0xc4c4bbb777b8b8b9,0xc227b20c0c7b4b4,0xb7b3550e37b557b3,0x1e30f8b8b67b7b67,0xea8b1ea7d7b8b8b,0xca0c8b8b081df8b,0xc1c1caca0e8ba7ba,0x8b3181df8c70f8ca,0xd8baaa61dfaca38b,0x50f70f8b70f0e8ba,0x8b3b0c3b0c7b7b22,0xca8ca8cacb61df8b,0x8b8b31e8b1cac1ca,0xb081df8bfb8b68b3,0xe8b70f8bac8bac8,0xb3b0c3b0c4e8b70f,0x8cacc61df8b8b7b7,0xdfac1cac1caca8ca,0xb38b8b1c381df281,0xffbfbb0f8b8b38b8,0x581dfacac481dfc3,0x87f660c50f70f0c6,0x8b8bbd62bf70f70f,0xacacd61df681dfbd,0xfb66fbfb6fb781df,0xdfac6fb8b8bbd6fb,0x9cac66981df9c881,0xb360e8bac8b8bac6,0x8b70f1e8b63bd8b8,0xbad8be4fad8bad0e,0xc1c6badaa1d661e8,0x1df32230c220cad1,0xad0e8bad0e8bac07,0x8bad8bad8bad0e8b,0x1daaad3e8b7b8bad,0x230c220c6b1c1cad,0xb2e8bac171df6632,0x7bac7ba81df7b8d7,0xcad7bad0c7bb81df,0xb8d7b37d8b8b37b0,0xbc81df7bac7b05f7,0x7b59fd7f7bade8f7,0x271dfd81df7d8b8b,0xc71df8de81dfacac,0xdf8d8b8b7d8dadad,0xc8b8bacacadadf81,0xbaaad8bad8b8b7da,0xadfbfbad8b8b2ea8,0xcaa0c6b1c1cada8b,0xc228b8ba6aa32230,0x3daa7b220d7b2e26,0xcb2cbcb2cc1c1ccc,0x226b7b3d7bcb8b8b,0xb07b8bab3d3d8b8b,0xc8b8b671dfbb30f7,0x7d7b091df7b0e8b6,0xc1ccc30faa7b8b8b,0xb8bcbcb7badcbcc1,0x30f30f8b8b66cb8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 300 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w7,w21,w0,w8,w32,w64,w166],[w322,w0,w1,w8,w32,w64,w166],[w323,w0,w1,w8,w32,w64,w166],[w21,w43,w0,w1,w8,w64,w166],[w21,w70,w0,w1,w8,w32,w64,w166],[w21,w70,w1,w8,w32,w64,w166],[w67,w21,w1,w8,w32,w64,w166],[w256,w21,w0,w1,w8,w32,w64,w166],[w21,w0,w1,w8,w68,w64,w166],[w21,w0,w1,w8,w169,w64,w166],[w310,w21,w0,w1,w8,w32,w64,w166],[w7,w0,w33,w1,w8,w64,w166],[w255,w0,w1,w8,w32,w64,w166],[w0,w204,w1,w8,w32,w64,w166],[w7,w0,w1,w8,w32,w64,w166,w324],[w7,w43,w0,w1,w8,w64,w166],[w7,w70,w0,w1,w8,w32,w64,w166],[w7,w70,w1,w8,w32,w64,w166],[w7,w67,w1,w8,w32,w64,w166],[w256,w7,w0,w1,w8,w32,w64,w166],[w7,w0,w25,w32,w64,w166],[w7,w0,w1,w8,w68,w64,w166],[w7,w0,w1,w8,w169,w64,w166],[w310,w7,w0,w1,w8,w32,w64,w166],[w66,w0,w1,w8,w64,w166],[w211,w0,w1,w8,w64,w166],[w43,w70,w0,w1,w8,w64,w166],[w43,w0,w1,w8,w64,w77,w166],[w78,w43,w0,w1,w8,w64,w166],[w67,w43,w0,w1,w8,w64,w166],[w43,w0,w1,w8,w64,w166,w336],[w256,w43,w0,w1,w8,w64,w166],[w43,w0,w25,w1,w64,w166],[w43,w0,w71,w1,w8,w64,w166],[w161,w43,w0,w1,w8,w64,w166],[w43,w0,w1,w8,w64,w166,w373],[w310,w43,w0,w1,w8,w64,w166],[w322,w70,w0,w1,w8,w32,w64,w166],[w271,w70,w0,w1,w8,w32,w64,w166],[w271,w0,w1,w8,w32,w64,w166],[w258,w70,w0,w1,w8,w64,w166],[w67,w70,w0,w1,w8,w32,w64,w166],[w67,w70,w0,w1,w8,w32,w166],[w338,w70,w0,w1,w8,w32,w64,w166],[w70,w0,w1,w8,w32,w64,w166,w215],[w272,w70,w0,w1,w8,w32,w64,w166],[w280,w70,w0,w1,w8,w32,w64,w166],[w70,w0,w1,w8,w32,w77,w166],[w70,w307,w0,w1,w8,w32,w64,w166],[w70,w0,w1,w8,w32,w64,w166,w336],[w256,w70,w0,w1,w8,w32,w64,w166],[w374,w70,w0,w1,w8,w32,w64,w166],[w70,w0,w25,w1,w32,w64,w166],[w70,w0,w71,w1,w8,w32,w64,w166],[w70,w0,w71,w1,w8,w32,w166],[w161,w70,w0,w1,w8,w32,w166],[w70,w0,w200,w1,w8,w32,w64,w166],[w375,w70,w0,w1,w8,w32,w64,w166],[w70,w0,w1,w8,w68,w64,w166],[w70,w0,w1,w8,w169,w64,w166],[w70,w0,w1,w8,w32,w354,w64,w166],[w310,w70,w0,w1,w8,w32,w64,w166],[w307,w0,w1,w8,w32,w64,w77,w166],[w256,w0,w1,w8,w32,w64,w77,w166],[w0,w25,w1,w32,w64,w77,w166],[w0,w289,w1,w8,w32,w64,w166],[w0,w1,w8,w169,w64,w77,w166],[w0,w291,w1,w8,w32,w64,w166],[w78,w67,w0,w1,w8,w32,w166],[w78,w307,w0,w1,w8,w32,w64,w166],[w78,w0,w1,w8,w32,w64,w166,w336],[w256,w78,w0,w1,w8,w32,w64,w166],[w78,w374,w0,w1,w8,w32,w64,w166],[w78,w0,w25,w1,w32,w64,w166],[w78,w0,w71,w1,w8,w32,w166],[w78,w0,w1,w8,w169,w64,w166],[w350,w0,w1,w8,w32,w64,w166],[w67,w227,w0,w1,w32,w64,w166],[w227,w0,w1,w32,w64,w166],[w67,w351,w0,w1,w8,w64,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 300) (nx := stop_x_7) (decHints stop_P 6186 [0x2e71e10eab6c0eab,0x5e01e73e00eab6e1,0xe75e19b11e7171e1,0x1e7b0f2e79b75e01,0xeb1e09002b9b9b2b,0x6c00c0eb0bc0bc0,0xb00b0304000c06c,0xb464bb9d4965e030,0x9b60cfe047b47b47,0xbb9d69de0f6bb0e6,0xab45454ab49b69b6,0x42deb0e0ab4ab410,0xc4ebeb40bc2dbcbc,0x4340e00c46c46c40,0x2d2d00440340b40b,0x4040040040de40,0xd02d02d040404004,0xb62d02d02d2d02d2,0xc9d69d11f69b0e69,0x6c76c70c79b69b67,0xb4c1b4b4711e70c7,0x30e42424944b44c1,0xa7c7ea5e7342c0e4,0xf411b11b13e72b2e,0xbe712c4414414121,0x1b2c1b2b1bbb1bbb,0xab5ab0602b2c2c2b,0xbdb81144ab4ab550,0x7b0e40e54642264d,0x7b0eab4047b47b4,0x777b7aa7b02d2d0e,0x412b7b830df2b11a,0x1f7b447b47b9b414,0x7b4414930df7b442,0x20f7b2e47b47b441,0x57bab5ab47b20f7b,0x847b487b9b9b4ab4,0x4457b5447b47b47b,0xb4ab60f47b47b47b,0xa1f7b97b9b7b9b9a,0x7b0e47b930df7b7b,0xb49b949b90d7b02f,0x4949499499420f47,0x9b99b97b20f20f7b,0xf7b20f9b7b9b99b9,0xf7b20f61f7b9b20,0xb410e41e9b930df2,0x44141b141b14ab1a,0xb840e141419b1e41,0x1b1b4e45455e41b1,0x1b91b91b3b1b9be4,0x3b9b3b9b9b1b91b9,0xb7c3b7c3bb1f7c9b,0xb0babab30b00b1e9,0xb0eab4042b303aba,0xc0e72ba02d2d0e07,0x4411c2f7b9b7baa2,0xbcb33cb41b1b7b11,0x413340e0b4347b47,0x112b47b442c2b414,0xb79b1e70e2b2c0e4,0xa4bbb4c7b4cbb4b7,0x7b59b9b7b0c2ea0c,0x732b1e2c32b9b9b5,0xf1eabb7b9b7b9b3e,0xb9b9b7b9b9b7ba34,0xb1ea00fe72b2c2c2,0x72b2c2c2b9bbb9bb,0x72b2c2c2b2b2ea0e,0x7b4cbb4b7b7b0f1e,0x7b0c2ea0ca4bbb4c,0x2b11f7c27b27ce0f,0xf3e732b0b2b0b2b3,0x1f1eabb7bf0f7bb0,0xb1f7c7b7c61f7ba9,0xfbb1ea00fe71e2b,0x53f2ea1e2bf0fbbf,0x30df0b00b1e2b0e7,0x117b009b0b40b448,0x2d0e09b0eab2b07b,0xb2baa2c0e72ba02d,0xdbdb82b9b0e2b9b2,0xb0b36556cb33cb8,0xb9b9b2b2c9b0e2b3,0x72b2b9b1e2b2c2b2,0xe11c0e17176c3e,0x12c0e19b0e19b0e1,0x9b2e12e714e7cb0e,0x3b2ea3b6ea1e75e1,0x2c2b5e0ae763f077,0xcbc11eb102e12b2c,0xc110c1ebeb11bc1b,0x9b110c0c116c16c6,0xe133110b10b0b1e1,0x3b0bfe071f0e006f,0x9b61e3b12f2e3b9b,0x10ab159bab1569b6,0xf3b173f3b12d1014,0xf10d119b1161d30d,0xeb0e0ab4ab4001f3,0xc9b6eb0bc2dbc2d,0xc66c6c9b3b6c3b0c,0x39b0b60b9b360e10,0x9b09b0083f9b9b0,0x2d04040400400404,0x62d02d02d02d02d0,0x63bd2f69b3b63b9b,0xe19b69b6d30df3b,0xc3b118b8b1101010,0x2b0b0b1e19b1ec12,0xb1e19b1100e132b1,0xb0ab2e022f00ab1a,0xa2ca3b2b3b2c3e0a,0x111e9b2b9b73b7a7,0x4b14c14c0e1715e7,0x12c0e173f0e120e1,0x3b2ea3b6ea4e730e,0x2c5e1c1f2e12e717,0xb5e1bae772f1b771,0xe1b4fe2f12b2c2c2,0x3b1122111b1db140,0xd101f1655150e1ed,0x2d2d00abab019b0,0xf2b11a773b7aa82f,0x1b4119b412b26f26,0xf3b11c1f3b111b1,0x186f10d0e19b1e1a,0x3b9b441b1bf2f1b4,0xb9b404f9b9b3b93f,0xb19b3b181b11b819,0x9b19b51159b119b3,0x1b1b99ab4ab499b1,0x1fba0f3b3b92ffb9,0x9b9b90dfb14ffb0e,0x3b499b49b1b1ba2f,0x3b1b949494994994,0x9b1b91b91b91b91b,0xb42ffb9b3b9b3b9b,0xab111e9ba0f3bfb3,0x1b2e1411ab151ab5,0xe1ab1ab6e15156e1,0x1bb2f1b41b1e19bd,0xe3b9b3b9e1b9e42e,0xb12b1e9b1e3b03f2,0x2d2d00abab012b2,0xb9b26faa2c0e73ba,0x111b11b142e1a3f9,0x1f3f1ec1cbcb1133,0x112c3b140e130b0b,0xbb3f1b40e12b186f,0xeab3b2b3b2c1b1,0x1f063f2e70bc0bc0,0x22f5b083f9b09b7,0x70f4f9c3f1b05b2b,0x9b1ba2ff2f1e772f,0xe71bb3f1b2bb2f1b,0x8f24f09b09b005f2,0x5f2e7c4f744f2b00,0x1e72b25f9b2b1e71,0xb4c3b4cbb4b3b79b,0xc1ea2a9ba0ca4bb,0x9b9b53b59b9b3b0c,0xb732b2c3b2c2c33b,0xf1ea3b9b3bbb2e79,0xb9b3b9b3b9b9ba96,0xe7c4f9b773b2c3b2,0x2c2b9bbb9bbb1eae,0x2c2b2b2ea0e72b2c,0xb4b3b7b0f1e72b2c,0xfa0ca4bbb4c3b4cb,0xf3b0c0c1eaa6fa4a,0x33bd2f1d23b21d12,0x7b0f732b0b3b0b2b,0x8f1ea3bf0f3bbb2e,0x3f3b1d3b42f93fa3,0x250df773b2b3b2b0,0xbbf0fbb1eaee715f,0xe7b6f2ea1e2bf0f,0x8f9b26f0b10b1e2b,0x1126f119b0b9b0b4,0xa02d2d00abab0c6f,0xb9b2b2baa2c0e72b,0xbcb8dbdb82b9b0e2,0xb36556cbcb2c0e32,0x9b2b2c0e2b9b30b0,0xb2c2b2b25f9b2b9b,0xb3b26c22b2b9b1e2,0xc1c1c3b7caa3b6c3,0x3cb3b35f3cb0e0c3,0x4f3b1c1c3c3baa7c,0xf3bcb3b74f2264f5,0x1c1cd6f450dfcb45,0xcacba2a23fa450df,0x1ccb1c21c450dfa2,0x36c3cb55f2cb1c5b,0x2b0e0c5afae36c0e,0xb65f3b1c1c5b3baa,0xb5b3e6f1e33b75f3,0xe3a2ba2ba5b1c1c2,0xd0c65e31c5b1c5b1,0x6c26c20c26c3b0ce,0x63b1b1b63b4460e2,0x64f54f3b3b23b2ed,0x960e265f3b63bed6,0xc1b4c1b4b6997474,0x641f58f360e14b94,0xc1f14121f433d41f,0xe211f1f11b1f1f1b,0xb1bf6f917b17b110,0x649494922964f1f1,0x2126261b91b91b22,0xf13b13e21e1b1e41,0x127e11e3bc7f3b33,0x71411e21e1b41b8e,0x4c14b11e21e470e1,0x11e21211e1b4c0e1,0x6c220c21141f0e13,0x2ed220c0c226c26c,0x4c24c24b2927270e,0x30e241f2320e14b2,0xb1b1b7b3b447b0e2,0xbe4f7b74f23b3e23,0xb11b141475f3b7b3,0xf917b17b21e12211,0xe2924060df1b1b07,0xe21b91b91e249491,0x1e1417173e122111,0x1168f4b114c14c4c,0x412130e141f0e1ed,0xe3b2250f3b1e1b1e,0x11b2e1411e3b50f0,0x2241e1b41b1e127e,0x126262e1b221b2e4,0x33cbcb333baecb13,0x41b4e13be1413131,0x1413cbcb31e41e1b,0x13cbcb31e1b70e17,0x3cbcb34c0e14c14b,0xccb1cb122e185f1,0xc336c36c6c41fcb,0x2c78b742c8b0e30c,0x5b4c8b4c1b4b8b2c,0x1f28b241f41f8b4b,0x5faecb0e30e194f4,0xc4e6f3cb30ecb334,0xb17b11b11b2c1412,0x1b1b2c5b31e13317,0xb3cbcb342c42c45b,0xcb33cbcb31b5b1b5,0xa1c17fa1c0e4c3cb,0xcd6fa1caa1ca2e7a,0xe74b944b2ba1caa1,0xc45b407f4f6f72f2,0xa5f4b95f4b0e4c42,0x5f72c5b4b27f2c4b,0xb2c2c5b1e75b2e7b,0xe7aa0c0ea0ca0e75,0x14962b2ea23f6ea1,0x2296494bb1e71499,0xbb4b672742c42b49,0xc32b0e74bbb4c64c,0x26e7b5f97732b1e2,0xb2b2c2c2b62263e7,0xea78fa2a0ca22c22,0x727921210e20c0c1,0x20e74b24c24c24b2,0xa26ea4e730e22c23,0xe292494bb1e72b2e,0xe26e724e742c42b1,0xb0e31e22b2c2c2b1,0xccb33cbcb332aec,0xf2cbcb0c0ecb0ccb,0xe21e5b2c2b2b2c88,0xe2126af23cbcb31,0xbcb31e21e5b2c5b1,0xb31e270e2722c23c,0x4c24b24c24b23cbc,0xb2cbcb2e32cb3cb3,0xecb7afcb41fcb0cc,0x8b141f41f8b0c0c1,0x8b72b2c8bc5f41f1,0xc8b4c5b4b8b2c2c7,0xe3cb2cb0e34b5b4,0xc33cbcb3355faecb,0x362261e5b2c2b2b2,0x22c1e5b2c5b3cbcb,0x35b225b3cbcb32b2,0x443cb32cb0e3cbcb,0x8dbdb896d5f7b6ab,0xb60d601f60e46226,0x2d2d0e06460f467,0x5f6446bb0e698f66,0x6649d697b97b0d6e,0x59ab449d0e696994,0x68dbdb86659b1915,0x65595114ed690e29,0xf46400699bfb9fb9,0xbf5ffbfb02d2d060,0x47ffb44fbbbbbfbb,0x942e97b9b97b0dfb,0xb69960e906f9949b,0xab0ab050a0ffb9b9,0xeb0bc0bc0eb1e050,0xc006c06c6c000c0,0x309b0ab0ab0100c,0xbb2e091e0300b00b,0x494949494bbbb49,0xbbbde09bbe0a8f0e,0x1e9b1ebb57f2ebb9,0xc6fb6fb61e26c0e2,0xed664f54fed69c69,0xb98f60e29af3d63d,0xc9caaf6f5ffba6af,0x50fa4f616f9c1c61,0xb3db8f667fbafcb6,0x92f82f7bfba1f7bc,0x277fc8f7b9ccaf7b,0xbd8f7ba4f60e236f,0xfaf9c9c46feaf3d7,0xfb3d6e8f220bf6fb,0xce1f9c3d6226fb3d,0xdb1141410e526269,0x11221187f1b11f1f,0x1e40e50d101f1ed2,0x2e250f261bdbdb1b,0xe50e11b14bd6d3f6,0x521b551b45541b43,0xe5656263b525597f,0xe5de142e10e56c1,0x3b22a4f3b1e1b1e4,0xb2e141a7f61bf63b,0xe42241e1b41bbe11,0xb256f3b2e1b221b2,0x46b7f7b60b663b23,0x2262ed668dbdb894,0xb2b67b60d666f0e6,0x3cbcb69c5b5b6fb2,0x36609f0d0e6cb336,0xe67b9d69c7bfb7b3,0xcec9d0e6fb69cfb0,0xc5c4d47fcdcde5fe,0x9f8b67f10fbaf4d5,0xd6d3f1bf10f8b8b1,0x2f30e0d0b0b609f0,0x9f2bf58fdcdc14f0,0x15157b7b1bfecec2,0x49495bf4bf3bf39f,0x1f68bf7bfdb8db8,0x262ed01f601f649f,0xb631e65150e6201f,0x668dbdb89446d7f7,0x1f659f66ed660e2,0x4d5c5c6fb6cd67b6,0xb2e68b8b68bb8f66,0xbfb7ba21df0d60b0,0x69cfb0e67b9d6dc7,0x150b01f0d9d0e6fb,0x20d68dbdb8944951,0x90f0e6551ed60d0e,0xb5be1f0d2b2b0d7d,0xb330d3cbcb3de1f5,0xdf0d60d336bda7fc,0xd3de1fe1f0d0da21,0xb7ba7f90f90f9bf0,0x21df0d60d3d1e0d7,0xdb1b1e40e5660d6c,0x21df51e236f21bdb,0xbf7b29f7be21df5d,0xf15154e1db5e1419,0x1b1bdbdb41b1e169,0xe51e21e41e5451e2,0xabf23e5db1bdb1b1,0xb60b0b53361e51e2,0xb7b9440e7b5350b0,0xb337b3cbcb7b91b1,0x7b337b0e0b7b311c,0xed67b8dbdb89440e,0xf67b0e57b66227b2,0xb7be1f7b0d7b1166,0x7b0d117b69fd0f17,0xf7b20f7b990d0d1,0xcbd8f1e1b1e41ec2,0xb0b311cb333b3cb,0xc2e11b14cbf1bbf3,0x110e41b41e10d11e,0xb01f3bdbfdb111b4,0xb515621211ed13b3,0x30b50b5530b60b17,0x68dbdb89440e7b36,0xe57b6ed67b0e27b,0xb9440e7b1159f67b,0x7b3cbcb7b4d1b1b7,0x37b0e0b7b311cb33,0xc17b7bdc7b86f7b3,0xdfe7f0d117b17be,0xf120f7b20f7b9927,0xfdb114140e1fbfeb,0xb11221179f1b11f1,0xe4190f7b16551ed3,0x333b3cbcb3d1e1b1,0xe11b1430b0b311cb,0x3d441b40d1e190f3,0x831dfeb1e83b0d3b,0x409eb889ffb931df,0xf006f9ab4abab60f,0x6b4c6ba1c46ffba8,0xfb0e41cfb4c4ca0f,0x85b0dddfbdd39f5b,0x2f4460f49b484948,0xf6b4f6f7ca2f9bf,0x4e7f40d440e80e4a,0x6b8a0f6b860ff1f9,0xf0d81cf0cf2e899f,0x844cf3cf9949492c,0xf494141df960f49,0xba0f6b88241df6b6,0x8fba0f6bfb6b5cff,0xab4abab6006558fb,0xb0e060eab60101ab,0x2b54a7727aa60dbd,0x441df6162b6470df,0x3e52688991d5f67b,0xf6541e28dbdb8554,0x42e5893cf890d601,0xf5255541df526556,0xb60f661e565626a0,0x4ab60f4614ab4aba,0xf220bf6969699ab,0x40e91460d64bf66a,0x29694940e90e4941,0x2696960e54949492,0x949944cf1e969662,0x61e9622649494226,0xe5455a0f262641df,0xab4ab49ee593e510,0xfb1e2e8f28dbdb89,0xb8890e4940dfb5bf,0x9849491e29284dbd,0x1e249491e249dbdb,0x99b1e26cf2db8db8,0x6941dfcd841df336,0xd00abab0339a9fcd,0x44a770d7aa3d02d2,0x43e917b17b30b0b3,0x62268dbdb89949b9,0x1e9141df99446556,0xb0d0d9b9b4960f4,0x2b0b90b2b0d2b0b6,0xdbdb8997b117b2b6,0x446556ed690e2968,0x2d2d00abab0ecec,0xb0b344a770d7aa3d,0x442e94ecec43e930,0xb60e50d0d9b9b60f,0xcdb4b89b9b767fb9,0x20c0ced24b84cdb4,0x597f50c26c6c226c,0xb33d51f651f7bf36,0xbdb889b9b7bfb9b7,0xb97f3e54e2ed288d,0xdb241df83d7bdbf7,0x41df51e28670dfdb,0x51e2fb9bfb9b1e55,0xe2ed2525db8db81e,0x767fbe0f60e21e51,0xc4c64c9c4b657ffb,0xdf68b60c0ced64b9,0xf56f60c67cf8bb41,0xb60b0b49f01f3633,0xb61f7b33c21df0d0,0x770df7b42f93f7bf,0xd6770df770df7b9c,0x2abf26d41df7b7be,0xf0d7b01f7b56f60e,0x770df9c9c5cf770d,0x22641df66fbfb6fb,0xc9c6fb0dfb0d66cf,0x69c01f9c0d622669,0x526260e28cf622ed,0xb68dbdb89b2b2b65,0xb0b6336cb3323cbc,0xe0b63561310b0b60,0xf61626889b9b3360,0xcfb61e51b7f67b9c,0x256db8db85649469,0x562e5626552e2ed6,0x3630b10b3630b60b,0x6d7f7b61051df166,0xed262e28dbdb8944,0xdbdb89b2b2b62e56,0x6356cb3323cbcb68,0x526889b9b3360e0b,0xe56260e569cfb60e,0xf1bdbdb1b1e41ec0,0xf3b223b2c7f3bf8,0x1151df1f8fd0f55d,0xb41ec3e169fd0f2e,0x3bd0f1b111b41141,0xb3bf8f31311cb1cb,0x1b1e41ec10b0b317,0xbec0e23b3b1bdbdb,0xacf1ecec55ecc7f3,0x1b40e1ec1e1ec2e1,0xcb3bec1b111b4114,0x317b3bec31311cb1,0x1b41b8441b410b0b,0x41b441b441b1b41b,0x41b0e41b41b4db84,0x88db8db4e80edb1b,0xe44e84ebdb4dbeb4,0x351df400e4dbdb82,0x494ab4ab40dbabdb,0xba41c488dbdb881e,0xf6b4c44c41cdb4cd,0xb848db6b3c6b3cbc,0x4dbdd44db5b4db8d,0x11011011ab011ab0,0x3e5451221421db10,0xdbbcdbeb00e51414,0xc26c26c20c2eb0bc,0xb00b030ab2e5ab50,0xdbdb351df0e0300,0xe20e04003e51e20e,0xdf23e5db0db01e51,0xb7c3b7c1e51e2551,0x3bc7fad3b3c3b3c3,0xe2abf23b651dfc7f,0x6b3bec3bf8f233f3,0xad6bb70df3c3cbcf,0x72551df2e2ad1d7c,0x3cad7cecec1d70e2,0x24b24c24b2e2ad6b,0x20c4e23cecec6b4c,0x751df28b20c0e20c,0xb0e0320b20b238e2,0xdbdb0091e0ab090a,0xe549493e51e2920,0xc2eb0bcdbbcdbeb0,0x2e5ab50c26c26c20,0xf0e0300b00b030ab,0xe51e20e0dbdb851d,0xdb01e51e2b4f2e03,0x51e2951df23e5db0,0x3fe5155e21df13e,0xdbdb41b10fe142e1,0xb1b1e21e41e21b1b,0xb5351e2ccf2db1bd,0x7b337b0b0b50b0b7,0x7bcb91b1b7b9440e,0xb7b311cbcb7b0e3,0xdb89440e7b337b0e,0xb227b2e4f7b7b8db,0xb51dfd0f7b0e50e7,0x7bec1d0f110e7b11,0xf7b20f7b997d7d1,0x33bcb1e1b1e41ec2,0x30b0b311cbcbec0e,0x1ec1e1ec11fbf1ec,0xb111b4110e41b41e,0x1e4f13b3bec3becd,0xb50b17b515ec2121,0x7b5530b7b0b37b30,0x27b7b8dbdb89440e,0xe57b7be4f7b7b0e,0x40e7b11c51dfec7b,0xe37bcb4d1b1b7b94,0xe0b7b311cbcb7b0,0x117bec110e7b337b,0xf7bec9d70dfdcec,0x90fcbf190f20f7b2,0xf0e33bcb1e1b1e41,0xe130b0b311cbcb30,0x181b11dbdb114140,0x90f551e4f3b11221,0x1b4ec3e190f117b1,0x60f883b7d3b30f44,0x40dbeb88db88ebdb,0x51df088abdbabab8,0x84cdb4c4c881cdb8,0xdbdd88db44dba1c8,0x4b4f0e40e8485b88,0x8846b6b407f6b9b4,0xedb4dc47d80e4db,0x9849494e8dbdb4e8,0x9b9848dbdbd51df8,0x6b88dbdb88b4f494,0x955db8db81e6bb9f,0x149ce5ab5ab55455,0xe2924dbdb81e4149,0xe28dbdb80e549491,0xdbdbd51df8981e91,0xdb81e249491e2849,0x70e2ed3e2c9f2db8,0xc24c24b2951df272,0x61df8b220c24b24,0xb20b231e20c0c1e2,0xf7b1d7b8d7b320,0xdcf7b7be4f7b6b7b,0xd7bec7b2ccf2e27b,0x80df00f00fb9f6b7,0x2c9f27b1d8d7b6b0,0xb00f7b8decec1d1e,0x200fecec6b1e27b6,0xe1ab05151ab0ae,0xb0bcbc00bc0ebeb0,0xe00c06c06c00c0e,0xb00b03040ab0ab,0x4414410101101103,0x4ce014141441441,0x3bbb3b9bbb9e042e,0xbbb3bbb3becfbbbb,0xe1fc3e1bc1b111e9,0xdf3b1e14b4b1e100,0xe1fcf0e187f11361,0xb41b1e11b1561df0,0xb9e41e18de141de1,0x61df0e3b88661df3,0x1df6eeb86861e3b7,0x68f4b1fc109eeb86,0x61df18187f14b4b1,0xfc01e4b1a61df19,0xbb61df4bfc0fc0fc,0x61df1e4bc61df2e4,0x3e16c2118e61df8d,0xb1e11c1c1e140e1a,0x1df0e1ed11361df1,0xe1b1e43e1cb0e1f6,0xb50f0e3b2250f3b1,0xe127e11b2e1411e3,0x1b2e42241e1b41b1,0x26262e1b22]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w67,w0,w1,w8,w32,w64,w166,w352],[w67,w0,w353,w1,w8,w32,w64,w166],[w67,w307,w0,w1,w8,w32,w64,w166],[w256,w67,w0,w1,w8,w32,w64,w166],[w67,w0,w25,w1,w32,w64,w166],[w67,w0,w1,w8,w68,w64,w166],[w67,w0,w1,w8,w169,w64,w166],[w67,w0,w1,w8,w32,w354,w64,w166],[w310,w67,w0,w1,w8,w32,w64,w166],[w237,w0,w1,w8,w32,w64,w166],[w307,w0,w1,w8,w32,w64,w336],[w0,w25,w1,w32,w64,w166,w336],[w0,w355,w1,w8,w32,w64,w166],[w0,w1,w8,w68,w64,w166,w336],[w0,w1,w8,w32,w328,w64,w166],[w0,w357,w1,w8,w32,w64,w166],[w0,w1,w8,w32,w260,w64,w166],[w256,w374,w0,w1,w8,w32,w64],[w256,w0,w25,w1,w32,w64,w166],[w256,w0,w71,w1,w8,w32,w64,w166],[w256,w161,w0,w1,w8,w32,w64,w166],[w256,w0,w1,w8,w68,w64,w166],[w343,w0,w1,w32,w64,w166],[w376,w0,w1,w8,w32,w64,w166],[w0,w25,w1,w15,w32,w64,w166],[w16,w0,w25,w1,w32,w64,w166],[w325,w0,w25,w1,w64,w166],[w0,w25,w1,w32,w64,w202,w166],[w267,w0,w25,w1,w32,w64,w166],[w0,w25,w1,w32,w64,w166,w181],[w0,w25,w1,w32,w64,w181],[w197,w0,w25,w1,w32,w64],[w0,w25,w71,w32,w64,w166],[w0,w25,w200,w32,w64,w166],[w0,w25,w1,w68,w64,w166],[w0,w25,w1,w169,w64,w166],[w0,w25,w1,w32,w64,w166,w373],[w310,w0,w25,w1,w32,w64,w166],[w0,w1,w249,w8,w32,w64,w166],[w318,w0,w1,w8,w32,w64,w166],[w0,w71,w1,w8,w32,w64,w166,w311],[w0,w71,w1,w8,w68,w64,w166],[w0,w71,w1,w8,w169,w64,w166],[w310,w0,w71,w1,w8,w32,w64,w166],[w0,w366,w1,w8,w32,w64,w166],[w367,w0,w1,w8,w32,w64,w166],[w161,w0,w1,w8,w169,w64,w166],[w0,w1,w362,w8,w32,w64,w166],[w377,w0,w1,w8,w32,w64,w166],[w363,w0,w1,w8,w32,w64,w166],[w69,w0,w1,w8,w64,w166],[w378,w0,w1,w8,w64,w166],[w310,w0,w1,w8,w68,w64,w166],[w203,w0,w1,w8,w64,w166],[w231,w0,w1,w8,w64,w166],[w0,w1,w8,w32,w64,w346,w166],[w337,w0,w1,w8,w32,w64,w166],[w332,w0,w1,w8,w32,w64,w166],[w379,w0,w1,w8,w32,w64,w166],[w0,w364,w1,w8,w32,w64,w166],[w0,w347,w1,w8,w32,w64,w166],[w262,w0,w1,w8,w32,w64,w166],[w0,w365,w1,w8,w32,w64,w166],[w0,w380,w1,w8,w32,w64,w166],[w381,w0,w1,w8,w32,w64,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 300) (nx := stop_x_7) (decHints stop_P 5225 [0x1b115c1b114140e1,0x1df3b118b8b11fcf,0x1bd0b0b1e101f1f6,0x50e1ec3e11b143bd,0xdb1bdb1b3e41b451,0x3f3b3bd3f3b071df,0x650e623b23b250fd,0x1b1141410bbd2e15,0x13311561df1b115b,0x1e1bd0e10d1cbcb1,0x411d0f3e11b14515,0xf3bbd1bdbdb1b1e,0xb41165563b223b25,0xbd1663bbd3bbd441,0x15b1b114140e1acf,0xcb113311961df1b1,0xe41bd30b0b17b1cb,0x50f3bbd1bdbdb1b1,0xb141165563b223b2,0xd1b41bd11d0f3e11,0x151df1d3f3bbd3bb,0x3b1bdbdb1b1e41bd,0x55650f3bd3f0e23b,0xb115c1b114142e16,0xcbcb113311a61df1,0x3e11b1430b0b17b1,0xb171df1b40e1bdec,0x44eb1b441b3bd3f3,0xbebeb0e41b271df9,0xab1b1bab471f01b1,0x1b4c4c441c1b04ab,0x441b60f44a1c444c,0x41b41b845b441bdd,0x4b2f41b1b41b1b0e,0x480e41b441b441b4,0x9889989981e1b41b,0x2e492e4998998988,0xc3c88371df6b1e49,0x7c3c7c3c471df7c7,0x77c9b3b0e58fb8fb,0x80dfdb4b89b9b73b,0xb661df84cdb4c4c3,0x26c6c220c2b61df4,0xb597f50c0c50f26c,0xd51f3b51f071df33,0x889b3b7c3b9b9b3b,0x7f54e250f288dbdb,0x83b171df3bbd2e59,0x28380dfdbdb371df,0x1e27c9b7c9b1e51e,0x50f2525db8db81e5,0xb0e25571df1e51e2,0xbecf7c73b77c12f3,0x3b4c4c480df3c4b3,0xc61df4b761df3c4c,0x71df8b671df60c3b,0x6f60c0c50f68b3b7,0xd0b3b0bd3f33bed5,0x3f3b7c3bb1f7c3b,0xdf3b3c3b480df3c,0x871df50f3b50f648,0xbbd2ccf0e256f63b,0xc3c471df8c3bd3f3,0x266fb7c67c480df3,0x69c3c67c8c7c8c62,0x50f63c8c3c8c6226,0x526260e2971df622,0xdb5bdb689b2b2b65,0xcb60e32cbd61df86,0x60b0b10b0b6131cb,0xb9b3360e0b635633,0xf6a71df161626889,0x9469cfb0e561b71d,0x52e250f62db8db84,0x630b10b563e56265,0xf60e1661130b60b3,0xdb89446d71dfc71d,0x62e5650f262e28db,0x86db5cdb689b2b2b,0xcbcb60e32cbe61df,0x89b9b3360e0b6356,0x1df529cfb0e56268,0xd0f0b60e56265557,0xb2b02b0be71df565,0xbc5beb5b02bab2ba,0xc6c330c3eb5bbc5b,0x311e30c0ccb36c36,0x31e5b1e2b330b30b,0xfd0fd0f66f61e3cb,0x1e5b2b5b1e36b51d,0xe31e5b5e31e2b1e3,0xfe30e0bee3cbcb3,0xfe1f71df0b30b0,0x41e31e1b41b0b10b,0xe0b1e1b1e31e0b1e,0xb41b47e0b1e3cb31,0x41b441b1b41b1b41,0x45c5b441b41b41b4,0xbfd5b0e1b441b41b,0xc5b94d94d2c5bfd2,0x1b41beb42b5b5c95,0xc5c5b2e492e494eb,0xbab1b081df400e45,0x5bfd2c5bab4ab401,0x2b5b5c5c2b5b2bfd,0x4c41c1b4c1ba41c4,0x81df45b5c5c5b4c4,0xb042b5c8441b41b1,0x1011011011ab011a,0xe0b1414148b14410,0xc0eb0bc0bc0eb04,0x5050e00c06c06c0,0xdf0e0ab2e0bab0b4,0xe03e0b0e048e0081,0xb8b2b8b2c2b1e0b5,0xb5b3b2b3b2c7e0b2,0xcb281df1ecb3b5b3,0xfcb3cb33bec3bdbf,0xecb1e5b2c5b2e351,0xc3cbcb32b2c2b2c1,0xecb72b2c8b78b2c2,0xb4b5b3cbcb31e5b1,0xcb2e34c5b4b8b4c8,0xecb0ccb0ccb33cb,0x3cbcb3251fcbcb0c,0xc51f8b58b381dfec,0x11b141451fcbcb5e,0x780df8b185f3b11b,0x1ec116115ec11561,0xf1b1b181df91e0b1,0xab40648b8b64880d,0xe0b49ec496ab40ec,0xcbc1beb61b8b8b61,0x1b9ec1b96bc1bebe,0x8b0c481df0c61e0b,0x6c780df6c8b0c66c,0x780df8b68b381df6,0xab030ab03005fe0b,0x8b8b2c2b2e02b1e0,0xc0eb04e0b494942b,0x6c06c00c0eb0bc0b,0xab0b9b05050e00c0,0xe0581df0e0ab2e0b,0x2b1e0b5e03e0b2bb,0x2f7e0b2b8b2b8b2c,0xdc5c5cdca3ffbfbc,0x366980df8b8b94f6,0xecec59f6563ec5ec,0x81dfdc1e0b6c51df,0xb8b6dcb80df5c5c6,0xc6ab60ecabec0668,0x65c8b8b61e0b6ece,0xc6bc5cebecbc5ceb,0x81df0c61e0b5cec5,0xdf6c8b0c66c8b0c7,0x8b68b881df66c980,0x71df107fe0b980df,0x4fe103fe0b10b0bf,0xe31e41e31e1b41b1,0xc0e5b1e3cb31e1b1,0x4ddd5c981df4deb5,0xab5cabab2b405ceb,0xfd1c5c581df0dd2b,0x1c2c5b4c5c4c4c2b,0x1dfdc85c8dcdd5ca,0x42b0e4944d445c68,0x7f42bfd42c5bb3f4,0x5b0e45c5b5b4dc4e,0x2c5bfd2bfd5b0e5c,0x5cdd5c5bdc4ddc4d,0x81df2b4fd45b2b5b,0x45c5c5b5b2b42b4a,0x5b2bfd5bfd2c5b5b,0x5c5c5b2b5b5c5c2b,0x470df0b00b2b2b5b,0xb0e090b90bb81df9,0xba0dbdb0e090eab2,0x7b446556aa2c0e72,0x2b442b992b2c17b1,0x33cb4d1b1b4d2bec,0x2b332b0e0b9344cb,0x4ec2b42b2ba81df9,0xfecec0b50b0e2b2c,0x2b55ec0bec0bc81d,0xba0dbdb00abab02b,0x44ec55ecaa2c0e72,0x1b1b4d2bec7b117b,0x4cbcb2c0e32bcb4d,0x2bec92b2c30b0b34,0x2b2c2b44ec0e2b44,0xc78b72b2c8b0e30e,0xb4c8b4c5b4b8b2c2,0xb2cb51fcb0ccb4b5,0xb5ec51f8b0c0c1ec,0xcb51fcb881dfec58,0x1ecb1e5b2c2b2b2c,0x1df7bec7bcbd81df,0xc5b3cb351fcb3317,0xb2c2b2c1ecb1e5b2,0x31e5b1ecb3cbcb32,0xcb0e3cbcb3e3cbcb,0xc109eeb5b6eeb3cb,0x318179f1331cb31f,0xb2e3fc0fc01e3131,0x590f0b10b156be3c,0xeb5b02bab4ab402b,0xccb3eb5bbc1bbc1b,0x10c36c6c336c30c0,0x1414330b30b0e30e,0x1161331cb311b11b,0xb1b2b5b13131190f,0x2b2b42b2b1e345b1,0xb2e31b5b1b5b5e34,0xc00ebeb41eebde3c,0xeebc3f01b0fc1bf,0x41b8441b41e4b44b,0x4ebeb1bebeb1b41b,0xab1babfcbc0deeb,0x901e4babfcbc1bbc,0x4b4fc0fc904fc0fc,0x4c4c4b4b4c4ba1c4,0xb8441be81df41c4b,0x4b41bdd441b5b441,0x4b091df2e4bf81df,0xeb8191df8190df1e,0xcabab9fcbc0eb41e,0xba1c94bbcbc90abf,0x91c4b4c4c4b4b4c4,0xdd0e95b0e91e889f,0xfc000eeb40eeb5b9,0x1e4b94bf4f090fc9,0xb9ebeb494940e849,0x91df3eeb291df5ee,0x901e4b1eeb491df3,0x5dfc0fc905dfc0fc,0x691df2e4b591df4b,0x1c8791df813f1e4b,0xc4ceb4ceb4ba1caa,0xaa1c4ba1caa1c774,0xf05f2e71eeb4ba1c,0xbeb5b2c2c5b98899,0x2e7891df77eeb4ce,0xf1eeb82c85b1e75b,0xfc590dffc0eb291d,0x8db81e4b95f4b9b0,0xa91df8991df898db,0x7fb91df8488db4db,0x89eebdbebeb9dc9f,0x8001e4b3eeb8ebeb,0xbc08fc0dbdbc91df,0x8abfcbcdbabdbbc8,0xb590dffc0fc9b0ab,0x4b4c4ba81c2e4b84,0x91df4b4c4b4c4b1c,0x8db8db80eeb1e4bd,0x889f88dbdd88db5b,0xbcbc80eb8eb88484,0x4bbc0abab8fcabfc,0x4c4c4b4b4c4ba1c8,0xdd0e85b80eeb1c4b,0xfc990dffc01eeb88,0x92e81e4ba5f4b9b0,0xb9bebeb9dc9860df,0xf8001e4b6eeb86ee,0xfc9b08fc00fce91d,0xf2e4b84b990dffc0,0xf1eeb1e81e4bf91d,0x4f0fc2bfc0eb391d,0xb9880cf1e4b2c4b2,0xdd2b5bdd5c95c2b5,0xeb49dd5c45c0a1df,0xebeb2b5beeeb5ceb,0xc0fc1a1df01e4b5b,0xfcfc2a1df5b002bf,0xbc0b90df5bfcfc00,0xabfcbc0abfcbcdaf,0xdf2b3e4b2c4bab5b,0x4c4ba2c1c6e4b3a1,0x2b5b4c4b4c4b1c4b,0x4a1dfdc88dd5c85c,0x1df4eeb88dd5c85c,0xf0fcb90dffc0eb49,0x881cf1e4b27f4b08,0xafebeb9dd95a1df9,0xa1df01e4b2b9eebd,0xcdaf0b90dffc0fc6,0x7a1df4bb90dffc0f,0x1df1e4b8a1df2e4b,0xeb2b5b2b5b8dd89a,0x4b05bfcfc5b0eb2b,0x1eeb2b885b1e4b2b,0xb2c4b44f0fc2bfc0,0xb5bebeb9882cf1e4,0xfcaa1df01e4b7ee,0x9901e4b2c4b2bfc,0xb5f771f09ba1df90,0xd51df884cf3cf1e7,0xbc002ba81df92b9,0x1df80891df2e7bc0,0xf1a1df0e91df80c9,0xb1e7aa1df2b06a1d,0x5b2b0ca1df5b00ea,0xe7ea1df2e7da1df7,0xb009908fa1df82b1,0xe75b75b05b0b1df5,0x1e5b99b9141df1,0xb09b05b2e7bc00bc,0xe75b5b02a1df5b09,0xab1b1df5b05b5b01,0xe5b1e75b2e75b70e,0x74b591dff81df4b1,0xc2b1df0ea1cc4f2e,0xc5b371df88241df1,0xb1dfa1c0e4c5b2c2,0xf2c4b84b84ba1ca3,0x1df2e72c5b4b7a1d,0x1c0e4c1e75b2e7da,0xf4b82c85b2ba1caa,0x5f2e74b691df091d,0x5cf1c4b1df0ea1c1,0xb2b5b471dfb9fbcf,0xa5b1dfa1c0e4c5b2,0x91df4bd91df4ba1c,0x2b5b4b3a1df2b4bf,0x1e75b2e7ea1df2e7,0xe4c6b1dfa1caa1c,0xb2e2b1e85b2b2b5b,0xdb85b2bfdfd2c5b9,0xb1df85b5c5c5b8db,0x4e80edb488db4db7,0xeb0e85c85c88dbdb,0xbfdfd5b88ebdb8db,0xc5c5b5b88dbdb885,0xbdb8b1df8085b5b5,0xdbdb88ab8ab80dba,0xc82b5b5c5c2b5b88,0xc84c81cdb4cdba81,0xc88db8db85c5b884,0xdd45c4dddd5c82b5,0xab1df4deb5c9b1df,0xab2b2b05ceb8dd5c,0xbb1df0dd2bab5cab,0x4c5c4c4c2bfd1c5c,0xe85c0e5ba1c2c5b,0xf2e2b8791df191df,0xfb5b2bfdfd2c5b25,0xe5c5b5c5c5bfb88,0xd5c2e82c5b82bfd8,0xb5bfdfd5b2b5b5cd,0x5b5b2b2b88fa1df2,0x2bfd882c0e5b5c5c,0x5b5b2b5b5c5c2b5b,0xe12d8e1015b0e85c,0x151ab157e1441df6,0x1b00ba1df1b40ab,0xb14040404040401b,0xc0c11eb1bc1bc1e,0xab110c16c6c116c1,0x10b131ab151151ab,0x2d02d02d02d0110b,0xe3bcb1df3b2d02d0,0xf9b31f1e3bdb1df2,0xab4ab451e09beb1d,0xeb0bc2dbc2deb050,0xc7b6c7b6c7b0c7b,0xb937bab957b54ab4,0x2d0e04400390b7b0,0xd5f7b497b497b01e,0x9009047b47b947b4,0x2d04040404040400,0xb2d02d02d02d02d0,0xdf20f7b20ffb1df7,0xf7b20f0c1df7bf90,0x1c1df9b7df90df20,0x992b992b2c09909b,0xe02b02b08b4e0494,0x1df0032b02b0b0b1,0xab5ab51e02b0e0ca,0xdf0e2b2cdb0db0e0,0x2b7a7a2ca2b2b2c1,0xb9b6005ab5ab62b7,0x9b6fb1df9bcb1df9,0xf5a21ea8dbdb81e7,0x52b2c2c2b1e5541d,0x4b84cdb4cdb4b80e,0xb5750c76c76c70c7,0xa1df87732b1e2c32,0x51ea2e73e57a6e7d,0x522ea575db8db81e,0xdb1df8ce0f652c1e,0xbb1e712f60c1df8c,0x3c1df1eabbf0ff0f,0xe2b6c9f22641df6a,0xbb4c64cbb4b67271,0x32b0e70c2ea0ca4b,0xb0b2b0b0b2c1df2b,0xa1df1a0df77332b2,0xb62261ea3e72ae7e,0x2b0e74c1df2ea1e2,0xb00b5c1df44622b2,0x303abab0babab30,0xa0dbdb0e060eab2b,0xdf60e52baa2c0e72,0xe5622c61c1dfeb1,0x352bcb33cb8dbdb8,0xa1df82b332b0e0b6,0xb552c522b0e582bf,0x7e102e1013e52b22,0x1ab1ab102e13e515,0x1bcbc11bc1ebeb1e,0xc6c116c10c0c11eb,0xabab55ab55150c16,0xdb40110b10b13155,0x240401e51e201bdb,0xf23e5db0db01e51e,0x4ab4004e51e26c1d,0xbcdbbcdbeb0e0ab,0xc6c226c20c0c92eb,0x7b55ab5ab0e50c26,0xe04400390b7b0b93,0xb3e51e29200dbdb1,0x1e209dbdb9047b47,0xdb01e51e240401e5,0x51e27c1df23e5db0,0x1df0e26c1df0e21e,0xb24c24c24b27277c,0xc1ea8c1dfa2a0ca4,0x320b20b2320e70c0,0x1eabbf0ff0fbb1e7,0xe2b1e26cf2a9c1df,0x2b1e21ea6e728e71,0xe1011e20e722ea1e,0x10b1ab10b2e1304f,0x1b000b1df1b40ab,0x1eb11e340401e31b,0xc10c0c11eb1bc1bc,0xac1df10c16c6c116,0x10b10b1ab0e15151,0xcb2e32d02d01e3ab,0xb0ab4ab40b0ee3,0xc3eb0bc2dbc2deb,0x59a9f7b0c36c36c3,0xb30b30b3ab39957b,0xcb302d2d0e04400a,0x2b03e347b47b1e3,0xd05e340401e305b0,0xa9f6be3cb2e32d02,0xbab2b0b09b9b1619,0xc2dbc2deb00b0ab2,0xc36c36c30c3eb0b,0xb0ab30b30b3ab1e3,0x1e3cb302d2d002b2,0x1df5b2b01e369b96,0x2b001e35b05b001b,0x2e32d02d05e32b00,0x1c22aa20e0cde3cb,0x223cb6c0e26c221c,0xc1c6b96faa34f3cb,0x1df281dfcb3e26b1,0xf1c1c2b1df6bcbd8,0x2a2cacba2a2a3a0d,0x2cb1c5b1ccb1c21c,0x6c6e3bc1df2e3cb2,0xb2baa2b0e0c6c0e3,0xb5b1e31e25b1c1c5,0x21e3a2a2a5b1c1c2,0xf51f8b325e31c21c,0xf51f51f8bcc1df51,0x2c78b72b2c8bdc1d,0xb84cdb4cdb4b8b2c,0x36c36c6c2cb0ccb4,0x2b2b2c1e5350c0c3,0x5cb21ecb8dbdb82c,0x2c83cbcb3571df2e,0xe52c51ecb85bdbdb,0xb31e51ecb3cbcb31,0xcb30ecb335353cbc,0xfaa8b0e0c2e53523,0xcf8bac1c1c8bec1d,0x1df0d1df8bfc1df7,0xa91f6c38b8b6c31d,0xdfd9f1c1cd9f38fa,0x871dfdcf651dfd41,0x4b1dfd9f338b8b33,0xdfa3c1dfad9f1c1c,0x9f1cd9f38ba3a9c1,0xb38b8b338b1c31cd,0x3d1df8b2d1df7cf8,0x8b5d1dfaa8b4d1df,0x8b26c30e0cac1c1c,0x6a0dfb6faa53f6c3,0xdf228cf6a0df1c1c,0xdf6a0df38b8b3971,0x1dfa6a0df1c1c6b1,0xc6a0df38ba3a2a4c,0x38b20e38b1c31c21,0x1b1e135e19cfce13,0xab1011e41e31e1b4,0x1eb11e1b5e3ab0e1,0x1e3cb2e3bc1eb1bc,0x16c10c16c10c10c1,0x3510b1510b13e36c,0xb0e3510b10b1511e,0xb5b02bab2bab2b02,0xc3eb5bbc5bbc5be,0xc0ccb36c36c6c33,0x530bec57b5ec0b7b,0x1e5b1e2b530b30b3,0xf7becb7f7b1e3cb3,0x2b5b3e3b71dfa71d,0x5b5e31e2b1e31e5b,0x7b0e0bbe3cb2e31e,0xbeb809bab7bab0d0,0x6d1df2eb8bcdbbcd,0xc26c6c226c20c0c,0xb7b0d9b7b5e0b5e5,0x26af288dbdb889b9,0xb7b1df83e0b3e51e,0xb1e51e287a0dfdbd,0x3e51e0b1e51e21e0,0xb101ab1ab0e1ae0b,0xebeb11bc1bcbc11e,0xc116c16c6c110c1,0x1b2e1415e0b5e50c,0xbdb41b3e0b3e57e1,0x21e0b1e51e21b1bd,0x7e0b3e51e0b1e51e,0xb1e02b00109010e0,0xe0b1e51e22c20dbd,0x2eb0bcdbbcdbeb04,0xe5ab50c26c26c20c,0xe0ab2e0bab0bab2,0x51e20e0dbdb8b1df,0x1e0b1e51e23e0b3e,0x1051dfce1ae0b3e5,0xe1ab1ab1013e0b1e,0xc11eb1bc1bc1eb0,0x310c16c6c116c10c,0xe1b41b5e0b115151,0xb1b1e0b2e48b8b41,0x1df3b1e0b2e1b8b8,0x7bae0b3b8b3b8bcc,0xb07d1dfab7bab7d0,0x9a0dfbc5cbc5ceb7,0xc8b0c0c8d1df7beb,0xc7b6c6caa0df8b6,0x3e71df57b5d0f37b,0xc7bc6f7b7d7b5e0b,0xb8bc5f7b9a0df5c5,0xd0fd7f7b7baa0df8,0x3e0bd71dfc71df7b,0xdf5c5c9b1df9a0df,0x1df7b8b8b7b7d9a0,0xb7b1e0b7dd0f7d5c,0xcd0f5c9a0df5c8b8,0x7b8bdc1df7b1e0b5,0x10e07e0baa0df8b,0xb2c2b2e02b1e0109,0xb04e0b1e92b2b8b8,0x6c00c0eb0bc0bc0e,0x30ab0ab0300c06c0,0x1df0e0ab2e0bab0b,0xb5e03e0b2bbe0bb,0xb2b8b2b8b2c2b1e,0x57e11b2e1410e57e,0xe1ab1ab102e1313e,0xc11eb1bc1bc1eb0,0xe50c16c6c116c10c,0xb10b131550b50b0,0x1e31b1bdbdb41b11,0x33e51e31e55e31e5,0xab2bab2b02b4e53e,0xb8bcdbbcdbeb802b,0xc6c336c30c0ccb3e,0xe3550b50b0e50c36,0xdb883e2b330b30b0,0x3e33e51e3cb388db,0x1e51e385bdbdb2b8,0x53e33e51e31e55e3,0x1e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 145 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w21,w0,w1,w8,w32,w64,w166],[w7,w0,w1,w8,w32,w64,w166],[w43,w0,w1,w8,w64,w166],[w70,w0,w1,w8,w32,w64,w166],[w0,w1,w8,w32,w64,w77,w166],[w78,w0,w1,w8,w32,w64,w166],[w67,w0,w1,w8,w32,w64,w166],[w307,w0,w1,w8,w32,w64,w166],[w0,w1,w8,w32,w64,w166,w336],[w256,w0,w1,w8,w32,w64,w166],[w374,w0,w1,w8,w32,w64,w166],[w0,w25,w1,w32,w64,w166],[w0,w71,w1,w8,w32,w64,w166],[w161,w0,w1,w8,w32,w64,w166],[w0,w200,w1,w8,w32,w64,w166],[w375,w0,w1,w8,w32,w64,w166],[w0,w1,w8,w68,w64,w166],[w0,w1,w8,w169,w64,w166],[w0,w1,w8,w32,w354,w64,w166],[w0,w1,w8,w32,w64,w166,w373],[w310,w0,w1,w8,w32,w64,w166],[w382,w0,w1,w8,w32,w64,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 145) (nx := stop_x_8) (decHints stop_P 1834 [0xbc0eb0abb0f1eab,0xc76c76c70c7eb0bc,0x43011f45054e0f00,0xd0b0f3eab340b00b,0x2fa1f1e721f702d2,0xb4b1f42b61f49b40,0xd02d02d01e700fea,0xe734f2e7c2f72d02,0xf1eab2b91f9b2b1,0x7eb0bc1bc0eb1abb,0xc53f76c76c6c770c,0x1f9b5159b63f10c0,0xab32b0b10b12f317,0x73f712d102eabb0f,0xd2f19b183ff3f1e7,0x940dfabab122f12b,0x2d02d01e7eeabc1f,0xe2f2e772f72d02d0,0xe6c2b82f9b2b1e7,0x1ff2f2e0c86fae0c,0xe9f4c4ce9f73f772,0x2fcb14f92f04f93f,0x4c4cb2fe9fcb42fa,0xc7cb7a3f703f7e9f,0x4ccb4ce9f4ce9f72,0xe5cbc3fb3fcb4c5b,0xb60fab60fe0ff4f0,0xcf1feb52f24f05fa,0x8fedeb52fbcf1fb,0xc6cd60df26c20c0c,0x5f33fc4f44f0ced6,0x34af0b96f0b25f31,0xff3f60f60f02fa1f,0x2ff1ff1f52f52f83,0xd60df2293fed52f5,0xfc4f44f0e5a6f5ed,0x5f52fc6f48fb6f38,0xa0f60f52ff1f60f3,0x74f5564f54f60f22,0xd60fd6f60f45f60f,0x52ff1f5552fed22e,0x25523f2f1f52ff1f,0xdf2ed255fedd60df,0xb1414565f55afd60,0x6f5122104f21db11,0x1e6f175f533f3e5a,0xe24a70dfdbdb58f8,0x9ab0e5ab5f6f2e51,0xb5bc5eb2e51e2494,0x50c4e5db8db8bc5e,0xf26c56c50c56c50c,0x50b50b535e51e207,0x8f5ab5ab0e552f1e,0xc5eb5bc5bc5eb56,0x50c0c556c56c6c55,0x4fb4f9b350b50b3e,0x1e292f28dbdb89bb,0x95f17f94f585f2e5,0xe70dfdbdb27f8a5f,0xb4f9b1e5b5f51e28,0xb8db81e51e2b4f9b,0xf14e51e278f23e5d,0xbeb188f4ab1ab463,0xf1bbc1bcbc180df1,0x6c33f20c17afeb6a,0x4f0c0cc5f3b6c16c,0xb10bd5f3152fc4f4,0xbd2f14161f4398f0,0xb180df11b1180df1,0xc4f44f133f2114f3,0x91f5f1e5f585f0e5,0x2294180df1b1b47f,0x591b229494945594,0x25506f21b91b91b5,0x3f233f2a8f33f33f,0xe30e0b59af557f3,0xc3bc3eb32b3ab3ab,0xc336c30c0c33eb3b,0xaaf35350e30c36c6,0xe3cb31e5b1e2b0e3,0xf0be5f94f75f38f1,0x1e5b2b5b330e0b16,0xb2e30b0b31e2b1e3,0xb3e3cb330b0b31e5,0xb141430b0b0e30b0,0x80df31a2fcb11b11,0xb16f0b117f1b6f15,0xdf1b1ba4f90b33e0,0xb4949cb33cb4680,0xbab0e0bab0bbaf2e,0xb2e0b1b91b9cb33c,0xfcbbc0beb0bbc0be,0xc4e0b580df3cb367,0xc0b0c0b6c0b0c0b0,0x2e0bb8f2e0b6c0b6,0xab0bab0e0b32e0b5,0xc0bbc0beb0bcaf0b,0xc6c0b0b0c0beb0bb,0xe0b0c0c0b0b6c0b6,0xb1f0e0bc8f0e0b50,0x9f5c5cf9f22f2b2b,0xfcbd80df3342fcbf,0xf2e0bf5f95fe6f48,0x9f5c5c36ff9f0b77,0xaf2bd8fcb33cb2bf,0xf9fcb33cb1e0b2be,0x46fcb1e0b5cf9f5c,0x331ae0bd80df3cb3,0xcbc33eb12b3ab1ab,0x330c1fafeb33bc1b,0x3310c0c336c16c6c,0x1b14140e30bf3515,0xf1c6f1331cb311b1,0x5b0b77f0e0b331a5,0xb42b1e345b1b1b2b,0x5b1b5b2e30b0b342,0xb3e3cb330b0b31b,0xfe8feb30b0b0e30b,0xcb2f7c1f2eabeb87,0x7f27f58f35f774c4,0xb0ebc2b36fa4f2b4,0xb1bfeb97f7eb74ce,0x2bebb7f56feba7fe,0x9f2eab09f2eab66f,0x774c74c2bf71eab1,0xbf39f2b74c74c29f,0x5bf94bf9e0f02b3,0x3f702d2d01eab63f,0x9b5f5564f54f1e70,0xeb0ab5ab2bd8f92b,0x76c70c7eb0bc0bc0,0xb7bf300eab0c76c,0xf0a0dfabab32b0b0,0x501e73eab5aeab09,0x7558bf72d02d02d5,0xe5d7f52b1e749f0e,0xb5aba21df0e559f1,0xc5eb5bc5bc5eb5a,0xb0c0c556c56c6c55,0xeab350b50b0e50ea,0xf51e7a3f70dbdb01,0xeab2beaf92b1e574,0xdb01e51e76eab58,0x31e51e79bf73e5db,0xb33d21df3c21df0e,0xf1e7cb702d2d01ea,0xbab30b0b399b945,0xc7eb3bc3bc3eb3ab,0x5350e30c76c76c70,0xb19f5b2eabe21df3,0x2d01e7abab0beea,0xb32e7cb730b0b32d,0xb0e0b30b0b3770b0,0xb0bab0bab2b0e0b2,0xc0beb0bbc0bbc0be,0xb0b6c0b6c6c0b0b0,0x2b0e0b50e0b0c0c0,0x1e72c702d2d04eab,0xbceab1e0b99b9d6f,0xb2d02d01e72eab0,0x7c2f7e0b1e72c71e,0xdf4c4c2a0df72f7,0x5523f0c69f1e0c2a,0xdfcb46f67fcb06f,0xc72a0df4c4c2bf2a,0xc72c7cb7558bf1e0,0x4ccb4c552a0df1e0,0xbabf2e0c0e6c4c5b,0xafe2f7734f5bbf5c,0xccbf1e0c0af4c4c0,0xb3a8f78f07f55f0,0xaf4c4c29f0af30b,0xb379bf749f1e0c7,0xc0af4c0af1e0c70b,0xcdbf2e0c4c0b0b34,0xe5b1e2b30b0b30e6,0x33ebf3e7f4e3cb31,0x5b30b0b357f555af,0xb32b3ab4e31e5b2b,0xb3e30b0b32b552ba,0x5b555bbc3eb3bc3e,0x36c30c30c330b0b3,0x1e355cb36c36c30c,0x50b0e50e0b330b0b,0xb89b2b2b9b550e0b,0xe5cb233b3fcb8dbd,0x879f2e0bfbf2e0b1,0x3cb88a0dfdbdb39f,0xb831df2e0b1e5cb3,0x5cb33cbab0e0bab0,0xeb0bbc0beb2e0b1e,0xc0b0c4e0b3e5bc0b,0xc0b6c0b0c0b6c0b0,0x1df4e0b53e0b50b6,0xbab0e0b89f0e0b93,0xbc0beb0b99f0bab0,0xb0b0c0beb0bbc0b,0xc0c0b0b6c0b6c6c,0x2b2b91f0e0b30b0b,0xa0df5c5cba0df82f,0xfcbca0df33c3fcbb,0xba0df1e0b9af5565,0xcb2bba0df5c5c3bf,0xb1e0b2b55d7fcb33,0xb5c55ba0dfcb33c,0xbca0df355bbfcb1e,0xf0e50cf0e50b58e0,0xeb52b5ab5ab0e51c,0x6c550c5eb5bc5bc5,0x50e0b0c0c556c56c,0x3cb38dbdb81e2b35,0xdb2b830b0b31e51e,0xb0b31e51e385bdb,0x33e530b0b31e52e3,0xb50e0b55330b0b3]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 22 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w8,w32,w64,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 22) (nx := stop_x_9) (decHints stop_P 47 [0x6c1ebce0fababb0f,0x2fa1f21f1e6c11f,0xc91f34fc2fb1f61f,0xb63f1e6c1ebc53fb,0xab73fab12fab71fa,0xe6cf3f6c5ebc1e6c,0x1f22fd2f1e6c83f2,0x72fc]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xeec48080d5d5bfbf
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 13]⟩, ⟨.not, [11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 32) (p2 := 50) (p3 := 51) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130099__k13

theorem PEqualNP.Outside.V_meta_130099__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17205017767293861823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17205017767293861823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130099__k13.upper, PEqualNP.Outside.V_meta_130099__k13.lower⟩
