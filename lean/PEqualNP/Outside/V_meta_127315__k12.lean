import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127315__k12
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

def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)

def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)

def w0 : Nat := 0xaaa00000aaa

def w1 : Nat := 0xccc00000ccc

def w2 : Nat := 0x222200002222

def w3 : Nat := 0x330000003300

def w4 : Nat := 0x550000005500

def w5 : Nat := 0xa0aa0000a0aa

def w6 : Nat := 0xaa000000aa00

def w7 : Nat := 0xaaaa0000aaaa

def w8 : Nat := 0xbaba0000baba

def w9 : Nat := 0xbbaa0000bbaa

def w10 : Nat := 0xcccc0000cccc

def w11 : Nat := 0xd0d00000d0d0

def w12 : Nat := 0xdcdc0000dcdc

def w13 : Nat := 0xdd000000dd00

def w14 : Nat := 0xddcc0000ddcc

def w15 : Nat := 0xecec0000ecec

def w16 : Nat := 0xeecc0000eecc

def w17 : Nat := 0xeeee0000eeee

def w18 : Nat := 0xf0f00000f0f0

def w19 : Nat := 0xfaaa0000faaa

def w20 : Nat := 0xfccc0000fccc

def w21 : Nat := 0xff000000ff00

def w22 : Nat := 0xaaa0aa00aaa0aa

def w23 : Nat := 0xaaaaaa00aaaaaa

def w24 : Nat := 0xcc00cc00cc00cc

def w25 : Nat := 0xeeeeee00eeeeee

def w26 : Nat := 0x222022202220222

def w27 : Nat := 0x333000003330000

def w28 : Nat := 0x3330aaa03330aaa

def w29 : Nat := 0x3ff00cc03ff00cc

def w30 : Nat := 0x4440ccc04440ccc

def w31 : Nat := 0x5000f0005000f00

def w32 : Nat := 0x5050a0a05050a0a

def w33 : Nat := 0x555000005550000

def w34 : Nat := 0x5550aaa05550aaa

def w35 : Nat := 0xa0a0a0a0a0a0a0a

def w36 : Nat := 0xa0aaaaa0a0aaaaa

def w37 : Nat := 0xaaa00000aaa0000

def w38 : Nat := 0xaaa0aaa0aaa0aaa

def w39 : Nat := 0xbbb0aaa0bbb0aaa

def w40 : Nat := 0xc0c0c0c0c0c0c0c

def w41 : Nat := 0xccc0ccc0ccc0ccc

def w42 : Nat := 0xddd00000ddd0000

def w43 : Nat := 0xe0eeeee0e0eeeee

def w44 : Nat := 0xeee0ccc0eee0ccc

def w45 : Nat := 0xeee0eee0eee0eee

def w46 : Nat := 0xf000f000f000f00

def w47 : Nat := 0xf005f000f005f00

def w48 : Nat := 0xf00ff000f00ff00

def w49 : Nat := 0xf0a0a0a0f0a0a0a

def w50 : Nat := 0xf0f0a000f0f0a00

def w51 : Nat := 0xf0f0a0a0f0f0a0a

def w52 : Nat := 0xf0f0e000f0f0e00

def w53 : Nat := 0xfff00000fff0000

def w54 : Nat := 0xfff02220fff0222

def w55 : Nat := 0xfff0aaa0fff0aaa

def w56 : Nat := 0xfff0ccc0fff0ccc

def w57 : Nat := 0xfff0eee0fff0eee

def w58 : Nat := 0x1010f0f01010f0f0

def w59 : Nat := 0x1100110011001100

def w60 : Nat := 0x1111000011110000

def w61 : Nat := 0x11ff000011ff0000

def w62 : Nat := 0x2020f0f02020f0f0

def w63 : Nat := 0x2200220022002200

def w64 : Nat := 0x2200ff002200ff00

def w65 : Nat := 0x2222000022220000

def w66 : Nat := 0x2222222222222222

def w67 : Nat := 0x2222f2f22222f2f2

def w68 : Nat := 0x2222ff222222ff22

def w69 : Nat := 0x2a2a2a2a2a2a2a2a

def w70 : Nat := 0x2f220f002f220f00

def w71 : Nat := 0x2fff22222fff2222

def w72 : Nat := 0x3030303030303030

def w73 : Nat := 0x3030baba3030baba

def w74 : Nat := 0x3222322232223222

def w75 : Nat := 0x3232323232323232

def w76 : Nat := 0x3300000033000000

def w77 : Nat := 0x3300330033003300

def w78 : Nat := 0x3300bbaa3300bbaa

def w79 : Nat := 0x3322222233222222

def w80 : Nat := 0x3333000033330000

def w81 : Nat := 0x3333220033332200

def w82 : Nat := 0x3333222233332222

def w83 : Nat := 0x3333300033333000

def w84 : Nat := 0x3333aaaa3333aaaa

def w85 : Nat := 0x33ff00cc33ff00cc

def w86 : Nat := 0x33ff30cc33ff30cc

def w87 : Nat := 0x44444ccc44444ccc

def w88 : Nat := 0x4444554444445544

def w89 : Nat := 0x4444cccc4444cccc

def w90 : Nat := 0x44cc44cc44cc44cc

def w91 : Nat := 0x5000f0005000f000

def w92 : Nat := 0x5050505050505050

def w93 : Nat := 0x5050a0a05050a0a0

def w94 : Nat := 0x5050f0f05050f0f0

def w95 : Nat := 0x5055000050550000

def w96 : Nat := 0x5055a0aa5055a0aa

def w97 : Nat := 0x5444544454445444

def w98 : Nat := 0x54445ccc54445ccc

def w99 : Nat := 0x5444fccc5444fccc

def w100 : Nat := 0x5454444454544444

def w101 : Nat := 0x5500000055000000

def w102 : Nat := 0x5500550055005500

def w103 : Nat := 0x55005f0055005f00

def w104 : Nat := 0x5500ff005500ff00

def w105 : Nat := 0x5555000055550000

def w106 : Nat := 0x5555440055554400

def w107 : Nat := 0x5555444455554444

def w108 : Nat := 0x5555500055555000

def w109 : Nat := 0x5555544455555444

def w110 : Nat := 0x55555ccc55555ccc

def w111 : Nat := 0x5555aa005555aa00

def w112 : Nat := 0x5555aaaa5555aaaa

def w113 : Nat := 0x5555cccc5555cccc

def w114 : Nat := 0x5555eeee5555eeee

def w115 : Nat := 0x55ff000055ff0000

def w116 : Nat := 0x55ff44cc55ff44cc

def w117 : Nat := 0x5f005f005f005f00

def w118 : Nat := 0x5f5f00005f5f0000

def w119 : Nat := 0x5f5f4c4c5f5f4c4c

def w120 : Nat := 0x7373505073735050

def w121 : Nat := 0x7575303075753030

def w122 : Nat := 0x7733550077335500

def w123 : Nat := 0x7755330077553300

def w124 : Nat := 0x8888888888888888

def w125 : Nat := 0x8888aa888888aa88

def w126 : Nat := 0x8888aaaa8888aaaa

def w127 : Nat := 0x88aa88aa88aa88aa

def w128 : Nat := 0x88aaaaaa88aaaaaa

def w129 : Nat := 0x88cc00cc88cc00cc

def w130 : Nat := 0x8a8a8a8a8a8a8a8a

def w131 : Nat := 0xa000aaaaa000aaaa

def w132 : Nat := 0xa0a0a0a0a0a0a0a0

def w133 : Nat := 0xa0a0f0f0a0a0f0f0

def w134 : Nat := 0xa888a888a888a888

def w135 : Nat := 0xa8a88888a8a88888

def w136 : Nat := 0xa8a8a8a8a8a8a8a8

def w137 : Nat := 0xaa000000aa000000

def w138 : Nat := 0xaa00aa00aa00aa00

def w139 : Nat := 0xaa00ff00aa00ff00

def w140 : Nat := 0xaaaa0000aaaa0000

def w141 : Nat := 0xaaaa00aaaaaa00aa

def w142 : Nat := 0xaaaa0a0aaaaa0a0a

def w143 : Nat := 0xaaaa5500aaaa5500

def w144 : Nat := 0xaaaa8888aaaa8888

def w145 : Nat := 0xaaaaa000aaaaa000

def w146 : Nat := 0xaaaaa888aaaaa888

def w147 : Nat := 0xaaaaaaaaaaaaaaaa

def w148 : Nat := 0xaaaafafaaaaafafa

def w149 : Nat := 0xaaaaffaaaaaaffaa

def w150 : Nat := 0xaaff0000aaff0000

def w151 : Nat := 0xaaff88ccaaff88cc

def w152 : Nat := 0xabbb0000abbb0000

def w153 : Nat := 0xabbba000abbba000

def w154 : Nat := 0xaeee0cccaeee0ccc

def w155 : Nat := 0xaf000f00af000f00

def w156 : Nat := 0xaf00af00af00af00

def w157 : Nat := 0xafaa0f00afaa0f00

def w158 : Nat := 0xafaa5f00afaa5f00

def w159 : Nat := 0xafaf0000afaf0000

def w160 : Nat := 0xafaf8c8cafaf8c8c

def w161 : Nat := 0xafffaaaaafffaaaa

def w162 : Nat := 0xb0b0a0a0b0b0a0a0

def w163 : Nat := 0xb0b0b0b0b0b0b0b0

def w164 : Nat := 0xb0bba0aab0bba0aa

def w165 : Nat := 0xb3b3a0a0b3b3a0a0

def w166 : Nat := 0xbaba3030baba3030

def w167 : Nat := 0xbabababababababa

def w168 : Nat := 0xbb33aa00bb33aa00

def w169 : Nat := 0xbbaa3300bbaa3300

def w170 : Nat := 0xbbaaaaaabbaaaaaa

def w171 : Nat := 0xbbaabbaabbaabbaa

def w172 : Nat := 0xbbbbaaaabbbbaaaa

def w173 : Nat := 0xc0c0f0f0c0c0f0f0

def w174 : Nat := 0xcc00cc00cc00cc00

def w175 : Nat := 0xcc00ff00cc00ff00

def w176 : Nat := 0xcccc0000cccc0000

def w177 : Nat := 0xcccc00cccccc00cc

def w178 : Nat := 0xccccc000ccccc000

def w179 : Nat := 0xcccccccccccccccc

def w180 : Nat := 0xccccddccccccddcc

def w181 : Nat := 0xcccceecccccceecc

def w182 : Nat := 0xcccceeeecccceeee

def w183 : Nat := 0xccccfcfcccccfcfc

def w184 : Nat := 0xccccffccccccffcc

def w185 : Nat := 0xcceeeeeecceeeeee

def w186 : Nat := 0xccff0000ccff0000

def w187 : Nat := 0xccff88aaccff88aa

def w188 : Nat := 0xcddd0000cddd0000

def w189 : Nat := 0xceeeccccceeecccc

def w190 : Nat := 0xceeeceeeceeeceee

def w191 : Nat := 0xcf00cf00cf00cf00

def w192 : Nat := 0xcfcf0000cfcf0000

def w193 : Nat := 0xcfcf8a8acfcf8a8a

def w194 : Nat := 0xcfffcccccfffcccc

def w195 : Nat := 0xd0d0d0d0d0d0d0d0

def w196 : Nat := 0xdcdcdcdcdcdcdcdc

def w197 : Nat := 0xdd00dd00dd00dd00

def w198 : Nat := 0xdd00ff00dd00ff00

def w199 : Nat := 0xddccddccddccddcc

def w200 : Nat := 0xddccffccddccffcc

def w201 : Nat := 0xdddd0000dddd0000

def w202 : Nat := 0xddddccccddddcccc

def w203 : Nat := 0xddddd000ddddd000

def w204 : Nat := 0xddff0000ddff0000

def w205 : Nat := 0xddffccccddffcccc

def w206 : Nat := 0xe0e0c0c0e0e0c0c0

def w207 : Nat := 0xe0e0e0e0e0e0e0e0

def w208 : Nat := 0xecececececececec

def w209 : Nat := 0xee00cc00ee00cc00

def w210 : Nat := 0xee00ee00ee00ee00

def w211 : Nat := 0xeecc0000eecc0000

def w212 : Nat := 0xeecccccceecccccc

def w213 : Nat := 0xeecceecceecceecc

def w214 : Nat := 0xeeccffcceeccffcc

def w215 : Nat := 0xeeee0000eeee0000

def w216 : Nat := 0xeeee00eeeeee00ee

def w217 : Nat := 0xeeee0e0eeeee0e0e

def w218 : Nat := 0xeeeecccceeeecccc

def w219 : Nat := 0xeeeeeccceeeeeccc

def w220 : Nat := 0xeeeeeeeeeeeeeeee

def w221 : Nat := 0xeeffcccceeffcccc

def w222 : Nat := 0xefee0f00efee0f00

def w223 : Nat := 0xf000a000f000a000

def w224 : Nat := 0xf000f000f000f000

def w225 : Nat := 0xf000f500f000f500

def w226 : Nat := 0xf000faaaf000faaa

def w227 : Nat := 0xf0a0a0a0f0a0a0a0

def w228 : Nat := 0xf0ccf0ccf0ccf0cc

def w229 : Nat := 0xf0f00000f0f00000

def w230 : Nat := 0xf0f02020f0f02020

def w231 : Nat := 0xf0f05050f0f05050

def w232 : Nat := 0xf0f0a000f0f0a000

def w233 : Nat := 0xf0f0a0a0f0f0a0a0

def w234 : Nat := 0xf0f0c0c0f0f0c0c0

def w235 : Nat := 0xf0f0f0f0f0f0f0f0

def w236 : Nat := 0xf0ffa0aaf0ffa0aa

def w237 : Nat := 0xf0ffe0eef0ffe0ee

def w238 : Nat := 0xf222f000f222f000

def w239 : Nat := 0xf222f222f222f222

def w240 : Nat := 0xf2f22222f2f22222

def w241 : Nat := 0xf2f2f2f2f2f2f2f2

def w242 : Nat := 0xf333f000f333f000

def w243 : Nat := 0xf444fcccf444fccc

def w244 : Nat := 0xf5550000f5550000

def w245 : Nat := 0xf555f000f555f000

def w246 : Nat := 0xf5f5a0a0f5f5a0a0

def w247 : Nat := 0xfa00f000fa00f000

def w248 : Nat := 0xfaaa0000faaa0000

def w249 : Nat := 0xfaaaf000faaaf000

def w250 : Nat := 0xfaaafaaafaaafaaa

def w251 : Nat := 0xfafa5050fafa5050

def w252 : Nat := 0xfafaaaaafafaaaaa

def w253 : Nat := 0xfafaf0f0fafaf0f0

def w254 : Nat := 0xfafafafafafafafa

def w255 : Nat := 0xfc00fc00fc00fc00

def w256 : Nat := 0xfccc0000fccc0000

def w257 : Nat := 0xfcccf000fcccf000

def w258 : Nat := 0xfcccfcccfcccfccc

def w259 : Nat := 0xfcfcccccfcfccccc

def w260 : Nat := 0xfcfcfcfcfcfcfcfc

def w261 : Nat := 0xfddd0000fddd0000

def w262 : Nat := 0xfdddf000fdddf000

def w263 : Nat := 0xfeeeccccfeeecccc

def w264 : Nat := 0xfeeef000feeef000

def w265 : Nat := 0xfeeefcccfeeefccc

def w266 : Nat := 0xfeeefeeefeeefeee

def w267 : Nat := 0xff000000ff000000

def w268 : Nat := 0xff000f00ff000f00

def w269 : Nat := 0xff002200ff002200

def w270 : Nat := 0xff005500ff005500

def w271 : Nat := 0xff00aa00ff00aa00

def w272 : Nat := 0xff00cc00ff00cc00

def w273 : Nat := 0xff00ee00ff00ee00

def w274 : Nat := 0xff00ff00ff00ff00

def w275 : Nat := 0xff222222ff222222

def w276 : Nat := 0xff55aa00ff55aa00

def w277 : Nat := 0xffaa5500ffaa5500

def w278 : Nat := 0xffaaaaaaffaaaaaa

def w279 : Nat := 0xffaaafaaffaaafaa

def w280 : Nat := 0xffaaff00ffaaff00

def w281 : Nat := 0xffccccccffcccccc

def w282 : Nat := 0xffff0000ffff0000

def w283 : Nat := 0xffff0222ffff0222

def w284 : Nat := 0xffff0aaaffff0aaa

def w285 : Nat := 0xffff1100ffff1100

def w286 : Nat := 0xffff2200ffff2200

def w287 : Nat := 0xffff2222ffff2222

def w288 : Nat := 0xffff3030ffff3030

def w289 : Nat := 0xffff3222ffff3222

def w290 : Nat := 0xffff3300ffff3300

def w291 : Nat := 0xffff5050ffff5050

def w292 : Nat := 0xffff5444ffff5444

def w293 : Nat := 0xffff5500ffff5500

def w294 : Nat := 0xffff5f00ffff5f00

def w295 : Nat := 0xffff88aaffff88aa

def w296 : Nat := 0xffff8a8affff8a8a

def w297 : Nat := 0xffffa0a0ffffa0a0

def w298 : Nat := 0xffffaa00ffffaa00

def w299 : Nat := 0xffffaaaaffffaaaa

def w300 : Nat := 0xffffaf00ffffaf00

def w301 : Nat := 0xffffccccffffcccc

def w302 : Nat := 0xffffcf00ffffcf00

def w303 : Nat := 0xffffdd00ffffdd00

def w304 : Nat := 0xffffee00ffffee00

def w305 : Nat := 0xffffeeccffffeecc

def w306 : Nat := 0xffffeeeeffffeeee

def w307 : Nat := 0xfffff000fffff000

def w308 : Nat := 0xfffff222fffff222

def w309 : Nat := 0xfffffaaafffffaaa

def w310 : Nat := 0xfffffcccfffffccc

def w311 : Nat := 0xffffff00ffffff00

def w312 : Nat := 0xffffffff00000000

def n5_T : Nat := 0x7272727272727272
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[1,4,5,6],[0,2,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,16,32,64]
def n5_QM : List Nat := [1,4,8,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 15 4 4 16 0x1111 0xffff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_d2_0 : List (List Nat) := [[w147,w179,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n5_cfg (LevelN_nil true n5_T 1) rfl rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
def n5_x2 := toC16 n5_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len2 : 1 = n5_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 3 :=
  lowSearch n5_B n5_l2 (by decide +kernel)

def n9_T : Nat := 0x1f0a1f0a1f0a1f0a
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,3,8,9,10,11,12],[0,2,4,5,6,7,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,0x100,0x200,0x400,0x800,0x1000]
def n9_QM : List Nat := [1,4,16,32,64,0x80,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d3_0 : List (List Nat) := [[w147,w179,w235,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)

def n27_T : Nat := 0xcacacacacacacaca
def n27_R : List Nat := [0,1,2]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,3,6,7],[0,2,4,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,8,64,0x80]
def n27_QM : List Nat := [1,4,16,32]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 15 4 4 16 0x1111 0xffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d2_0 : List (List Nat) := [[w147,w179,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2_0 : LevelN true n27_T 2 n27_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 1) rfl rfl (by decide +kernel)
def n27_d2 : List (List Nat) := n27_d2_0
theorem n27_l2 : LevelN true n27_T 2 n27_d2 := n27_l2_0
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 1 = n27_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 3 :=
  lowSearch n27_B n27_l2 (by decide +kernel)

def n31_T : Nat := 0xca00ca00ca00ca
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,3,6,7],[0,2,4,5,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,64,0x80]
def n31_QM : List Nat := [1,4,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d3_0 : List (List Nat) := [[w147,w179,w235,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 :=
  lowSearch n31_B n31_l3 (by decide +kernel)

def n36_T : Nat := 0x1818181818181818
def n36_R : List Nat := [0,1,2]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,16]
def n36_QM : List Nat := [1,2,4,32,64,0x80]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 63 2 6 64 65 0xfff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d2_0 : List (List Nat) := [[w124,w220,w235],[w147,w179,w241],[w147,w163,w179],[w147,w208,w235],[w69,w179,w235],[w136,w179,w235],[w75,w147,w235],[w35,w92,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2_0 : LevelN true n36_T 2 n36_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 1) rfl rfl (by decide +kernel)
def n36_d2 : List (List Nat) := n36_d2_0
theorem n36_l2 : LevelN true n36_T 2 n36_d2 := n36_l2_0
def n36_x2 := toC16 n36_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len2 : 8 = n36_d2.length := by decide +kernel
def n36_d3_0 : List (List Nat) := [[w124,w147,w179,w235],[w147,w179,w220,w235],[w66,w147,w179,w235],[w132,w147,w179,w235],[w147,w179,w235,w254],[w35,w147,w179,w235],[w72,w147,w179,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 8) (nx := n36_x2) (hintWords 16 16 [0xf76dc3a100]) n36_cfg n36_l2 n36_len2 rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 7 = n36_d3.length := by decide +kernel
def n36_d4_0 : List (List Nat) := [[w147,w179,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 :=
  levelStep_fast (nl := 7) (nx := n36_x3) (hintWords 16 16 [0x6cbad5439210]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4 : List (List Nat) := n36_d4_0
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := n36_l4_0
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 5 :=
  lowSearch n36_B n36_l4 (by decide +kernel)

def n42_T : Nat := 0x1580158015801580
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n42_B n36_B n36_L (by decide +kernel)
def n42_Z : List SliceD := [(0xcccc,5,[0,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[7,8,10,12],[0,1,2,3,4,5,6,9,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [0x80,0x100,0x400,0x1000]
def n42_QM : List Nat := [1,2,4,8,16,32,64,0x200,0x800,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 13 13 4095 4 12 4096 0x1001001001 0xffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d5_0 : List (List Nat) := [[w147,w179,w235,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x876543210000,0xcba9000000000]) n42_cfg (LevelN_nil true n42_T 4) rfl rfl (by decide +kernel)
def n42_d5 : List (List Nat) := n42_d5_0
theorem n42_l5 : LevelN true n42_T 5 n42_d5 := n42_l5_0
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 1 = n42_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 6 :=
  lowSearch n42_B n42_l5 (by decide +kernel)

def n48_T : Nat := 0xfa70fa70fa70fa70
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
def n48_Z : List SliceD := []
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by simp [n48_Z]
def n48_C : List (Nat × List (Nat × Nat × Nat)) := []
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[4,5,6,9,11,12,13,14,15],[0,1,2,3,7,8,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [16,32,64,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_QM : List Nat := [1,2,4,8,0x80,0x100,0x400]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d3_0 : List (List Nat) := [[w147,w179,w235,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n48_cfg (LevelN_nil true n48_T 2) rfl rfl (by decide +kernel)
def n48_d3 : List (List Nat) := n48_d3_0
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := n48_l3_0
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 1 = n48_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 4 :=
  lowSearch n48_B n48_l3 (by decide +kernel)

def n50_T : Nat := 0x5c5c5c5c5c5c5c5c
def n50_R : List Nat := [0,1,2]
def n50_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
def n50_Z : List SliceD := []
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by simp [n50_Z]
def n50_C : List (Nat × List (Nat × Nat × Nat)) := []
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[2,3,4,6],[0,1,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [4,8,16,64]
def n50_QM : List Nat := [1,2,32,0x80]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 0 0 15 4 4 16 0x1111 0xffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d2_0 : List (List Nat) := [[w147,w179,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l2_0 : LevelN true n50_T 2 n50_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n50_cfg (LevelN_nil true n50_T 1) rfl rfl (by decide +kernel)
def n50_d2 : List (List Nat) := n50_d2_0
theorem n50_l2 : LevelN true n50_T 2 n50_d2 := n50_l2_0
def n50_x2 := toC16 n50_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len2 : 1 = n50_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 3 :=
  lowSearch n50_B n50_l2 (by decide +kernel)

def n54_T : Nat := 0x150c150c150c150c
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n54_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n54_B n50_B n50_L (by decide +kernel)
def n54_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n54_s0
  · exact n54_s1
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[],[1,0,2,1]],[2,3,8,10,12],[0,1,4,5,6,7,9,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [4,8,0x100,0x400,0x1000]
def n54_QM : List Nat := [1,2,16,32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d3_0 : List (List Nat) := [[w40,w147,w179,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_0 : LevelN true n54_T 3 n54_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n54_cfg (LevelN_nil true n54_T 2) rfl rfl (by decide +kernel)
def n54_d3 : List (List Nat) := n54_d3_0
theorem n54_l3 : LevelN true n54_T 3 n54_d3 := n54_l3_0
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 1 = n54_d3.length := by decide +kernel
def n54_d4_0 : List (List Nat) := [[w147,w179,w235,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 1) (nx := n54_x3) (hintWords 4 32 [0x9c]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 1 = n54_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 5 :=
  lowSearch n54_B n54_l4 (by decide +kernel)

def n58_T : Nat := 0x5ac05ac05ac05ac
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n58_B n36_B n36_L (by decide +kernel)
def n58_Z : List SliceD := [(0x3333,5,[0,2,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n58_s0
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[2,3,5,7,8,10],[0,1,4,6,9,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [4,8,32,0x80,0x100,0x400]
def n58_QM : List Nat := [1,2,16,64,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 13 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d5_0 : List (List Nat) := [[w147,w179,w235,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l5_0 : LevelN true n58_T 5 n58_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x876543210000,0xcba900000000]) n58_cfg (LevelN_nil true n58_T 4) rfl rfl (by decide +kernel)
def n58_d5 : List (List Nat) := n58_d5_0
theorem n58_l5 : LevelN true n58_T 5 n58_d5 := n58_l5_0
def n58_x5 := toC16 n58_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len5 : 1 = n58_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 6 :=
  lowSearch n58_B n58_l5 (by decide +kernel)

def n62_T : Nat := 0x1a001a001a001a0
def n62_R : List Nat := [0,1,2,3]
def n62_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n62_B n36_B n36_L (by decide +kernel)
def n62_Z : List SliceD := [(0x3333,5,[0,2,3],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n62_s0
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[5,7,8],[0,1,2,3,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [32,0x80,0x100]
def n62_QM : List Nat := [1,2,4,8,16,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 13 13 8191 3 13 8192 0x4002001 0x7fffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d5_0 : List (List Nat) := [[w147,w179,w235,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_0 : LevelN true n62_T 5 n62_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x87654321000000,0xcba90000000000]) n62_cfg (LevelN_nil true n62_T 4) rfl rfl (by decide +kernel)
def n62_d5 : List (List Nat) := n62_d5_0
theorem n62_l5 : LevelN true n62_T 5 n62_d5 := n62_l5_0
def n62_x5 := toC16 n62_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len5 : 1 = n62_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 6 :=
  lowSearch n62_B n62_l5 (by decide +kernel)

def n64_T : Nat := 0xa0cca0cca0cca0cc
def n64_R : List Nat := [0,1,2,3]
def n64_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s0 : SliceProp true n64_R n64_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n64_B n27_B n27_L (by decide +kernel)
def n64_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n64_s0
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[],[2,3,6,7,13,15],[0,1,4,5,8,9,10,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [4,8,64,0x80,0x2000,0x8000]
def n64_QM : List Nat := [1,2,16,32,0x100,0x200,0x400,0x800,0x1000,0x4000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d3_0 : List (List Nat) := [[w147,w179,w235,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l3_0 : LevelN true n64_T 3 n64_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n64_cfg (LevelN_nil true n64_T 2) rfl rfl (by decide +kernel)
def n64_d3 : List (List Nat) := n64_d3_0
theorem n64_l3 : LevelN true n64_T 3 n64_d3 := n64_l3_0
def n64_x3 := toC16 n64_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len3 : 1 = n64_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 4 :=
  lowSearch n64_B n64_l3 (by decide +kernel)

def n69_T : Nat := 0x155a0cc0155a0cc
def n69_R : List Nat := [0,1,2,3,4]
def n69_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s0 : SliceProp true n69_R n69_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n69_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s1 : SliceProp true n69_R n69_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n69_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s2 : SliceProp true n69_R n69_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n69_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s3 : SliceProp true n69_R n69_T (0xcccccccc,4,[0,2,3,4],true) :=
  mkSlice (w := 2) n69_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s4 : SliceProp true n69_R n69_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n69_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s5 : SliceProp true n69_R n69_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n69_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s6 : SliceProp true n69_R n69_T (0xf000f,3,[0,1,4],false) :=
  mkSlice (w := 0) n69_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s7 : SliceProp true n69_R n69_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n69_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s8 : SliceProp true n69_R n69_T (0xffff,4,[0,1,2,3],false) :=
  mkSlice (w := 0) n69_B n64_B n64_L (by decide +kernel)
def n69_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],true),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xf000f,3,[0,1,4],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false)]
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by
  simp only [n69_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n69_s0
  · exact n69_s1
  · exact n69_s2
  · exact n69_s3
  · exact n69_s4
  · exact n69_s5
  · exact n69_s6
  · exact n69_s7
  · exact n69_s8
def n69_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(0,1,2)]),(2,[(3,1,2)]),(2,[]),(2,[(0,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[(3,0,2)]),(2,[(0,0,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(2,[(3,0,3)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(0,1,3)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(2,[(3,1,3)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(5,[]),(7,[]),(0,[]),(7,[(0,0,3),(1,1,4)]),(5,[(0,0,3),(1,1,4)]),(5,[(0,0,3)]),(4,[]),(7,[(0,0,3)]),(6,[]),(5,[(0,0,3),(2,2,4)]),(8,[]),(7,[(1,0,3)]),(1,[]),(5,[(1,0,3)]),(5,[(2,0,3)]),(7,[(2,0,3)]),(5,[(3,0,3)]),(7,[(3,0,3)]),(7,[(1,0,1)]),(5,[(1,0,1)]),(3,[]),(5,[(1,1,3)]),(7,[(1,0,1),(2,3,4)]),(7,[(1,0,1),(1,1,3)]),(2,[(0,1,2),(2,0,2)]),(2,[(1,2,3),(0,0,4)]),(7,[(1,0,1),(1,3,4)]),(2,[(1,0,3),(0,2,4)]),(2,[(0,0,2),(2,3,4)]),(2,[(0,1,2),(0,0,2)]),(2,[(0,0,2),(0,1,2)]),(7,[(1,0,1),(0,3,4)]),(2,[(0,0,3),(0,1,2)]),(2,[(3,0,3),(0,1,2)]),(2,[(2,0,2),(2,1,4)]),(5,[(1,2,3)]),(5,[(3,2,3)]),(7,[(3,2,3)]),(7,[(0,0,2),(1,1,4)]),(7,[(1,1,2)]),(7,[(1,1,2),(1,2,3)]),(2,[(0,1,2),(1,0,4)]),(2,[(0,1,2),(2,0,4)]),(2,[(0,1,2),(1,3,4)]),(7,[(1,2,3)]),(2,[(0,1,2),(2,3,4)]),(2,[(0,0,3),(2,1,4)]),(2,[(0,2,3),(2,0,4)]),(5,[(2,0,1)]),(7,[(2,0,1),(1,3,4)]),(7,[(2,0,1),(2,3,4)]),(7,[(2,0,1)]),(2,[(0,1,2),(1,0,2)]),(2,[(1,2,3),(3,0,4)]),(2,[(3,0,2),(0,1,2)]),(2,[(0,1,2),(3,0,3)]),(2,[(3,1,2),(3,0,3)]),(5,[(2,0,1),(1,3,4)]),(2,[(2,0,1),(1,3,4)]),(2,[(2,0,2),(1,3,4)]),(2,[(0,1,2),(1,0,3)]),(2,[(1,0,3),(0,1,2)]),(2,[(1,0,3),(3,1,2)]),(2,[(3,1,2),(1,0,3)]),(5,[(2,0,1),(2,3,4)]),(2,[(3,0,3),(3,1,2)]),(2,[(1,0,3),(0,1,4)]),(2,[(1,0,2),(0,1,4)]),(7,[(3,0,2),(1,1,4)]),(2,[(0,2,3),(1,0,4)]),(7,[(0,0,2)]),(5,[(3,0,2)]),(5,[(0,0,2)]),(5,[(3,0,2),(1,3,4)]),(2,[(1,2,3),(3,1,4)]),(7,[(0,0,2),(3,3,4)]),(4,[(0,0,3)]),(5,[(1,2,3),(3,0,4)]),(4,[(3,0,3)]),(7,[(0,0,2),(1,3,4)]),(2,[(1,1,3),(0,0,4)]),(2,[(0,0,1),(1,3,4)]),(2,[(0,0,1),(2,3,4)]),(7,[(0,0,2),(2,3,4)]),(2,[(0,0,1),(3,0,3)]),(5,[(0,0,3),(1,1,3)]),(2,[(3,0,3),(0,0,1)]),(7,[(3,0,3),(0,0,2)]),(7,[(3,0,2)]),(5,[(1,2,3),(0,0,4)]),(7,[(3,0,2),(3,3,4)]),(7,[(1,0,3),(0,2,4)]),(7,[(3,0,2),(1,3,4)]),(2,[(1,1,3),(3,0,4)]),(7,[(3,0,2),(2,3,4)]),(5,[(0,0,3),(2,1,4)]),(2,[(3,0,1),(3,0,3)]),(5,[(0,0,3),(1,2,4)]),(7,[(3,0,2),(3,0,3)]),(5,[(0,0,2),(1,1,4)]),(7,[(1,0,1),(1,0,3)]),(7,[(3,0,3),(1,0,1)]),(7,[(2,0,3),(1,1,4)]),(7,[(3,0,1)]),(5,[(0,0,2),(2,1,4)]),(2,[(0,0,2),(1,3,4)]),(7,[(3,0,1),(1,0,3)]),(7,[(3,0,1),(3,0,3)]),(7,[(1,0,3),(3,0,3)]),(5,[(0,0,2),(2,3,4)]),(5,[(0,0,2),(1,3,4)]),(7,[(3,0,3),(1,0,3)]),(7,[(1,0,3),(3,1,4)]),(7,[(1,0,3),(3,2,4)]),(2,[(0,0,2),(3,0,3)]),(2,[(3,0,3),(0,0,2)]),(5,[(3,0,2),(1,1,4)]),(7,[(2,0,3),(3,0,3)]),(7,[(3,0,3),(2,0,3)]),(5,[(3,0,2),(2,3,4)]),(7,[(0,0,3),(2,1,4)]),(2,[(3,0,2),(3,0,3)]),(7,[(0,0,3),(1,2,4)]),(7,[(0,0,3),(2,2,4)]),(7,[(1,1,3),(2,0,3)]),(7,[(3,1,3),(2,0,3)]),(2,[(2,0,3),(3,0,3)]),(2,[(0,0,3),(1,1,4)]),(2,[(0,0,3),(1,2,4)]),(2,[(0,0,3),(2,2,4)]),(2,[(1,0,3),(3,0,3)]),(8,[(0,0,2)]),(7,[(3,1,2)]),(5,[(3,1,2)]),(7,[(1,1,3)]),(2,[(3,0,3),(2,0,3)]),(7,[(3,1,3)]),(7,[(3,1,3),(0,0,3)]),(5,[(1,1,2)]),(7,[(1,2,3),(0,0,4)]),(7,[(2,1,2)]),(7,[(1,2,3),(3,0,4)]),(7,[(2,2,3)]),(5,[(2,2,3),(1,1,4)]),(5,[(2,2,3)]),(7,[(2,0,3),(1,0,3)]),(2,[(3,0,3),(1,0,3)]),(2,[(1,0,3),(3,1,4)]),(5,[(3,1,2),(1,3,4)]),(5,[(3,1,2),(2,3,4)]),(5,[(3,1,3)]),(7,[(0,2,3),(1,0,4)]),(5,[(0,2,3),(1,0,4)]),(5,[(0,2,3),(2,0,4)]),(5,[(0,2,3)]),(2,[(2,0,3),(0,1,2)]),(7,[(2,0,3),(1,1,3)]),(5,[(2,0,3),(1,1,3)]),(7,[(2,0,3),(3,1,3)]),(7,[(0,2,3),(2,0,4)]),(5,[(3,0,3),(1,1,4)]),(7,[(3,0,3),(1,1,4)]),(5,[(3,0,1)]),(5,[(0,0,1)]),(5,[(0,1,2)]),(5,[(2,1,3)]),(7,[(3,1,2),(1,3,4)]),(5,[(0,1,3)]),(7,[(3,1,2),(2,3,4)]),(7,[(0,0,1)]),(7,[(3,1,3),(1,0,4)]),(7,[(3,1,3),(2,0,4)]),(7,[(2,1,3)]),(7,[(0,1,3)]),(7,[(1,1,3),(3,0,4)]),(7,[(3,1,3),(1,1,3)]),(5,[(1,1,3),(1,2,3)]),(2,[(3,2,3),(2,1,4)]),(5,[(1,1,3),(3,2,4)]),(7,[(0,2,3),(1,1,4)]),(2,[(0,1,2),(3,2,3)]),(2,[(0,2,3),(0,1,2)]),(2,[(0,1,2),(0,2,3)]),(2,[(0,1,2),(1,2,3)]),(2,[(0,1,2),(2,2,3)]),(2,[(2,2,3),(0,1,2)]),(2,[(1,2,3),(0,1,4)]),(7,[(2,2,3),(1,1,4)]),(5,[(1,0,2)]),(7,[(1,0,2)]),(5,[(2,0,2)]),(7,[(2,0,2)]),(7,[(1,1,2),(0,0,2)]),(7,[(1,1,2),(2,2,3)]),(5,[(1,1,2),(3,3,4)]),(7,[(1,2,3),(3,0,2)]),(5,[(1,2,3),(1,1,4)]),(7,[(1,2,3),(3,1,2)]),(7,[(3,2,3),(0,0,2)]),(7,[(1,0,2),(0,0,2)]),(7,[(1,0,2),(1,2,3)]),(7,[(2,0,2),(1,1,2)]),(7,[(2,0,2),(3,2,3)]),(2,[(0,1,2),(3,0,4)]),(5,[(1,1,2),(1,2,3)]),(2,[(0,1,2),(0,3,4)]),(2,[(0,1,2),(3,3,4)]),(5,[(1,1,2),(3,0,2)]),(7,[(1,2,3),(1,1,2)]),(5,[(1,2,3),(1,1,2)]),(4,[(0,1,2)]),(5,[(2,1,2)]),(7,[(3,2,3),(2,2,3)]),(7,[(3,2,3),(1,2,3)]),(7,[(0,2,3)]),(5,[(1,1,3),(0,0,3)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(5,[(0,2,3),(1,1,4)]),(5,[(2,2,3),(2,1,4)])]
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[[]],[2,3,6,7,13,15,16,18,20,22,24],[0,1,4,5,8,9,10,11,12,14,17,19,21,23,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [4,8,64,0x80,0x2000,0x8000,0x10000,0x40000,0x100000,0x400000,0x1000000]
def n69_QM : List Nat := [1,2,16,32,0x100,0x200,0x400,0x800,0x1000,0x4000,0x20000,0x80000,0x200000,0x800000,0x4000000,0x10000000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 245 245 65535 11 16 65536 0x10001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d1_0 : List (List Nat) := [[w29,w145],[w110,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l1_0 : LevelN true n69_T 1 n69_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n69_cfg (LevelN_nil true n69_T 0) rfl rfl (by decide +kernel)
def n69_d1 : List (List Nat) := n69_d1_0
theorem n69_l1 : LevelN true n69_T 1 n69_d1 := n69_l1_0
def n69_x1 := toC16 n69_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len1 : 2 = n69_d1.length := by decide +kernel
def n69_d2_0 : List (List Nat) := [[w85,w147,w249],[w24,w28,w147],[w145,w255,w301],[w85,w145,w224],[w56,w145,w174],[w29,w147,w307],[w24,w27,w145],[w110,w260,w274],[w145,w255,w310],[w1,w108,w255],[w110,w258,w274],[w24,w108,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l2_0 : LevelN true n69_T 2 n69_d2_0 :=
  levelStep_fast (nl := 2) (nx := n69_x1) (hintWords 256 8 [0xf5f6f6f5f5f5f5f5,0xf6f6]) n69_cfg n69_l1 n69_len1 rfl (by decide +kernel)
def n69_d2_1 : List (List Nat) := [[w145,w174,w194],[w108,w176,w228],[w110,w174,w224],[w86,w145,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l2_1 : LevelN true n69_T 2 n69_d2_1 :=
  levelStep_fast (nl := 2) (nx := n69_x1) (hintWords 256 8 [0xf5f6f5]) n69_cfg n69_l1 n69_len1 rfl (by decide +kernel)
def n69_d2 : List (List Nat) := (n69_d2_0 ++ n69_d2_1)
theorem n69_l2 : LevelN true n69_T 2 n69_d2 := (LevelN_append n69_l2_0 n69_l2_1)
def n69_x2 := toC16 n69_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len2 : 16 = n69_d2.length := by decide +kernel
def n69_d3_0 : List (List Nat) := [[w24,w147,w264,w282],[w24,w45,w53,w147],[w147,w258,w274,w308],[w41,w54,w147,w274],[w147,w258,w262,w274],[w147,w265,w274,w307],[w34,w147,w179,w274],[w55,w89,w147,w274],[w96,w179,w274,w282],[w113,w179,w233,w274],[w158,w179,w274,w282],[w147,w174,w249,w301]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l3_0 : LevelN true n69_T 3 n69_d3_0 :=
  levelStep_fast (nl := 16) (nx := n69_x2) (hintWords 256 8 [0xf5]) n69_cfg n69_l2 n69_len2 rfl (by decide +kernel)
def n69_d3_1 : List (List Nat) := [[w24,w80,w147,w249],[w108,w179,w249,w274],[w103,w179,w249,w282],[w145,w265,w274,w282],[w33,w145,w179,w274],[w99,w147,w274,w307],[w89,w108,w224,w274],[w10,w55,w147,w174],[w28,w147,w179,w274],[w24,w55,w147,w176],[w105,w145,w258,w274],[w145,w260,w274,w301]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l3_1 : LevelN true n69_T 3 n69_d3_1 :=
  levelStep_fast (nl := 16) (nx := n69_x2) (hintWords 256 8 [0xf7f6f6f5]) n69_cfg n69_l2 n69_len2 rfl (by decide +kernel)
def n69_d3_2 : List (List Nat) := [[w145,w258,w274,w301],[w145,w174,w224,w301],[w56,w145,w179,w274],[w56,w147,w174,w307],[w24,w39,w147,w282],[w24,w53,w147,w242],[w27,w145,w179,w274],[w24,w27,w147,w307],[w80,w145,w258,w274],[w24,w80,w145,w224],[w87,w108,w235,w274],[w110,w179,w235,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l3_2 : LevelN true n69_T 3 n69_d3_2 :=
  levelStep_fast (nl := 16) (nx := n69_x2) (hintWords 256 8 [0xfbf9faf9f9f8f7f7,0xfcfbf8fbfa]) n69_cfg n69_l2 n69_len2 rfl (by decide +kernel)
def n69_d3_3 : List (List Nat) := [[w145,w260,w274,w310],[w1,w108,w260,w274],[w38,w258,w274,w292],[w24,w147,w152,w224],[w147,w153,w179,w274],[w24,w145,w258,w282],[w24,w145,w258,w307],[w145,w258,w274,w310],[w83,w145,w258,w274],[w24,w108,w258,w307],[w1,w108,w258,w274],[w108,w179,w257,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l3_3 : LevelN true n69_T 3 n69_d3_3 :=
  levelStep_fast (nl := 16) (nx := n69_x2) (hintWords 512 7 [0x3fdf6fb7f3f1fafc,0x1007f3fe00fd]) n69_cfg n69_l2 n69_len2 rfl (by decide +kernel)
def n69_d3_4 : List (List Nat) := [[w146,w258,w274,w307],[w109,w258,w274,w307],[w147,w153,w258,w274],[w98,w145,w274,w282],[w145,w258,w280,w282],[w103,w145,w258,w282],[w145,w255,w258,w282],[w27,w145,w258,w274],[w20,w147,w255,w307],[w98,w147,w274,w307],[w108,w145,w258,w274],[w145,w265,w274,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l3_4 : LevelN true n69_T 3 n69_d3_4 :=
  levelStep_fast (nl := 16) (nx := n69_x2) (hintWords 256 8 [0xfbfd]) n69_cfg n69_l2 n69_len2 rfl (by decide +kernel)
def n69_d3_5 : List (List Nat) := [[w98,w145,w274,w307],[w145,w255,w258,w307],[w108,w255,w258,w307],[w108,w257,w258,w274],[w53,w145,w219,w274],[w145,w243,w274,w282],[w53,w87,w145,w274],[w53,w103,w145,w179],[w53,w145,w174,w179],[w145,w179,w194,w274],[w53,w145,w179,w280],[w24,w53,w145,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l3_5 : LevelN true n69_T 3 n69_d3_5 :=
  levelStep_fast (nl := 16) (nx := n69_x2) (hintWords 512 7 [0x1f70180c01fcfd]) n69_cfg n69_l2 n69_len2 rfl (by decide +kernel)
def n69_d3_6 : List (List Nat) := [[w10,w108,w174,w224],[w24,w108,w176,w224],[w147,w174,w194,w307],[w87,w108,w224,w274],[w145,w243,w274,w307],[w145,w174,w224,w310],[w110,w179,w224,w274],[w24,w83,w145,w224],[w1,w108,w174,w224],[w24,w108,w178,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l3_6 : LevelN true n69_T 3 n69_d3_6 :=
  levelStep_fast (nl := 16) (nx := n69_x2) (hintWords 512 7 [0x411fb037d4060102,0x3fa06fb8240dfef9,0x100]) n69_cfg n69_l2 n69_len2 rfl (by decide +kernel)
def n69_d3 : List (List Nat) := ((n69_d3_0 ++ (n69_d3_1 ++ n69_d3_2)) ++ ((n69_d3_3 ++ n69_d3_4) ++ (n69_d3_5 ++ n69_d3_6)))
theorem n69_l3 : LevelN true n69_T 3 n69_d3 := (LevelN_append (LevelN_append n69_l3_0 (LevelN_append n69_l3_1 n69_l3_2)) (LevelN_append (LevelN_append n69_l3_3 n69_l3_4) (LevelN_append n69_l3_5 n69_l3_6)))
def n69_x3 := toC16 n69_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len3 : 82 = n69_d3.length := by decide +kernel
def n69_d4_0 : List (List Nat) := [[w147,w220,w224,w274,w287],[w46,w147,w220,w274,w287],[w147,w210,w224,w282,w301],[w106,w179,w235,w274,w304],[w52,w147,w179,w274,w304],[w147,w179,w264,w274,w282],[w147,w179,w222,w274,w282],[w57,w147,w179,w274,w282],[w147,w179,w237,w274,w282],[w45,w147,w258,w274,w282],[w147,w220,w258,w274,w307],[w147,w179,w266,w274,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_0 : LevelN true n69_T 4 n69_d4_0 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 256 8 [0x3c41f52f]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_1 : List (List Nat) := [[w45,w53,w147,w179,w274],[w147,w179,w197,w224,w287],[w147,w179,w197,w201,w224],[w147,w179,w238,w274,w282],[w70,w147,w179,w274,w282],[w147,w179,w235,w274,w308],[w54,w147,w179,w235,w274],[w147,w224,w258,w274,w287],[w147,w179,w224,w274,w308],[w54,w147,w179,w224,w274],[w147,w179,w201,w233,w274],[w147,w179,w235,w262,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_1 : LevelN true n69_T 4 n69_d4_1 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 256 8 [0xf8f7f7f6]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_2 : List (List Nat) := [[w147,w201,w224,w258,w274],[w147,w179,w224,w262,w274],[w42,w147,w179,w224,w274],[w147,w179,w203,w235,w274],[w71,w147,w179,w235,w274],[w147,w239,w258,w274,w282],[w147,w179,w239,w274,w307],[w147,w179,w224,w274,w283],[w147,w179,w224,w261,w274],[w66,w147,w258,w274,w307],[w147,w179,w203,w224,w274],[w71,w147,w179,w224,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_2 : LevelN true n69_T 4 n69_d4_2 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 256 8 [0xf7411ff7f9f9]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_3 : List (List Nat) := [[w105,w179,w235,w274,w294],[w105,w179,w235,w274,w300],[w179,w235,w251,w280,w282],[w92,w218,w235,w280,w282],[w105,w213,w235,w274,w298],[w50,w147,w213,w274,w298],[w90,w105,w235,w274,w298],[w50,w90,w147,w274,w298],[w111,w179,w235,w274,w282],[w105,w179,w232,w274,w298],[w50,w105,w179,w274,w298],[w107,w179,w235,w274,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_3 : LevelN true n69_T 4 n69_d4_3 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 2 64 []) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_4 : List (List Nat) := [[w143,w179,w235,w274,w282],[w143,w179,w235,w274,w293],[w218,w235,w274,w277,w282],[w89,w235,w274,w277,w282],[w179,w253,w274,w277,w282],[w94,w179,w274,w277,w282],[w104,w179,w235,w277,w282],[w7,w179,w249,w274,w282],[w7,w157,w179,w274,w282],[w113,w147,w218,w235,w274],[w147,w218,w247,w274,w282],[w91,w147,w218,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_4 : LevelN true n69_T 4 n69_d4_4 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 2 64 []) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_5 : List (List Nat) := [[w147,w155,w218,w274,w282],[w104,w147,w218,w224,w282],[w46,w104,w147,w218,w282],[w91,w104,w147,w218,w282],[w31,w104,w147,w218,w282],[w147,w218,w249,w274,w282],[w147,w157,w218,w274,w282],[w147,w218,w233,w274,w282],[w147,w209,w218,w224,w282],[w44,w147,w235,w274,w282],[w147,w218,w235,w274,w307],[w147,w224,w265,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_5 : LevelN true n69_T 4 n69_d4_5 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 256 8 [0xfa]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_6 : List (List Nat) := [[w44,w147,w224,w274,w282],[w147,w218,w224,w274,w307],[w53,w147,w218,w224,w274],[w89,w147,w247,w274,w282],[w89,w91,w147,w274,w282],[w89,w147,w155,w274,w282],[w89,w104,w147,w224,w282],[w46,w89,w104,w147,w282],[w89,w91,w104,w147,w282],[w31,w89,w104,w147,w282],[w89,w147,w249,w274,w282],[w89,w147,w157,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_6 : LevelN true n69_T 4 n69_d4_6 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 256 8 [0xfa]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_7 : List (List Nat) := [[w113,w147,w179,w253,w274],[w94,w147,w179,w280,w301],[w94,w113,w147,w179,w274],[w104,w147,w179,w249,w282],[w104,w147,w157,w179,w282],[w104,w113,w147,w179,w235],[w91,w129,w147,w179,w282],[w105,w147,w179,w249,w274],[w105,w147,w157,w179,w274],[w93,w112,w147,w179,w274],[w32,w112,w147,w179,w274],[w112,w147,w179,w224,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_7 : LevelN true n69_T 4 n69_d4_7 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 256 8 [0xfb]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_8 : List (List Nat) := [[w46,w112,w147,w179,w274],[w147,w179,w249,w274,w299],[w55,w140,w147,w179,w274],[w147,w157,w179,w274,w299],[w112,w179,w233,w274,w282],[w51,w112,w179,w274,w282],[w93,w112,w179,w274,w282],[w32,w112,w179,w274,w282],[w112,w179,w224,w274,w282],[w46,w112,w179,w274,w282],[w140,w179,w233,w274,w301],[w179,w249,w274,w282,w299]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_8 : LevelN true n69_T 4 n69_d4_8 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 256 8 [0x65fefd8afcfbfb]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_9 : List (List Nat) := [[w157,w179,w274,w282,w299],[w140,w179,w236,w274,w282],[w47,w140,w179,w274,w282],[w147,w169,w235,w274,w301],[w147,w179,w249,w274,w301],[w147,w157,w179,w274,w301],[w80,w147,w179,w249,w274],[w80,w147,w157,w179,w274],[w99,w147,w235,w274,w282],[w147,w249,w258,w274,w282],[w41,w147,w249,w274,w282],[w147,w179,w249,w274,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_9 : LevelN true n69_T 4 n69_d4_9 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x40600747f9d1fafd,0x7d4088865]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_10 : List (List Nat) := [[w53,w147,w179,w249,w274],[w145,w179,w249,w274,w282],[w147,w249,w265,w274,w282],[w30,w147,w249,w274,w282],[w147,w174,w179,w249,w282],[w33,w147,w179,w249,w274],[w147,w189,w224,w274,w282],[w99,w147,w224,w274,w282],[w140,w147,w258,w274,w307],[w147,w154,w224,w274,w282],[w108,w140,w179,w224,w274],[w5,w157,w179,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_10 : LevelN true n69_T 4 n69_d4_10 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x401f50482c120665,0x40a0e21833ea0d05,0xa6]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_11 : List (List Nat) := [[w91,w147,w157,w179,w282],[w7,w55,w147,w179,w274],[w105,w179,w236,w274,w282],[w10,w105,w179,w233,w274],[w47,w105,w179,w274,w282],[w105,w179,w233,w274,w311],[w144,w179,w233,w274,w282],[w38,w258,w274,w282,w299],[w147,w258,w274,w299,w307],[w55,w147,w258,w274,w282],[w41,w55,w147,w274,w282],[w55,w147,w179,w274,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_11 : LevelN true n69_T 4 n69_d4_11 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 256 8 [0x1f67fe]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_12 : List (List Nat) := [[w53,w55,w147,w179,w274],[w0,w55,w147,w179,w274],[w55,w147,w174,w179,w282],[w55,w147,w176,w179,w274],[w10,w55,w147,w179,w274],[w95,w179,w236,w274,w282],[w78,w147,w235,w274,w301],[w7,w171,w235,w274,w301],[w7,w114,w179,w235,w274],[w7,w107,w179,w224,w274],[w7,w46,w107,w179,w274],[w147,w179,w226,w274,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_12 : LevelN true n69_T 4 n69_d4_12 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x8442a1308]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_13 : List (List Nat) := [[w0,w147,w258,w274,w282],[w0,w53,w147,w179,w274],[w7,w179,w250,w274,w307],[w7,w38,w258,w274,w282],[w7,w38,w53,w179,w274],[w7,w147,w258,w274,w307],[w147,w245,w258,w274,w282],[w53,w147,w179,w245,w274],[w33,w147,w179,w274,w307],[w105,w147,w258,w274,w307],[w105,w145,w179,w224,w274],[w147,w175,w224,w282,w301]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_13 : LevelN true n69_T 4 n69_d4_13 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x42e0b0b82910ca65,0]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_14 : List (List Nat) := [[w145,w179,w235,w274,w301],[w147,w258,w274,w301,w307],[w56,w147,w258,w274,w282],[w145,w179,w224,w274,w301],[w56,w147,w179,w274,w307],[w146,w179,w224,w274,w282],[w109,w179,w224,w274,w282],[w39,w147,w179,w274,w282],[w147,w164,w179,w274,w282],[w80,w145,w179,w235,w274],[w147,w242,w258,w274,w282],[w53,w147,w179,w242,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_14 : LevelN true n69_T 4 n69_d4_14 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x43a1a46209121b0c,0x2244488c421f0f]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_15 : List (List Nat) := [[w27,w147,w179,w274,w307],[w80,w147,w258,w274,w307],[w80,w145,w179,w224,w274],[w147,w235,w258,w274,w292],[w147,w152,w235,w258,w274],[w108,w176,w179,w235,w274],[w10,w108,w179,w235,w274],[w147,w219,w235,w274,w307],[w108,w145,w179,w235,w274],[w145,w219,w235,w274,w307],[w87,w145,w235,w274,w307],[w145,w179,w235,w274,w310]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_15 : LevelN true n69_T 4 n69_d4_15 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x456271520c52263c,0x1198c45e2f16]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_16 : List (List Nat) := [[w83,w145,w179,w235,w274],[w108,w178,w179,w235,w274],[w1,w108,w179,w235,w274],[w146,w179,w235,w274,w307],[w109,w179,w235,w274,w307],[w147,w179,w224,w274,w289],[w147,w179,w188,w224,w274],[w74,w147,w179,w274,w307],[w145,w179,w250,w274,w282],[w145,w179,w250,w274,w307],[w108,w179,w250,w274,w307],[w147,w224,w263,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_16 : LevelN true n69_T 4 n69_d4_16 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x10282c163518]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_17 : List (List Nat) := [[w147,w258,w274,w282,w284],[w53,w147,w179,w274,w284],[w38,w134,w258,w274,w282],[w38,w97,w258,w274,w282],[w38,w147,w255,w258,w282],[w38,w161,w179,w274,w282],[w38,w53,w161,w179,w274],[w38,w53,w131,w179,w274],[w38,w53,w147,w174,w179],[w147,w179,w224,w274,w292],[w147,w152,w179,w224,w274],[w97,w147,w179,w274,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_17 : LevelN true n69_T 4 n69_d4_17 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x23a1f8e19ccf1b]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_18 : List (List Nat) := [[w145,w179,w258,w274,w282],[w145,w179,w258,w274,w307],[w108,w179,w258,w274,w307],[w147,w258,w274,w307,w310],[w83,w147,w258,w274,w307],[w134,w147,w258,w274,w307],[w147,w258,w266,w274,w307],[w147,w224,w258,w274,w283],[w147,w224,w258,w261,w274],[w26,w147,w258,w274,w307],[w147,w224,w258,w274,w292],[w147,w152,w224,w258,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_18 : LevelN true n69_T 4 n69_d4_18 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x4823f13394561b1e,0x490cd239144ce521,0x10482e52249a4b20,0x39482f97b905cb21,0x238442246df2f7]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_19 : List (List Nat) := [[w97,w147,w258,w274,w307],[w145,w147,w258,w274,w282],[w145,w258,w274,w282,w307],[w145,w258,w274,w282],[w108,w258,w274,w282,w307],[w147,w255,w258,w282,w307],[w147,w256,w258,w274,w307],[w20,w147,w258,w274,w307],[w27,w147,w258,w274,w307],[w145,w147,w258,w274,w307],[w145,w258,w274,w307],[w147,w258,w274,w307,w309]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_19 : LevelN true n69_T 4 n69_d4_19 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x4a2090b0fba24e44,0x4823d2b859965529,0x4b4012d224accb2c,0x4be5cfa8a4b1ca41,0x4823f3233cbe6330,0xcf2c]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_20 : List (List Nat) := [[w0,w147,w258,w274,w307],[w108,w147,w258,w274,w307],[w108,w258,w274,w307],[w147,w255,w258,w307],[w147,w257,w258,w274,w307],[w147,w224,w255,w282,w310],[w20,w147,w224,w255,w282],[w146,w224,w258,w274,w282],[w109,w224,w258,w274,w282],[w147,w219,w224,w274,w282],[w53,w145,w147,w179,w274],[w53,w145,w179,w274,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_20 : LevelN true n69_T 4 n69_d4_20 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x4d2453332cbe5e65,0x1108844224ce6523,0x4b40046231108934,0x8287e4d25]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_21 : List (List Nat) := [[w53,w145,w179,w274,w282],[w145,w219,w224,w274,w282],[w87,w145,w224,w274,w282],[w103,w145,w179,w224,w282],[w145,w174,w179,w224,w282],[w53,w145,w179,w274],[w53,w108,w179,w274,w307],[w108,w174,w179,w224,w282],[w108,w176,w179,w224,w274],[w10,w108,w179,w224,w274],[w147,w161,w179,w274,w307],[w147,w179,w194,w274,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_21 : LevelN true n69_T 4 n69_d4_21 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x4e255039bcda6b04,0x44e750532ce61c72,0x19679399c4ee6f35,0x4fe741f9ecfa493d]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_22 : List (List Nat) := [[w53,w147,w174,w179,w307],[w147,w219,w224,w274,w307],[w108,w145,w179,w224,w274],[w145,w219,w224,w274,w307],[w87,w145,w224,w274,w307],[w145,w179,w249,w274,w307],[w103,w145,w179,w224,w307],[w145,w174,w179,w224,w307],[w145,w179,w224,w274,w310],[w83,w145,w179,w224,w274],[w33,w108,w179,w274,w307],[w108,w174,w179,w224,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_22 : LevelN true n69_T 4 n69_d4_22 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x29a054082bea733f,0x40a6f40a0cd6612f,0x50e7342394e20b30,0x40a892189c3e8520,0x514cd05]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_23 : List (List Nat) := [[w108,w178,w179,w224,w274],[w1,w108,w179,w224,w274],[w146,w179,w224,w274,w307],[w109,w179,w224,w274,w307],[w53,w147,w189,w224,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_23 : LevelN true n69_T 4 n69_d4_23 :=
  levelStep_fast (nl := 82) (nx := n69_x3) (hintWords 512 7 [0x49a4b4591d0e8d24]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4 : List (List Nat) := ((((n69_d4_0 ++ (n69_d4_1 ++ n69_d4_2)) ++ (n69_d4_3 ++ (n69_d4_4 ++ n69_d4_5))) ++ ((n69_d4_6 ++ (n69_d4_7 ++ n69_d4_8)) ++ (n69_d4_9 ++ (n69_d4_10 ++ n69_d4_11)))) ++ (((n69_d4_12 ++ (n69_d4_13 ++ n69_d4_14)) ++ (n69_d4_15 ++ (n69_d4_16 ++ n69_d4_17))) ++ ((n69_d4_18 ++ (n69_d4_19 ++ n69_d4_20)) ++ (n69_d4_21 ++ (n69_d4_22 ++ n69_d4_23)))))
theorem n69_l4 : LevelN true n69_T 4 n69_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n69_l4_0 (LevelN_append n69_l4_1 n69_l4_2)) (LevelN_append n69_l4_3 (LevelN_append n69_l4_4 n69_l4_5))) (LevelN_append (LevelN_append n69_l4_6 (LevelN_append n69_l4_7 n69_l4_8)) (LevelN_append n69_l4_9 (LevelN_append n69_l4_10 n69_l4_11)))) (LevelN_append (LevelN_append (LevelN_append n69_l4_12 (LevelN_append n69_l4_13 n69_l4_14)) (LevelN_append n69_l4_15 (LevelN_append n69_l4_16 n69_l4_17))) (LevelN_append (LevelN_append n69_l4_18 (LevelN_append n69_l4_19 n69_l4_20)) (LevelN_append n69_l4_21 (LevelN_append n69_l4_22 n69_l4_23)))))
def n69_x4 := toC16 n69_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len4 : 281 = n69_d4.length := by decide +kernel
def n69_d5_0 : List (List Nat) := [[w147,w218,w235,w274,w282],[w104,w147,w179,w235,w282],[w147,w220,w235,w274,w282,w287],[w147,w220,w235,w274,w287],[w66,w147,w220,w224,w274,w282],[w46,w66,w147,w220,w274,w282],[w147,w179,w220,w235,w274,w298],[w115,w147,w179,w220,w235,w274],[w94,w147,w179,w220,w274,w282],[w104,w147,w179,w220,w235,w282],[w140,w147,w220,w235,w274,w301],[w7,w147,w220,w235,w274,w301]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_0 : LevelN true n69_T 5 n69_d5_0 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 256 8 [0xf6f50c0c22211d1c,0xb0e0df601f52b00]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_1 : List (List Nat) := [[w147,w210,w235,w274,w282,w301],[w147,w220,w224,w274,w282,w301],[w46,w147,w220,w274,w282,w301],[w147,w179,w220,w235,w274,w304],[w61,w147,w179,w220,w235,w274],[w147,w179,w210,w220,w224,w282],[w147,w179,w235,w274,w282,w304],[w147,w179,w235,w274,w304],[w61,w147,w179,w235,w274],[w147,w179,w210,w224,w282],[w147,w179,w235,w274,w282,w285],[w58,w147,w179,w220,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_1 : LevelN true n69_T 5 n69_d5_1 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 256 8 [0x1d2b1cf72bf72f23,0x333433191f323100,0x233321f9213333f8,0x2b002f2f352f35,0x21191937f7372136,0x212121]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_2 : List (List Nat) := [[w147,w179,w215,w224,w274,w282],[w46,w147,w179,w215,w274,w282],[w147,w179,w224,w274,w282,w306],[w46,w147,w179,w274,w282,w306],[w147,w179,w235,w273,w282],[w17,w147,w179,w224,w274,w282],[w17,w46,w147,w179,w274,w282],[w60,w147,w179,w224,w274,w282],[w46,w60,w147,w179,w274,w282],[w45,w147,w179,w235,w274,w282],[w147,w179,w220,w235,w274,w307],[w53,w147,w179,w220,w235,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_2 : LevelN true n69_T 5 n69_d5_2 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 256 8 [0x1a1d19fb1ffa391c,0x21fd191a21fc1f21,0x3a211a332121211a,0x3e213d1f1f3c3b02]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_3 : List (List Nat) := [[w147,w220,w224,w258,w274,w282],[w147,w179,w224,w266,w274,w282],[w45,w147,w179,w224,w274,w282],[w147,w179,w220,w224,w274,w307],[w53,w147,w179,w220,w224,w274],[w43,w147,w179,w235,w274,w282],[w147,w179,w217,w235,w274,w282],[w23,w179,w220,w235,w274,w282],[w25,w147,w179,w235,w274,w282],[w147,w179,w216,w235,w274,w282],[w147,w179,w195,w235,w274,w287],[w147,w179,w195,w201,w235,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_3 : LevelN true n69_T 5 n69_d5_3 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x1fe40108fdfc1f,0xc43200188660042,0x7e00447fc0486fe,0xf843010f9188a21,0x3e19011208e02]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_4 : List (List Nat) := [[w147,w179,w235,w274,w282,w286],[w147,w179,w235,w274,w286],[w147,w179,w204,w235,w274],[w147,w179,w197,w235,w274,w287],[w147,w179,w197,w201,w235,w274],[w66,w147,w179,w197,w224,w282],[w147,w179,w235,w274,w282,w303],[w147,w179,w197,w224,w282],[w147,w179,w198,w235,w282],[w65,w147,w179,w224,w274,w282],[w46,w65,w147,w179,w274,w282],[w147,w179,w201,w235,w274,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_4 : LevelN true n69_T 5 n69_d5_4 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x13607022592c944a,0x13c42000013a0702,0x704221108843219,0x660a50108683f04,0x28884341d]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_5 : List (List Nat) := [[w66,w147,w179,w224,w274,w287],[w46,w66,w147,w179,w274,w287],[w105,w147,w179,w235,w274,w287],[w147,w179,w224,w274,w282,w287],[w46,w147,w179,w274,w282,w287],[w147,w179,w229,w235,w274,w287],[w18,w147,w179,w235,w274,w287],[w147,w179,w235,w267,w274,w287],[w21,w147,w179,w235,w274,w287],[w92,w147,w179,w235,w274,w287],[w102,w147,w179,w235,w274,w287],[w147,w179,w224,w235,w274,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_5 : LevelN true n69_T 5 n69_d5_5 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0xb4a2f62840894f5,0xb4a80c1686ca60c,0x2941e0c0c]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_6 : List (List Nat) := [[w147,w179,w224,w274,w287],[w46,w147,w179,w274,w287],[w147,w179,w230,w235,w274,w287],[w11,w147,w179,w235,w274,w287],[w147,w179,w235,w269,w274,w287],[w13,w147,w179,w235,w274,w287],[w2,w147,w179,w224,w274,w282],[w2,w46,w147,w179,w274,w282],[w66,w147,w179,w201,w224,w274],[w46,w66,w147,w179,w201,w274],[w147,w179,w201,w235,w274,w299],[w147,w179,w201,w224,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_6 : LevelN true n69_T 5 n69_d5_6 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x148aa552b420aaf5,0x161ec562942a1257,0x154421a060b4182d,0x16616588192caa58]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_7 : List (List Nat) := [[w46,w147,w179,w201,w274,w282],[w18,w147,w179,w201,w235,w274],[w21,w147,w179,w201,w235,w274],[w92,w147,w179,w201,w235,w274],[w102,w147,w179,w201,w235,w274],[w62,w147,w179,w201,w235,w274],[w64,w147,w179,w201,w235,w274],[w147,w179,w201,w224,w235,w274],[w147,w179,w201,w224,w274],[w46,w147,w179,w201,w274],[w66,w147,w179,w233,w274,w282],[w147,w179,w235,w239,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_7 : LevelN true n69_T 5 n69_d5_7 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x4301c2d070b41c2d,0x438743a1d434b223,0xe8b2592c968b30f,0x47062e00a165b]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_8 : List (List Nat) := [[w66,w147,w179,w235,w274,w307],[w53,w66,w147,w179,w235,w274],[w147,w179,w224,w239,w274,w282],[w26,w147,w179,w224,w274,w282],[w66,w147,w224,w258,w274,w282],[w66,w147,w179,w224,w274,w307],[w53,w66,w147,w179,w224,w274],[w147,w179,w235,w240,w274,w282],[w67,w147,w179,w235,w274,w282],[w147,w179,w235,w274,w275,w282],[w66,w179,w235,w274,w278,w282],[w68,w147,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_8 : LevelN true n69_T 5 n69_d5_8 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x4484711884183e3c,0x1361f090c9362600,0x84805d894562819,0x848a1f89c5a1b08,0x847d0f8c45a2f09,0x8460c2f0381802,14]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_9 : List (List Nat) := [[w15,w147,w179,w235,w274,w282],[w147,w179,w235,w274,w282,w294],[w117,w140,w179,w235,w274,w282],[w105,w117,w179,w235,w274,w282],[w140,w179,w235,w274,w282,w297],[w105,w179,w235,w274,w282,w297],[w132,w140,w179,w235,w274,w301],[w80,w132,w140,w179,w235,w274],[w105,w179,w235,w246,w274,w282],[w119,w147,w179,w235,w274,w282],[w107,w132,w179,w235,w274,w282],[w147,w165,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_9 : LevelN true n69_T 5 n69_d5_9 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x194be64319889d19,0x1a4ca6733c64be66,0x5b339b8da67]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_10 : List (List Nat) := [[w12,w147,w179,w235,w274,w282],[w140,w156,w179,w235,w274,w282],[w105,w156,w179,w235,w274,w282],[w147,w179,w235,w274,w282,w300],[w140,w179,w235,w274,w282,w291],[w105,w179,w235,w274,w282,w291],[w147,w179,w235,w274,w291,w301],[w80,w147,w179,w235,w274,w291],[w147,w159,w179,w235,w274,w301],[w92,w147,w218,w235,w274,w282],[w140,w179,w235,w251,w274,w282],[w92,w140,w218,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_10 : LevelN true n69_T 5 n69_d5_10 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x468cf1a39994e272,0x84a653b18ce832,0x8e0763665]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_11 : List (List Nat) := [[w89,w92,w140,w235,w274,w282],[w92,w140,w179,w235,w280,w282],[w92,w104,w140,w179,w235,w282],[w92,w140,w179,w235,w274,w301],[w80,w92,w140,w179,w235,w274],[w147,w160,w179,w235,w274,w282],[w92,w144,w179,w235,w274,w282],[w120,w147,w179,w235,w274,w282],[w147,w179,w213,w235,w274,w298],[w115,w147,w179,w213,w235,w274],[w147,w213,w235,w274,w282,w298],[w147,w213,w235,w274,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_11 : LevelN true n69_T 5 n69_d5_11 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x1e4447a8e46cf278,0x1f4fa7c108ae3a1b,0x23c213e9f63a7d]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_12 : List (List Nat) := [[w115,w147,w213,w235,w274,w282],[w115,w147,w213,w235,w274],[w105,w138,w213,w235,w274,w282],[w16,w147,w179,w235,w274,w282],[w147,w213,w235,w274,w282,w299],[w105,w147,w213,w235,w274,w282],[w147,w211,w213,w235,w274,w282],[w16,w147,w213,w235,w274,w282],[w90,w147,w235,w274,w282,w298],[w90,w147,w235,w274,w298],[w90,w115,w147,w235,w274,w282],[w90,w115,w147,w235,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_12 : LevelN true n69_T 5 n69_d5_12 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x1f0427f8e9f4fc7e,0x20902211947c427c,0x480428341c7d0682,0x422106a35]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_13 : List (List Nat) := [[w90,w105,w138,w235,w274,w282],[w102,w147,w179,w235,w282,w298],[w147,w212,w235,w274,w282],[w115,w147,w179,w235,w274,w298],[w105,w138,w179,w235,w274,w298],[w50,w138,w147,w179,w274,w298],[w140,w179,w235,w274,w282,w298],[w105,w147,w179,w235,w274,w298],[w105,w179,w235,w274,w282,w298],[w105,w179,w235,w274,w298],[w147,w179,w235,w274,w298,w301],[w80,w147,w179,w235,w274,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_13 : LevelN true n69_T 5 n69_d5_13 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0xa90a1c0e06a3e83,0x21a411e8fc750c21,0xa8ce32151964285,0x4906523912211024,0xc80424]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_14 : List (List Nat) := [[w147,w179,w232,w274,w282,w298],[w50,w147,w179,w274,w282,w298],[w147,w179,w235,w274,w298,w305],[w81,w147,w179,w235,w274,w298],[w147,w179,w232,w274,w298],[w50,w147,w179,w274,w298],[w147,w181,w235,w274,w282],[w6,w105,w179,w235,w274,w282],[w115,w147,w179,w235,w274,w299],[w115,w147,w179,w235,w274,w301],[w115,w147,w179,w205,w235,w274],[w138,w140,w179,w235,w274,w301]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_14 : LevelN true n69_T 5 n69_d5_14 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x1ca46740c99ce922,0x90428710c904833,0x1d0e82110c88e889,0x228e8874521d0e87,0x222427f3f8f47923,0x458c90c21]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_15 : List (List Nat) := [[w80,w138,w140,w179,w235,w274],[w105,w179,w235,w274,w276,w282],[w116,w147,w179,w235,w274,w282],[w107,w138,w179,w235,w274,w282],[w147,w168,w179,w235,w274,w282],[w14,w147,w179,w235,w274,w282],[w140,w179,w235,w274,w282,w293],[w105,w179,w235,w274,w282,w293],[w105,w179,w235,w274,w293],[w147,w179,w235,w274,w293,w301],[w80,w147,w179,w235,w274,w293],[w147,w180,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_15 : LevelN true n69_T 5 n69_d5_15 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x4905a3501220ce32,0x1391c89410643e02,0x84a8f47c984b25,0x44a251289]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_16 : List (List Nat) := [[w4,w140,w179,w235,w274,w282],[w102,w147,w221,w235,w274,w282],[w147,w221,w235,w274,w282],[w147,w150,w179,w235,w274,w301],[w102,w147,w218,w235,w274,w282],[w140,w179,w235,w274,w277,w282],[w102,w140,w218,w235,w274,w282],[w89,w102,w140,w235,w274,w282],[w102,w140,w179,w253,w274,w282],[w94,w102,w140,w179,w274,w282],[w102,w104,w140,w179,w235,w282],[w102,w140,w179,w235,w274,w301]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_16 : LevelN true n69_T 5 n69_d5_16 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x4a24e020e070cb25,0x4a03927474ae5529,0x4ad292a49ca52491,0x2492a1a]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_17 : List (List Nat) := [[w80,w102,w140,w179,w235,w274],[w21,w102,w140,w179,w235,w282],[w21,w102,w105,w179,w235,w282],[w147,w151,w179,w235,w274,w282],[w102,w144,w179,w235,w274,w282],[w122,w147,w179,w235,w274,w282],[w140,w179,w235,w270,w274,w282],[w7,w140,w179,w235,w274,w301],[w7,w140,w179,w224,w274,w282],[w7,w46,w140,w179,w274,w282],[w147,w179,w218,w253,w274,w282],[w94,w147,w179,w218,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_17 : LevelN true n69_T 5 n69_d5_17 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x25c50280e0805496,0x28968065800]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_18 : List (List Nat) := [[w147,w179,w218,w235,w280,w282],[w104,w147,w179,w218,w235,w282],[w140,w147,w218,w235,w274,w301],[w147,w218,w253,w274,w282],[w94,w147,w218,w235,w274,w282],[w94,w147,w218,w274,w282],[w147,w218,w235,w280,w282],[w104,w147,w218,w235,w274,w282],[w104,w147,w218,w235,w282],[w140,w147,w218,w224,w274,w282],[w46,w140,w147,w218,w274,w282],[w147,w179,w218,w224,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_18 : LevelN true n69_T 5 n69_d5_18 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x4c03b2f0e8765c02,0x6c461c0e4703731,0x4d267320ecc0381c,0x4de641c984d80135,0x84723999870021d,26]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_19 : List (List Nat) := [[w46,w147,w179,w218,w274,w282],[w147,w218,w235,w274,w282,w299],[w147,w206,w218,w235,w274,w282],[w147,w209,w218,w235,w274,w282],[w147,w218,w224,w235,w274,w282],[w147,w218,w224,w274,w282],[w46,w147,w218,w274,w282],[w18,w147,w218,w235,w274,w282],[w21,w147,w218,w235,w274,w282],[w89,w147,w253,w274,w282],[w89,w94,w147,w235,w274,w282],[w89,w94,w147,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_19 : LevelN true n69_T 5 n69_d5_19 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x4e85b391182c3b38,0x72733d9e074473b,0x743a1d9fcf83a1d,0x1e0f0984c02c5e1c,0x5048e473c500361b,0x6c3742]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_20 : List (List Nat) := [[w89,w147,w235,w280,w282],[w89,w104,w147,w235,w274,w282],[w89,w104,w147,w235,w282],[w89,w140,w147,w224,w274,w282],[w46,w89,w140,w147,w274,w282],[w147,w179,w253,w280,w282],[w104,w147,w179,w253,w274,w282],[w104,w147,w179,w253,w282],[w140,w147,w179,w253,w274,w301],[w140,w147,w179,w247,w274,w282],[w94,w147,w179,w235,w280,w282],[w91,w140,w147,w179,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_20 : LevelN true n69_T 5 n69_d5_20 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x505229148a453299,0x51a8a9a4d5128678,0x50d2341a3870361b,0x14688910e9e29050,0x24c362349a4cf47a,0x88422210865287a,0x24e812fa4a604422,0x2528330498852694,33]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_21 : List (List Nat) := [[w140,w147,w155,w179,w274,w282],[w94,w147,w179,w280,w282],[w94,w104,w147,w179,w282],[w94,w140,w147,w179,w274,w301],[w147,w155,w179,w274,w282],[w94,w147,w179,w274,w282,w299],[w94,w147,w179,w274,w282,w301],[w140,w147,w179,w235,w280,w301],[w104,w140,w147,w179,w224,w282],[w46,w104,w140,w147,w179,w282],[w91,w104,w140,w147,w179,w282],[w31,w104,w140,w147,w179,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_21 : LevelN true n69_T 5 n69_d5_21 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x2504294a14c4321e,0x8e941b0da512894,0x84434ba511c4421,0x6a94990f07d281f,0x1e8454d10d328732,0x5368b344a5328933,0x51a6a7a]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_22 : List (List Nat) := [[w104,w140,w147,w179,w235,w301],[w104,w147,w179,w224,w282],[w46,w104,w147,w179,w282],[w104,w147,w179,w200,w235,w282],[w91,w104,w147,w179,w282],[w31,w104,w147,w179,w282],[w104,w147,w179,w235,w282,w299],[w104,w147,w179,w235,w282,w301],[w140,w147,w179,w202,w235,w274],[w105,w140,w147,w179,w224,w274],[w46,w105,w140,w147,w179,w274],[w112,w147,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_22 : LevelN true n69_T 5 n69_d5_22 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x883221000029c9a,0x884421108844219,0x884421110884222,0x53c4221108844222,0x384421110884222,0x6a22aa80e8000e,0x643e51]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_23 : List (List Nat) := [[w140,w147,w179,w233,w274,w282],[w112,w147,w179,w235,w274],[w82,w140,w147,w179,w235,w274],[w140,w147,w179,w224,w274,w299],[w46,w140,w147,w179,w274,w299],[w112,w179,w235,w274,w282,w299],[w112,w179,w235,w274,w282],[w140,w179,w235,w274,w299,w301],[w140,w179,w224,w274,w282,w299],[w46,w140,w179,w274,w282,w299],[w140,w179,w233,w274,w282,w299],[w140,w179,w233,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_23 : LevelN true n69_T 5 n69_d5_23 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x9442740f898b738,0x154180caad52a752,0x554b158abd504956,0x26ebd5dae56eb559,0x92c56132d76c15f,0x270ca9c4e272b35e,0x272be6712a70e874,0x2c665]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_24 : List (List Nat) := [[w51,w140,w179,w274,w282,w299],[w140,w179,w235,w271,w274,w282],[w147,w166,w179,w235,w274,w282],[w147,w169,w179,w235,w274,w282],[w77,w140,w147,w235,w274,w301],[w113,w140,w147,w179,w235,w274],[w140,w147,w179,w224,w274,w301],[w46,w140,w147,w179,w274,w301],[w80,w140,w147,w179,w224,w274],[w46,w80,w140,w147,w179,w274],[w147,w179,w235,w249,w274,w282],[w140,w147,w235,w258,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_24 : LevelN true n69_T 5 n69_d5_24 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x260046512092b465,0x4b9400eb25913202,0x27eca00a752e920e,0x5100d987250,0x1940201b40e54367,0x1e9301a010b4e465,0x102d22d0fa8c8899,0xca21]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_25 : List (List Nat) := [[w140,w147,w179,w235,w274,w307],[w140,w147,w179,w249,w274,w282],[w147,w179,w224,w249,w274,w282],[w147,w179,w249,w274,w282],[w37,w147,w179,w224,w274,w282],[w140,w147,w224,w258,w274,w282],[w41,w140,w147,w224,w274,w282],[w140,w147,w179,w224,w274,w307],[w53,w140,w147,w179,w224,w274],[w140,w147,w157,w179,w274,w282],[w147,w157,w179,w274,w282],[w140,w147,w184,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_25 : LevelN true n69_T 5 n69_d5_25 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x4b04a210f8f0893b,0x196a14c49a528f36,0x1e8013cb5da94865,0x196dc440c86adb6c,0x5bea12cb05592693,0x24c3367b2a4ee370,0x24c0173b95b0327a,0x102e93c0fda8321a,0x7ed600bb5d4ca21,0x1143f6c224f842a5,0x5b48d3f3bdd6ee21,0x4dc332d328847c1f,0x252f01ea8d352948,0x251295196d86b094,0x2a02e2fb45992979,0x854221]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_26 : List (List Nat) := [[w7,w147,w179,w233,w274,w282],[w7,w82,w147,w179,w235,w274],[w7,w147,w179,w224,w274,w299],[w7,w46,w147,w179,w274,w299],[w105,w179,w224,w274,w282,w299],[w46,w105,w179,w274,w282,w299],[w105,w179,w233,w274,w282],[w105,w179,w235,w271,w274,w282],[w147,w179,w235,w274,w288,w299],[w147,w179,w192,w235,w274,w299],[w147,w179,w193,w235,w274,w282],[w127,w179,w235,w274,w282,w299]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_26 : LevelN true n69_T 5 n69_d5_26 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x37a000301865,0x1944a743a006f667,0x91397ebe99ef89c,0x2b03e6a44220ce24,33]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_27 : List (List Nat) := [[w147,w179,w235,w274,w290,w299],[w147,w179,w186,w235,w274,w299],[w147,w179,w187,w235,w274,w282],[w144,w179,w235,w274,w282,w299],[w147,w179,w233,w274,w282,w301],[w80,w147,w179,w233,w274,w282],[w82,w147,w179,w233,w274,w282],[w51,w82,w147,w179,w274,w282],[w82,w147,w179,w224,w274,w282],[w46,w82,w147,w179,w274,w282],[w38,w179,w235,w274,w282,w299],[w147,w235,w258,w274,w282,w299]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_27 : LevelN true n69_T 5 n69_d5_27 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x96ff5fbfab904ad,0x158aa210d2b0b69c,0xa30f87cce58]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_28 : List (List Nat) := [[w147,w179,w235,w274,w299,w307],[w53,w147,w179,w235,w274,w299],[w55,w147,w179,w235,w274,w282],[w179,w224,w250,w274,w282,w299],[w38,w179,w224,w274,w282,w299],[w147,w224,w258,w274,w282,w299],[w41,w147,w224,w274,w282,w299],[w147,w179,w224,w274,w299,w307],[w53,w147,w179,w224,w274,w299],[w147,w179,w223,w274,w282,w299],[w147,w179,w224,w274,w282,w309],[w55,w147,w179,w224,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_28 : LevelN true n69_T 5 n69_d5_28 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x11834ac1e87d0e3c,0x607001fc019d601f,0x1a30981c187f041f,0x11914a64519f0a1f,0xc2e130782]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_29 : List (List Nat) := [[w55,w147,w179,w274,w282,w299],[w55,w147,w179,w274,w282],[w147,w179,w236,w274,w282,w299],[w147,w179,w236,w274,w282],[w147,w235,w259,w274,w282,w299],[w142,w179,w235,w274,w282,w299],[w47,w147,w179,w274,w282,w299],[w47,w147,w179,w274,w282],[w147,w179,w225,w274,w282,w299],[w51,w147,w179,w271,w274,w282],[w23,w179,w235,w274,w282,w299],[w141,w179,w235,w274,w282,w299]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_29 : LevelN true n69_T 5 n69_d5_29 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x55f0d850c866f474,0x2291589c422b0f7a,0x588e874c5098337b,0x7cce2e0f9d0e97b,0x84427410df44c19,0x1d2fb633a1d0e81f,0x1d0328a10a28e821,0x48564211ea1d6221,33]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_30 : List (List Nat) := [[w147,w184,w235,w274,w282,w299],[w7,w147,w182,w235,w274,w301],[w147,w179,w182,w224,w274,w282],[w46,w147,w179,w182,w274,w282],[w105,w179,w235,w270,w274,w282],[w7,w147,w179,w202,w235,w274],[w7,w105,w147,w179,w224,w274],[w7,w46,w105,w147,w179,w274],[w7,w112,w179,w235,w274,w282],[w7,w105,w179,w224,w274,w282],[w7,w46,w105,w179,w274,w282],[w73,w147,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_30 : LevelN true n69_T 5 n69_d5_30 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0xa0501a10ad15021,0x576ab544b8381c8f,0x55e]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_31 : List (List Nat) := [[w78,w147,w179,w235,w274,w282],[w7,w171,w179,w235,w274,w282],[w7,w77,w147,w235,w274,w301],[w7,w107,w179,w235,w274,w282],[w7,w80,w147,w235,w274,w301],[w7,w144,w179,w235,w274,w301],[w7,w107,w179,w235,w274,w301],[w7,w107,w179,w235,w274],[w7,w147,w179,w224,w274,w301],[w7,w46,w147,w179,w274,w301],[w7,w84,w147,w179,w235,w274],[w7,w80,w147,w179,w224,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_31 : LevelN true n69_T 5 n69_d5_31 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x25f198bc662c321f,0x2d31c00c7e384b8d,0x5a1571e01]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_32 : List (List Nat) := [[w7,w46,w80,w147,w179,w274],[w147,w179,w226,w235,w274,w282],[w7,w179,w235,w250,w274,w282],[w7,w147,w235,w258,w274,w282],[w7,w147,w179,w235,w274,w307],[w7,w53,w147,w179,w235,w274],[w147,w179,w224,w226,w274,w282],[w0,w147,w179,w224,w274,w282],[w7,w179,w224,w250,w274,w282],[w7,w38,w179,w224,w274,w282],[w7,w147,w224,w258,w274,w282],[w7,w41,w147,w224,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_32 : LevelN true n69_T 5 n69_d5_32 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x28c3e650f9183458,0x11b203d0f9883e3c,0x2e326650fe4b22a4,0x32d94c887f2b94]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_33 : List (List Nat) := [[w7,w147,w179,w224,w274,w307],[w7,w53,w147,w179,w224,w274],[w7,w147,w235,w259,w274,w282],[w7,w148,w179,w235,w274,w282],[w7,w179,w235,w274,w278,w282],[w7,w149,w179,w235,w274,w282],[w7,w147,w184,w235,w274,w282],[w147,w179,w202,w224,w274,w282],[w46,w147,w179,w202,w274,w282],[w105,w147,w214,w235,w274,w282],[w147,w214,w235,w274,w282],[w121,w147,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_33 : LevelN true n69_T 5 n69_d5_33 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x6483f96c99d43f90,0x847525328b83f95,0xbc5e2f17944a01a]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_34 : List (List Nat) := [[w105,w147,w179,w235,w274,w288],[w123,w147,w179,w235,w274,w282],[w105,w147,w179,w235,w274,w290],[w147,w179,w235,w245,w274,w282],[w105,w147,w235,w258,w274,w282],[w105,w147,w179,w235,w274,w307],[w147,w179,w224,w245,w274,w282],[w33,w147,w179,w224,w274,w282],[w105,w147,w224,w258,w274,w282],[w41,w105,w147,w224,w274,w282],[w105,w147,w179,w224,w274,w307],[w53,w105,w147,w179,w224,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_34 : LevelN true n69_T 5 n69_d5_34 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x19c3ea322068cc67,0x6632ea63386cce3c,0x668ce1fcbe64ce44,0x7f306ccd66ccf99,0x67]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_35 : List (List Nat) := [[w105,w147,w184,w235,w274,w282],[w8,w147,w179,w235,w274,w282],[w147,w179,w235,w274,w282,w296],[w147,w179,w235,w274,w282,w302],[w9,w147,w179,w235,w274,w282],[w147,w171,w235,w274,w282,w301],[w147,w179,w235,w274,w282,w295],[w170,w179,w235,w274,w282],[w128,w179,w235,w274,w282],[w144,w147,w179,w224,w274,w282],[w46,w144,w147,w179,w274,w282],[w107,w147,w179,w224,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_35 : LevelN true n69_T 5 n69_d5_35 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x944a2317630c6ac,0x31186c32f0b4bcc3,0x63800210d07438c4]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_36 : List (List Nat) := [[w46,w107,w147,w179,w274,w282],[w147,w172,w235,w274,w282,w301],[w147,w175,w235,w274,w282,w301],[w80,w147,w224,w274,w282,w301],[w46,w80,w147,w274,w282,w301],[w147,w179,w235,w274,w301,w307],[w53,w147,w179,w235,w274,w301],[w56,w147,w179,w235,w274,w282],[w147,w224,w258,w274,w282,w301],[w147,w179,w224,w274,w301,w307],[w53,w147,w179,w224,w274,w301],[w147,w179,w224,w274,w282,w310]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_36 : LevelN true n69_T 5 n69_d5_36 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x6700402010bb1e01,0x3273a015080338a1,0x32c8cca010088a3c,0x6808021660033f9e,0x118004510e84899e,0x3343244d1e887c21]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_37 : List (List Nat) := [[w56,w147,w179,w224,w274,w282],[w147,w179,w224,w272,w282,w301],[w147,w179,w224,w272,w282],[w179,w235,w274,w278,w282,w301],[w23,w179,w235,w274,w282,w301],[w80,w147,w162,w179,w274,w282],[w147,w172,w179,w224,w274,w282],[w46,w147,w172,w179,w274,w282],[w126,w147,w179,w224,w274,w282],[w46,w126,w147,w179,w274,w282],[w80,w147,w175,w179,w224,w282],[w147,w175,w179,w224,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_37 : LevelN true n69_T 5 n69_d5_37 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x6848d9f233343200,0x640000670859a00,0x7d389f678844219,0x34003a50c95801a4,0x6400d150800019c,0x34b38d210b454219,0x4221]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_38 : List (List Nat) := [[w147,w179,w235,w242,w274,w282],[w80,w147,w179,w235,w274,w307],[w147,w179,w224,w242,w274,w282],[w27,w147,w179,w224,w274,w282],[w80,w147,w224,w258,w274,w282],[w80,w147,w179,w224,w274,w307],[w53,w80,w147,w179,w224,w274],[w19,w147,w179,w235,w274,w282],[w147,w179,w235,w274,w282,w284],[w20,w147,w179,w235,w274,w282],[w134,w147,w235,w258,w274,w282],[w97,w147,w235,w258,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_38 : LevelN true n69_T 5 n69_d5_38 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x34fa61e111a602,0x65a0440cb435044,0x8480d40fe9f5246,0x6ab562122ea401aa,0x118423e0fea00044,0x6b1b2000036550ac,0x1ad]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_39 : List (List Nat) := [[w147,w235,w256,w258,w274,w282],[w20,w147,w235,w258,w274,w282],[w145,w179,w235,w274,w282,w307],[w145,w179,w235,w274,w282],[w108,w179,w235,w274,w282,w307],[w108,w179,w235,w274,w282],[w145,w147,w179,w235,w274,w307],[w145,w179,w235,w274,w307],[w147,w179,w235,w274,w307,w309],[w0,w147,w179,w235,w274,w307],[w108,w147,w179,w235,w274,w307],[w108,w179,w235,w274,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_39 : LevelN true n69_T 5 n69_d5_39 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x1c8ccdb00369b400,0x290ca720d86ce4a4,0x69b3a653906cca1b,0x298cc7239194e4a4,0x198cca6d7eb84a67,0x194e4dc1e11360a6,0x19b6265396cf65b1,0x290e4a4daed0ca72,0x11478721e114cc72,0x198cfb13399878dc,0x29b6fb633998e5b1,0xa6331994c66]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_40 : List (List Nat) := [[w147,w179,w235,w274,w307,w310],[w83,w147,w179,w235,w274,w307],[w53,w147,w161,w179,w235,w274],[w53,w131,w147,w179,w235,w274],[w53,w147,w179,w194,w235,w274],[w38,w147,w179,w250,w274,w282],[w74,w147,w179,w224,w274,w282],[w147,w179,w250,w274,w282,w307],[w147,w179,w250,w274,w307],[w147,w179,w224,w248,w274,w282],[w19,w147,w179,w224,w274,w282],[w147,w179,w190,w224,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_40 : LevelN true n69_T 5 n69_d5_40 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0xf078456eee771b4,0x37c7adfda8f1bc45,0x6ef74bd26801c03d,0x7db893ccef727bc,0xf37900dfef9c2e1,0x380b032e66d83c,0x62bd21aa43493]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_41 : List (List Nat) := [[w147,w179,w224,w274,w282,w284],[w147,w179,w224,w244,w274,w282],[w38,w147,w179,w258,w274,w282],[w38,w147,w258,w274,w282],[w38,w53,w147,w179,w274,w282],[w38,w53,w147,w179,w274],[w134,w147,w179,w224,w274,w282],[w97,w147,w179,w224,w274,w282],[w147,w179,w258,w274,w282,w307],[w147,w179,w258,w274,w307],[w147,w179,w224,w256,w274,w282],[w20,w147,w179,w224,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_41 : LevelN true n69_T 5 n69_d5_41 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x10c00005c22b85c1,0x28d4600003643e43,0x601c4e2e270f23c1,0x71b25c24510f8b94,0xf47adf0fe4b0b95,0xfdc7c971b8f91c7,0x73798e4e5f28005d,0x11001aa226788844,0x40089167f91001a9,0x110881f2273f9dcc,0x7408841221108841,0xf0884422113a244,0x39da800733335244]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_42 : List (List Nat) := [[w134,w147,w224,w258,w274,w282],[w147,w224,w258,w266,w274,w282],[w26,w147,w224,w258,w274,w282],[w97,w147,w224,w258,w274,w282],[w147,w258,w274,w282,w307],[w147,w258,w274,w307],[w147,w224,w255,w258,w282],[w147,w224,w256,w258,w274,w282],[w147,w224,w258,w274,w282,w310],[w20,w147,w224,w258,w274,w282],[w27,w147,w224,w258,w274,w282],[w145,w147,w179,w224,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_42 : LevelN true n69_T 5 n69_d5_42 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x10ba6fee970c00d9,0x757a8a32044880a3,0x76789d8ebb6401d6,0x76fb59acb606eae4,0x743be44ef77723dc,0x104824100003c3e0,0x74fa41f6d28d4641,0x788824120907b3d6,0x7a1d3e7f3797c9e3,0x113a1e97511088e9,0x715d6417290483e1,0x779d600000000000,0x844200003add7e8,0x7b1cddf6d003d7ea,0x36880a3f567fa1ed,0x7854640d3fafc000,0x1a0c01a49803dc46,0x1efed66ccbbd]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_43 : List (List Nat) := [[w145,w179,w224,w274,w282,w307],[w145,w179,w224,w274,w282],[w108,w147,w179,w224,w274,w282],[w108,w179,w224,w274,w282,w307],[w108,w179,w224,w274,w282],[w83,w147,w179,w224,w274,w282],[w53,w147,w179,w274,w282,w307],[w53,w147,w179,w274,w307],[w145,w147,w179,w224,w274,w307],[w145,w179,w224,w274,w307],[w147,w179,w224,w274,w307,w309],[w0,w147,w179,w224,w274,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_43 : LevelN true n69_T 5 n69_d5_43 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 1024 6 [0x7cdf27c5f076ca6,0x66c657d0a41956e,0x7d465195dc195cd,0x194721c9ab680a4,0x5dc757d9f1194a4,0x19d7719df7774a4,0x199fa7e4a67e067,0x340a62986729866,0x3b5f100044110bd,0xf03c6a5fc665fb,0x649f67c1ef11046,0x7f83d0f4ee7f5f7,0x6f821114dc5b044,0x806007bde27fc65,0x299ff80ca419602,0x81065195e3195ce,0x194721ca06814a4,0x29184790a67d9f0,0x19279590]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_44 : List (List Nat) := [[w108,w147,w179,w224,w274,w307],[w108,w179,w224,w274,w307],[w147,w179,w224,w274,w307,w310],[w83,w147,w179,w224,w274,w307],[w147,w161,w179,w224,w274,w282],[w131,w147,w179,w224,w274,w282],[w147,w179,w194,w224,w274,w282],[w37,w53,w147,w179,w224,w274],[w53,w147,w161,w179,w224,w274],[w33,w53,w147,w179,w224,w274],[w53,w131,w147,w179,w224,w274],[w53,w147,w179,w194,w224,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_44 : LevelN true n69_T 5 n69_d5_44 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 1024 6 [0x799ff19dbf664dc,0x19dcf291ff81c67,0x824a68206719de7,0x299f719c6619a0a,0x111d08320b814a6,0x115a9110450f1a1,0x229c6111d181821,0x334bd1186c7ec77,0xf96d11a0d7f046,0x614df71dfb1943d,0x7219237c6766598,0xf821119fc]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_45 : List (List Nat) := [[w27,w53,w147,w179,w224,w274],[w135,w147,w235,w259,w274,w282],[w100,w147,w235,w259,w274,w282],[w179,w235,w274,w279,w282],[w22,w179,w235,w274,w282],[w23,w179,w235,w274,w278,w282],[w21,w147,w179,w235,w278,w282],[w179,w235,w274,w278,w281,w282],[w49,w179,w267,w274,w278,w282],[w79,w179,w235,w274,w278,w282],[w179,w227,w274,w278,w282],[w49,w179,w274,w278,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_45 : LevelN true n69_T 5 n69_d5_45 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 512 7 [0x7c2246d48f47da8,0x2c962f1589cde011,0x2c9e4b2323c964f2,0x2c562743a2c96421,0x2c514b13a1d0e874,0x74]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_46 : List (List Nat) := [[w23,w179,w235,w274,w281,w282],[w23,w179,w185,w235,w274,w282],[w147,w149,w184,w235,w274,w282],[w147,w149,w177,w235,w274,w282],[w141,w147,w184,w235,w274,w282],[w141,w147,w177,w235,w274,w282],[w125,w147,w184,w235,w274,w282],[w88,w147,w184,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_46 : LevelN true n69_T 5 n69_d5_46 :=
  levelStep_fast (nl := 281) (nx := n69_x4) (hintWords 256 8 [0x21a89a21f42121a8,0x1796]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5 : List (List Nat) := (((((n69_d5_0 ++ n69_d5_1) ++ (n69_d5_2 ++ (n69_d5_3 ++ n69_d5_4))) ++ ((n69_d5_5 ++ (n69_d5_6 ++ n69_d5_7)) ++ (n69_d5_8 ++ (n69_d5_9 ++ n69_d5_10)))) ++ (((n69_d5_11 ++ (n69_d5_12 ++ n69_d5_13)) ++ (n69_d5_14 ++ (n69_d5_15 ++ n69_d5_16))) ++ ((n69_d5_17 ++ (n69_d5_18 ++ n69_d5_19)) ++ (n69_d5_20 ++ (n69_d5_21 ++ n69_d5_22))))) ++ ((((n69_d5_23 ++ (n69_d5_24 ++ n69_d5_25)) ++ (n69_d5_26 ++ (n69_d5_27 ++ n69_d5_28))) ++ ((n69_d5_29 ++ (n69_d5_30 ++ n69_d5_31)) ++ (n69_d5_32 ++ (n69_d5_33 ++ n69_d5_34)))) ++ (((n69_d5_35 ++ (n69_d5_36 ++ n69_d5_37)) ++ (n69_d5_38 ++ (n69_d5_39 ++ n69_d5_40))) ++ ((n69_d5_41 ++ (n69_d5_42 ++ n69_d5_43)) ++ (n69_d5_44 ++ (n69_d5_45 ++ n69_d5_46))))))
theorem n69_l5 : LevelN true n69_T 5 n69_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n69_l5_0 n69_l5_1) (LevelN_append n69_l5_2 (LevelN_append n69_l5_3 n69_l5_4))) (LevelN_append (LevelN_append n69_l5_5 (LevelN_append n69_l5_6 n69_l5_7)) (LevelN_append n69_l5_8 (LevelN_append n69_l5_9 n69_l5_10)))) (LevelN_append (LevelN_append (LevelN_append n69_l5_11 (LevelN_append n69_l5_12 n69_l5_13)) (LevelN_append n69_l5_14 (LevelN_append n69_l5_15 n69_l5_16))) (LevelN_append (LevelN_append n69_l5_17 (LevelN_append n69_l5_18 n69_l5_19)) (LevelN_append n69_l5_20 (LevelN_append n69_l5_21 n69_l5_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n69_l5_23 (LevelN_append n69_l5_24 n69_l5_25)) (LevelN_append n69_l5_26 (LevelN_append n69_l5_27 n69_l5_28))) (LevelN_append (LevelN_append n69_l5_29 (LevelN_append n69_l5_30 n69_l5_31)) (LevelN_append n69_l5_32 (LevelN_append n69_l5_33 n69_l5_34)))) (LevelN_append (LevelN_append (LevelN_append n69_l5_35 (LevelN_append n69_l5_36 n69_l5_37)) (LevelN_append n69_l5_38 (LevelN_append n69_l5_39 n69_l5_40))) (LevelN_append (LevelN_append n69_l5_41 (LevelN_append n69_l5_42 n69_l5_43)) (LevelN_append n69_l5_44 (LevelN_append n69_l5_45 n69_l5_46))))))
def n69_x5 := toC16 n69_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len5 : 560 = n69_d5.length := by decide +kernel
def n69_d6_0 : List (List Nat) := [[w140,w147,w179,w235,w274,w282],[w147,w179,w235,w274,w282,w299],[w7,w147,w179,w235,w274,w282],[w105,w147,w179,w235,w274,w282],[w66,w147,w220,w235,w274,w282],[w132,w147,w179,w220,w235,w274,w282],[w138,w147,w179,w220,w235,w274,w282],[w140,w147,w179,w220,w235,w274,w282],[w7,w147,w179,w220,w235,w274,w282],[w147,w220,w235,w274,w282,w301],[w147,w179,w207,w220,w235,w274,w282],[w147,w179,w210,w220,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_0 : LevelN true n69_T 6 n69_d6_0 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 512 7 [0x2dea0b0d8081a1b,0x64321e0f008040b,0x6840200f8783619,0x3836f61006c341a,0x6c461b100803c1e,0x90481e1002c161b,0x304a0e1286c461b,0x98480c01030040c,0x9832260c87c4a26,0x68481a120904819,0x341a020586c360d,0x6850270c8644e02,0x6c50280606c501a,0x9c500d0688c361b,0xa4040e070081825,0xa8341a150a43219,0x6c542a148a4161b,0xa4540e0708c3625,0x8040201008542a,0x6c36f87b86c562b,0x7c32057d3e40402,0x85afc7d824042b,0x3fc4afe15bf4580d,0x96000b0d8084a25,0xb437007f8080425,0xb45b01170b85a1b,0x6dea2d168b45a23,0xac56301840e042d,0x8561f160140402,0x4184a2b82c10122b]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_1 : List (List Nat) := [[w147,w179,w210,w235,w274,w282],[w59,w147,w179,w235,w274,w282],[w147,w179,w215,w220,w235,w274,w282],[w147,w179,w215,w235,w274,w282],[w147,w179,w235,w274,w282,w306],[w17,w147,w179,w220,w235,w274,w282],[w17,w147,w179,w235,w274,w282],[w60,w147,w179,w235,w274,w282],[w147,w179,w220,w224,w235,w274,w282],[w147,w179,w220,w224,w274,w282],[w46,w147,w179,w220,w274,w282],[w147,w179,w220,w229,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_1 : LevelN true n69_T 6 n69_d6_1 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 512 7 [0x84a2b010240407,0x1c0e07010ac5607,0x643e078081c0e2b,0x41c4223050943e19,0xac4309118844308,0x204a2b108ac570a,0x943e190c87c1425,0x28562312c2c4a07,0xb4042d158ac142d,0x8162512c30580d,0x8c160212894040d,0x2c16380582c04f5,0x6432230f82c1623,0x6834230f87c4619,0x944b0e868384a21,0x43c4a0c060304a0e,0x643e190f8943f10,0x4444a21198cc3225,0x941a1a128684a1a,0x344a251682c3602,0x81a0d0102c0402,0x6834210f864321f,0x341a25128304a21,0x7c1c25060962712,0x84341a1287c3219,0x381c2f128941625,0xbc5f158a0381c2d,0x7e2c250f800042d,0x45c34210f864321f,0xf9000005918,0xac00008cbe40000,0x4683e00810000000,0xac350a15c183f1b,0x452250f868ac341a,0xb0582c8ec70022c,0x582c0c8b03201,0x4020100be80201,0x6856018180456fa,0xb62b1388438561a,0x643e1f8f0943e02]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_2 : List (List Nat) := [[w18,w147,w179,w220,w235,w274,w282],[w147,w179,w220,w235,w267,w274,w282],[w21,w147,w179,w220,w235,w274,w282],[w66,w147,w179,w195,w235,w274,w282],[w63,w147,w179,w235,w274,w282],[w66,w147,w179,w197,w235,w274,w282],[w147,w179,w197,w235,w274,w282],[w65,w147,w179,w235,w274,w282],[w66,w147,w179,w235,w274,w282,w287],[w66,w147,w179,w235,w274,w287],[w147,w179,w235,w274,w282,w287],[w147,w179,w235,w274,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_2 : LevelN true n69_T 6 n69_d6_2 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 512 7 [0x943e198f87c4a1f,0x964225118085b20,0x944a21010b43421,0x6e49232487c0922,0x64321f1581c3609,0x49a4a1b0d828361f,0x20984c9388c361b,0x20052a94ca0981b,0x814022606c1402,0x7c32190f828140a,0x8446219588c0e1b,0x6c424c26132584c,0x64361f7a82c360d,0x6c361f0f86c3219,0x6e5a210d868341a,0x6c36f797cb81c0e,0x3e0181b060301d30,0x128941b91948a41b,0x30360c074c01d28,0x30360c7bcca620c,0x301c020600a661b,0x30040c01030180c,0x7ca537294da6b34,0x12a724a9c0643e19,0x30360d0d0843421,0x148360c06031f00c,0x32764a2506e7452,0x30180c064cc180c,0x30180c06030180c,0x4f8a44a294f6780c,0x508954129500a53f,74]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_3 : List (List Nat) := [[w2,w147,w179,w235,w274,w282],[w66,w147,w179,w201,w235,w274,w282],[w66,w147,w179,w201,w235,w274],[w147,w179,w201,w235,w274,w282],[w147,w179,w201,w235,w274],[w66,w92,w147,w179,w235,w274,w282],[w66,w102,w147,w179,w235,w274,w282],[w66,w147,w179,w235,w274,w282,w299],[w66,w105,w147,w179,w235,w274,w282],[w66,w147,w179,w224,w235,w274,w282],[w66,w147,w179,w224,w274,w282],[w46,w66,w147,w179,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_3 : LevelN true n69_T 6 n69_d6_3 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 512 7 [0x64321f0686c161b,0x3036210d068361f,0x6c1944a1834360c,0x301c1b070383730,0x6e48592c86c1930,0x381c1b074a4964b,0x6c1c020600a8d45,0x38040e010383747,0x64321f070381c0e,0x2c36210d068461f,0x8cb34a2c88e9348,0x381c0e0712e964b,0x164b21b0703a8e0e,0x381d4d2592c374c,0x381c0e070381c0e,0x538b259118381c0e,0x166a350a792c9623,0x22993a02548b24b,0x54c360ea38329b3b,0x6ea81f074cc1849,0x84341f0c8643e1f,0x126ad55010b6a13c,0x562ae1f003e40000,0x4a8341a0d130981f,0x50e7b3498cba584c,0xf9005469145,0x5680249000000159,0x12492490c924335b,0x13002fa008040049,0x4fa6b3297930341a,0x5f401a95268d44,1]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_4 : List (List Nat) := [[w66,w147,w179,w229,w235,w274,w282],[w18,w66,w147,w179,w235,w274,w282],[w66,w147,w179,w235,w267,w274,w282],[w21,w66,w147,w179,w235,w274,w282],[w147,w179,w208,w235,w274,w282],[w117,w147,w179,w235,w274,w282],[w147,w179,w235,w274,w282,w297],[w118,w147,w179,w235,w274,w282],[w132,w140,w179,w235,w274,w282],[w132,w147,w179,w235,w274,w282,w299],[w105,w132,w147,w179,w235,w274,w282],[w105,w132,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_4 : LevelN true n69_T 6 n69_d6_4 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 512 7 [0xb447360f86eb81f,0x7c321b0fd743e02,0x4e0461baf06e9537,0x6c43600d86ebe23,0xe973910868042d,0x7c060202808061b,0xc062d018fc5803,0xb4341a108180402,0x64581f16d845a23,0x8321930028105f,0x1801e600f8085a2d,0x58846610f9800201,0x17cbe1b0f9804621,0x84be1f30592c65f,0x1803e603007cbe60,0x6cd0680f898425f,0x3032260cd983765,0x1a8d41f135981c19,0x984c1f168085a02,0x483e1f130984c1f,0x684268340982826,0x3818190f89c3421,0x485202168b40419,0x7c421a0d08c5214,0xa43e6b3586c361e,0x643c19361b05229,0x196c6650f1943265,0x643c1b0d994cb65,0x6c365f2f86cca19,0x78cb68b39943c29,0x98321f148a43c65,0x9ad21b338a4321f,0x6cbe5f0c8a43267,0x19ecd64338a4ce1e,0x19c5267379bcce29,0x1c0e029]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_5 : List (List Nat) := [[w132,w147,w179,w235,w274,w282,w301],[w80,w132,w147,w179,w235,w274,w282],[w147,w179,w196,w235,w274,w282],[w147,w156,w179,w235,w274,w282],[w147,w179,w235,w274,w282,w291],[w147,w159,w179,w235,w274,w282],[w92,w140,w147,w179,w235,w274,w282],[w92,w140,w179,w235,w274,w282],[w7,w92,w147,w179,w235,w274,w282],[w92,w105,w179,w235,w274,w282],[w92,w147,w179,w235,w274,w282,w301],[w80,w92,w147,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_5 : LevelN true n69_T 6 n69_d6_5 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 512 7 [0x59ed41f1687c042d,0x5b03e190f8bad61b,0x184b680c87c3e2d,0x18921f030080802,0x185a062e9240c1f,0x683421018080406,0x1243e2db68b4462d,0x2432610c81c3e49,0x1c4e2713087c3271,0x85a2d015bedc25,0x18402013083cc21f,0x1844621b808cc01f,0x1d43e61309843e71,0x5c4177212896e275,0x5d2e619138641a19,0x9c4e1f168085a02,0x1d4ea14138484e27,0x2c3e260d0843421,0x944a1e0f8641a19,0x483c1e010b45a02,0x6834230f8783e14,0x783e23ba8a43e21,0x9cee770f8783c1e,0x19442710f8640d76,0x5b8ca1e32ddc4e25,0x64321ebcde0cb71,0x96f67138de8ca19,0x1943c1e32df6f829,0x6452190c87c3c1e,0x19ede671499c3267,0x19c32191499ccf72,0x19cf2790f094e271,0x85a7b3d99c5229,0x5f2fc1f1687eeb73,0x643e2dc007c4b7f,0xbe88ee81f]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_6 : List (List Nat) := [[w138,w147,w179,w213,w235,w274,w282],[w138,w147,w213,w235,w274,w282],[w147,w179,w213,w235,w274,w282],[w147,w213,w235,w274,w282],[w90,w138,w147,w235,w274,w282],[w102,w138,w147,w179,w235,w282],[w137,w147,w179,w235,w274,w282],[w138,w147,w179,w235,w274,w282,w298],[w138,w147,w179,w235,w274,w298],[w147,w179,w235,w274,w282,w298],[w147,w179,w235,w274,w298],[w6,w147,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_6 : LevelN true n69_T 6 n69_d6_6 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 512 7 [0xaf05810101c3607,0x1f0f81b0101c0e2b,0x613061b0d8ac3621,0xac562bc3614361b,0xac0e2b15e1c361b,0x1c04090101c0e1b,0xac0e2d039f00e1b,0x7c5a071681c5607,0x2804020387c3219,0xac562b16e205a23,0x84f87c0d81c562b,0x6f121b158ac562b,0xac562d3e1f0438a,0xac5b8c16e2c5607,0x1f0422b3e0acf82b,0x1c562b158acf821,0x6c12800381c562b,0x6c360a0d8850281,0x203218f0d86f1d8d,0x20101910d86d0080,0x68341a0d0080e0a,0x6c361bc906c361b,0xb43602140a03625,0x6c3e020106c3793,0x6c3e1f0d8643219,0x80402a1506dec20,0x650361bc96370624,0x184422a0d654362a,0x6f09810da084824,0x850e870de39041b,0x90482aca0a8481b,0x844824ca8903624,0x65c3792120904996,0x90359acce603624,0x66d059907068181a,0x905a021680b3882,0x6743e8710a1c4224,0x90339e0c87c321f,0x604816120904824,0x6d041b7da083628,0x904824120850e87,0x20b3598120904824,0x910424410850487,0x21c4824d020b3e82,0x850fa1108910e24,0x6c4824120934487,0x6c37a31686c0420,0x6c3e190c87c0402,0xa05028120903628,0x2814690361b]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_7 : List (List Nat) := [[w115,w138,w147,w179,w235,w274,w282],[w115,w138,w147,w179,w235,w274],[w115,w147,w179,w235,w274,w282],[w115,w147,w179,w235,w274],[w138,w140,w179,w235,w274,w282],[w138,w147,w179,w235,w274,w282,w299],[w105,w138,w147,w179,w235,w274,w282],[w105,w138,w179,w235,w274,w282],[w138,w147,w179,w235,w274,w282,w301],[w80,w138,w147,w179,w235,w274,w282],[w102,w147,w179,w199,w235,w274,w282],[w147,w179,w199,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_7 : LevelN true n69_T 6 n69_d6_7 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 512 7 [0x650378fc28a83424,0xa84824ca0a8361b,0x61b041b1a8a8542a,0x2190c1bc80d4361b,0x6c542a150a83621,0x8340e06068542a,0x7c32190f8085a2d,0x6c401b150602c2a,0x8c6ba61a8a837a5,0xa90c214308c542a,0xa855a5150a8542a,0x2190c231a88f4e35,0x3f06a2a150a85421,0xa842864306c6a1b,0x846a861a8a8542a,0x218542a150d45435,0x6c34200d0a90c2a,0x8036653286c361a,0x6c361b0d86f2e1b,0xa8361b0d068401b,0x3312241008353a8,0x90c221150ab4a24,0x6a83625156601d8a,0x61c401b0d0684824,0x6672a2a1299ccf91,0xa8548c460ab499a,0x6f4d9b010b4542a,0x87581bd46ac362d,0x85a1b16eb4361a,0x940425056a4479c,0x94140a01020040a,0x7c5a0a26028148d,0x1c04020507c3219,0x984c16eb85a23]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_8 : List (List Nat) := [[w101,w147,w179,w235,w274,w282],[w102,w147,w179,w235,w274,w282,w293],[w147,w179,w235,w274,w282,w293],[w4,w147,w179,w235,w274,w282],[w102,w147,w150,w179,w235,w274,w282],[w147,w150,w179,w235,w274,w282],[w102,w140,w147,w179,w235,w274,w282],[w102,w140,w179,w235,w274,w282],[w7,w102,w147,w179,w235,w274,w282],[w102,w105,w179,w235,w274,w282],[w102,w147,w179,w235,w274,w282,w301],[w80,w102,w147,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_8 : LevelN true n69_T 6 n69_d6_8 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 512 7 [0x84a2d010904825,0x9454250f864321f,0xa8462a150a85420,0x684025100944a28,0x975e281406c3421,0x3435af05ec76025,0xb405b3d9068501a,0x7cc462140a05a02,0x585028140643e19,0x85425128903028,0x8042512ed05a25,0x7c4a190c8644a1f,0x904828128904a1f,0xa04824120904bb5,0x2b6c250d0804a25,0x681621108684260,0xb4460212894340d,0x8c3e020108c5bb7,0x803e1f118643219,0x95ec20118602c20,0x24120201008f702a,0x2b7228118804020,0xa04a1b108684260,0x6bc401b3299451ba,0x6841bedeef377b5,0x707802a12efc341a,0x6c4020e10804020,0x94342a0d0a0501a,0x6c04a2a1299cce1a,0x68341a150944bb1,0xa85492490804a25,0x6c85a021570c542a,0x71781c4128b44bb8,0x84342516f184a25,0x1c111ecc042d]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_9 : List (List Nat) := [[w21,w102,w147,w179,w235,w282],[w7,w140,w179,w235,w274,w282],[w140,w147,w179,w218,w235,w274,w282],[w140,w147,w218,w235,w274,w282],[w147,w179,w218,w235,w274,w282],[w147,w218,w235,w274,w282],[w89,w140,w147,w235,w274,w282],[w140,w147,w179,w253,w274,w282],[w94,w140,w147,w179,w235,w274,w282],[w94,w140,w147,w179,w274,w282],[w94,w147,w179,w274,w282],[w140,w147,w179,w235,w280,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_9 : LevelN true n69_T 6 n69_d6_9 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 512 7 [0x8436230dbd84221,0x68341a108843621,0x70f842310884461a,0x71c366532808160d,0x6c361b0d86c461b,0x8f90230d86c5028,0x72c040b0d82f95c9,0x941623e7f3b9bcc,0x6c36020582c361b,0x6fa5d10d877a01d,0x757a81b0e74c381b,0x6f761bbc06c461b,0x75fac23e786c3623,0x34040b0586c5a0b,0xb4161d0586c1602,0x2c5a0b1682c380b,0x68421f0c8643e2d,0x7601c020102c5a1a,0x74360b0d8b437d9,0x6f721c0e06eec1d,0xb43a1ded88c37da,0x2c5a231687039dc,0x77c3a1c0ef7bba2d,0x78438230ef803a23,0x6c160b7a86c161c,0x6cf1e23c06c360d,0x247ca910d86fc9e3,0x6c1c0e0df9fcc1b,0x6c36230def03779,0x72c36981386fd3e8,0x7837e24c06c37d0,0x6d27ea4986c361f,0x6c3c1e1486fd9eb,0x8fda1b0d88c37bd,0x78fa21e328643dee,0x194ca21f78783c1f,0x7c7e065328643c1e,0x6fa5cc0d91c361b,0x7c9281b0df908e1b,0x6c461bf98843694,0x8fe81b0d88c37be,0x7c3e470f87c3c1f,0x7d43e944a07c3e47,0x6dfa470f87c3c1f,0x7d836214a2503647,0x11c42474a11c461b,0x25042941188c8ff7,0x6fa7cd0da64501b,0x7a8f41b0df95321b,0x3d8401bf97bc367a,0x6c4020bd06c541b,0x804023fc06c3623]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_10 : List (List Nat) := [[w104,w140,w147,w179,w235,w274,w282],[w104,w140,w147,w179,w235,w282],[w104,w147,w179,w235,w274,w282],[w104,w147,w179,w235,w282],[w105,w140,w147,w179,w235,w274],[w140,w147,w179,w235,w274,w282,w299],[w140,w147,w179,w235,w274,w299],[w140,w179,w235,w274,w282,w299],[w72,w140,w147,w179,w235,w274,w282],[w77,w140,w147,w179,w235,w274,w282],[w140,w147,w179,w235,w274,w282,w301],[w140,w147,w179,w235,w274,w301]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_10 : LevelN true n69_T 6 n69_d6_10 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0x7501e7c02006c1a,0x802006c217ade6,0x80207e9f96fc1b,0x6dfc7edbf06c1a,0x6dd57381b2681b,0x881b06de72681b,0x6df30841b089ec,0x6c2306d7b06c23,0x28080a0237f41b,0x84020b42d00820,0x64190841907c1f,0x5c160a82006c1f,0x268210802006c20,0x7f8200842126820,0x8dff0802208022,0x842006c2008420,0x849a086002681b,0x8c218082208a01,0x6cfe2682308420,0x6c210882206c9a,0x268222682306e03,0x8c2326a0426821,0x80b0382208422,0x6c1b0960506c25,0x6c0e0381b06c0e,0x6c1b0a82a06c1b,0x76a078182506c25,0x82203091f60980c,0x6c1b07a090941b,0x6c0c0301b06c0c,0x6c1b0902406c1b,0x941b06c2582825,0x94258360c82c25,0x902308c2308c23,0x838230942508c24,0x19612844238420f,0x6d6168546585213,0x6c1f85c1f06c1b,0x849d07c190082d,0xb41b0b61806c65,0x864210682127802,0x8109f7dc2e0082d,0x35c808dc88400e,0x7b4020080b73c02,0x869fd27c9f7e1f4,0x5f16702cff0380e,0x2c6e09425701a8,0x8721b08c0b8640b]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_11 : List (List Nat) := [[w80,w140,w147,w179,w235,w274],[w140,w147,w179,w224,w235,w274,w282],[w140,w147,w179,w224,w274,w282],[w46,w140,w147,w179,w274,w282],[w18,w140,w147,w179,w235,w274,w282],[w21,w140,w147,w179,w235,w274,w282],[w7,w147,w179,w235,w274,w282,w299],[w7,w147,w179,w235,w274,w299],[w105,w179,w235,w274,w282,w299],[w72,w147,w179,w235,w274,w282,w299],[w77,w147,w179,w235,w274,w282,w299],[w147,w179,w235,w274,w282,w299,w301]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_11 : LevelN true n69_T 6 n69_d6_11 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0x8c020940202c02,0x8c0b08c2309425,0x80202c230080d,0x8ca12842308c23,0x2ca2705a95f568,0x87c1f001dd87a1d,0x7c190641f07c1b,0x19465194650841a,0x7241e08e2102e20,0x4b9de761d600028,0x88e2207c00001e8,0x801f07df089624,0x81f90681a06820,0x80651942a819fe,0x89a067261183020,0x7a1d86c390e627,0x8a81e066298a01e,0x781e0641e0662b,0x427728200781e,0x5e94bddf765d7,0x681a0682008001,0x802981dff081fa,0x8720772a1283420,0x4de0194650a61e,0xa865084a707c19,0x5de102e2c6d41b,0x8dc20841a084a9,0x6c278b4230941b,0x34240900c0301b,0x941b2a8aa0080c,0x94258c22f8b825,0x300e08c2509024,0x19e328c4ab2ac02,0x22088094678cc25,0x8da350942309634,0x641f8dc1f0941f,0x942d8ea398e025,0x8409e0840c8ec25,0xba3d0b4020963c,0x80d030020300d]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_12 : List (List Nat) := [[w80,w147,w179,w235,w274,w282,w299],[w82,w147,w179,w235,w274,w282,w299],[w82,w147,w179,w235,w274,w282],[w147,w179,w224,w235,w274,w282,w299],[w147,w179,w224,w274,w282,w299],[w46,w147,w179,w274,w282,w299],[w147,w179,w229,w235,w274,w282,w299],[w18,w147,w179,w235,w274,w282,w299],[w147,w179,w233,w235,w274,w282,w299],[w147,w179,w233,w274,w282,w299],[w147,w179,w233,w274,w282],[w51,w147,w179,w274,w282,w299]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_12 : LevelN true n69_T 6 n69_d6_12 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0x2be3e030230340c,0x940c0080c0300d,0x30028ba408fc0c,0x641f030250080e,0x841a0682d07c19,0x300d0300c03002,0x2262e82c0c09402,0x9040c0302d0300c,0x912430948922642,0x7c2507e469140c,0x641f0641f09a47,0x8460c0902492648,0x92e4a8c42a8c62f,0x43c001545515455,0x9364c0982690400,0x9401f93c1f9381f,0x68240902494a51,0x98268bc2806824,0x98190982609026,0x952530981909819,0x8ca3084a0d09024,0x44001160588c829,0x68240902490801,0x32558c02706824,0x9e560941907c27,0x19c1907c1909819,0x1d0740981f09819,0x94250942584c25,0x16c2516c5b16e33,0x642609a5793a3f,0x1d0251d0211d074,0x16d530945b0962d,0x1d02107c2607c1f,0x85209094741d074,0x7c5b8cc258b425,0x845b1d05b07c5b,0x7c1f8f85b8f45b,0x7c1f9601f1d074,0x1d0211d0210981f,0x2281f0942696426,0xa425096150948a,0x2b0252b0ac2b025,0x948a9688a22a40,0x2509c8a]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_13 : List (List Nat) := [[w147,w179,w235,w267,w274,w282,w299],[w21,w147,w179,w235,w274,w282,w299],[w147,w179,w235,w271,w274,w282,w299],[w147,w179,w235,w271,w274,w282],[w7,w147,w179,w182,w235,w274,w282],[w147,w179,w182,w235,w274,w282],[w7,w147,w179,w231,w235,w274,w282],[w7,w147,w179,w235,w270,w274,w282],[w147,w179,w235,w270,w274,w282],[w7,w105,w147,w179,w235,w274,w282],[w7,w105,w147,w179,w235,w274],[w7,w105,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_13 : LevelN true n69_T 6 n69_d6_13 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0xa0242cc2196c24,0xa0240325d97025,0x90a90841a0901a,0x8d0240902406821,0x90249682109a4e,0x9007094240901a,0x902a0900909024,0xa348582509024,0x7c340d02d0082d,0x841907c1907c21,0x54240942409019,0x60240a02409024,0x6c0d0902109024,0x6c0d0342597802,0x6c0d0080b0080d,0x641f0342d0347f,0xb41a0682107c19,0x9825f0080d03002,0x69c709c1f06465,0x80280a0280a01b,0x28280a0280a008,0x985c70a0280a01b,0x641f0b4020b402,0xa01b0a0280641f,0x8428060240a015,0x8282506c2506e08,0xa82a0380e06c1b,0x25c970966206c25,0x8e65992632388e,0x96616906719e0f,0x25c1b06c280a025,0x8e23a6799897]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_14 : List (List Nat) := [[w7,w72,w147,w179,w235,w274,w282],[w7,w77,w147,w179,w235,w274,w282],[w7,w147,w179,w235,w274,w282,w301],[w7,w147,w179,w235,w274,w301],[w7,w80,w147,w179,w235,w274,w282],[w7,w80,w147,w179,w235,w274],[w7,w147,w179,w224,w235,w274,w282],[w7,w147,w179,w224,w274,w282],[w7,w46,w147,w179,w274,w282],[w7,w147,w179,w229,w235,w274,w282],[w7,w18,w147,w179,w235,w274,w282],[w7,w147,w179,w235,w267,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_14 : LevelN true n69_T 6 n69_d6_14 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0x641f07c1b9a01f,0x6e6a0b41b9a41b,0x340c008020b66b,0x7226d9b01b72002,0x27c020365e0080b,0x802034250089f,0x966e2d4b503500,0x340d2da709bc25,0x32729c66d0366b,0x8c0c032739b423,0x94a1284020080b,0x2dcb72dc0d9b425,0x6e7607e759d00d,0x9dc1f0641907c1f,0x9e7a9e40d9e01b,0x14397c00081c9,0x682807e7c9ec1f,0x9fa7d0922f0a01a,0x99a638bdc90a028,0x9d2712d0b4a027f,0x9c19a0a8109c27,0x98001079ca06427,0xa01a0682800544,0xa02709c2709a30,0x99e648c1ca0a028,0xa0c1907c269d672,0x64260641909c0d,0xa2850901ba101f]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_15 : List (List Nat) := [[w7,w21,w147,w179,w235,w274,w282],[w105,w147,w179,w202,w235,w274,w282],[w147,w179,w202,w235,w274,w282],[w105,w133,w147,w179,w235,w274,w282],[w105,w139,w147,w179,w235,w274,w282],[w139,w147,w179,w235,w274,w282],[w72,w105,w147,w179,w235,w274,w282],[w77,w105,w147,w179,w235,w274,w282],[w105,w147,w179,w235,w274,w282,w301],[w105,w147,w179,w224,w235,w274,w282],[w105,w147,w179,w224,w274,w282],[w46,w105,w147,w179,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_15 : LevelN true n69_T 6 n69_d6_15 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0x841a0901a06828,0x940e0368706e86,0x940e0380e81402,0x8140e0080c0080e,0x380e2e42503a62,0x7c2d0380e0382d,0x681a0841f06419,0x38020380e0382d,0x2e8baa268802c02,0x19c670a42907c19,0xa28250a82a0941a,0x1c2a0942a0a80e,0xb421008090902a,0x7c02008210b68b,0x802a0941f06419,0xa82a0a8170582a,0xa8230a82a0942a,0x941fa301f0a82a,0x946707c1908e8d,0xb423a3c250b68e,0x2c0b0b40203802,0x7c1f0969007c0e,0x19c6719c1f06419,0xa423a480ea4467,0x114a200009231,0x682a07e94a4c1f,0x19c67082060a81a,0x99a638c6060a82a,0xe83a0e83aa5a95,0xa82aa62970a429,0xa4290a4190a419,0x9a320a4290a829,0x682a00515a2401,0xa82a07a070a81a,0x1445199e648ca07,0xa82a]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_16 : List (List Nat) := [[w18,w105,w147,w179,w235,w274,w282],[w21,w105,w147,w179,w235,w274,w282],[w147,w167,w179,w235,w274,w282],[w130,w147,w179,w235,w274,w282],[w147,w179,w191,w235,w274,w282],[w147,w179,w235,w274,w282,w288],[w147,w179,w192,w235,w274,w282],[w77,w147,w171,w179,w235,w274,w282],[w147,w171,w179,w235,w274,w282],[w77,w127,w147,w179,w235,w274,w282],[w127,w147,w179,w235,w274,w282],[w76,w147,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_16 : LevelN true n69_T 6 n69_d6_16 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0x19c1907c6719c1e,0xa80ea642569020,0x7c060a9c306823,0x2ecbb2ec1f01004,0x8040080401002,0x8402014bb01002,0xa682508c250681a,0x7c1f2ecbb07c25,0x8020140500803,0x681a06c0201404,0x142306e9b06c21,0x6cbc07cbc2f005,0x8bd07c2506c25,0x4010040100801,0x40103c0200401,0xa70230001f00801,0x2f41f274bd08c21,0x6e8d8d41f2f401,0x48122f82506c25,0x7c120081200812,0x812008be2f8be,0x841a084bf2fc14,0x6c2506c1f04c1a,0x8238d8c007c25,0x8140501400814,0x80205014048c0,0x441f0841a06823,0x7cc0300c03001f,0x200090942d304c1,0x20080940a27821,0x9a8252008009421,0x7c250080802002,0x7c19064250641f,0x94230080902002,0x229e020800969d,0x6c2d06c0820080,0x7c020240900807,0x24080081f06419,0x242306e9f06c02,0x8e0c23082106c09,0x942d06cc23081b,0xb6a106c2d096a0,0xb41f0641907c15,0xb415284180b417,0xa1284a128415]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_17 : List (List Nat) := [[w77,w147,w179,w235,w274,w282,w290],[w147,w179,w235,w274,w282,w290],[w3,w147,w179,w235,w274,w282],[w77,w147,w179,w186,w235,w274,w282],[w147,w179,w186,w235,w274,w282],[w77,w147,w235,w274,w282,w301],[w144,w147,w179,w235,w274,w282,w301],[w144,w147,w179,w235,w274,w282],[w107,w147,w179,w235,w274,w282,w301],[w107,w147,w179,w235,w274,w282],[w80,w147,w235,w274,w282,w301],[w147,w179,w224,w235,w274,w282,w301]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_17 : LevelN true n69_T 6 n69_d6_17 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0x81a0b4180b42d,0x941b0941ba3e39,0x58020580205816,0x641f2b4ad314c5,0x5802314c50641f,0x941b0b41706002,0x7ca105c2d06c25,0xb4150b41f06419,0x3189f27c9f27c16,0xb4020682d0b416,0x941b0941b0849e,0x68c60600208e3a,0x60183181806002,0x642307c1806023,0x81f07c2306419,0x318150b40206016,0xa78c6318ae2b8c6,0xb4020082e0b82d,0x681a0b4230b42d,0x27c9f9ae190689f,0x27c1a0682d27c9f,0x80b0082d00802,0x6c1b0b66e0b40e,0x2cf502c1b0080d,0x7c190641f0080b,0x80b0841a0681b,0x2c0b02c1b03802,0x6e3c7141b5fc1b,0x2c020b402a8ea2,0x382d0966f0b40b,0x80e0380203025,0x682507c190641f,0x8020380e0841a,0x5ac0e0380b09402,0x9425094256b025,0xa96a40380e9c26c,0xb82e0b6a631cc7,0x80200802a9c2d,0x322a9aa26d08c02,0xb402008a1284c8,0xaaeaa000000b802,0x7c2eab01f0b41f,0x1a0841907c19]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_18 : List (List Nat) := [[w147,w179,w224,w274,w282,w301],[w46,w147,w179,w274,w282,w301],[w147,w179,w229,w235,w274,w282,w301],[w18,w147,w179,w235,w274,w282,w301],[w147,w179,w234,w235,w274,w282,w301],[w147,w179,w235,w267,w274,w282,w301],[w21,w147,w179,w235,w274,w282,w301],[w147,w179,w235,w272,w274,w282,w301],[w147,w179,w235,w272,w274,w282],[w80,w147,w172,w179,w235,w274,w282],[w147,w172,w179,w235,w274,w282],[w80,w126,w147,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_18 : LevelN true n69_T 6 n69_d6_18 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0x43ea29c61b00102,0x2ada9143,0x9f00000,0xab8010baa8002a8,0x27eb107eb007eaf,0x27c1aaceb227c9f,0xb8000001a27c1a,0xb8000b82e0042e,0x40c2e0642e0642e,0x51110a8e7287001,0x4010049f006a5,0x27c9f27ea9006a9,0xb8010041a27c1a,0x48020082d05002,0xb81907c2e00813,0xad01f0b8140b802,0xb4180602d00ab5,0x8170580205802,0xac82d0b40206821,0xb49f27c1806002,0x27c210941b0941b,0x54150540205402,0x27c210641f0641f,0x54170b49f27eb3,0x609f0080200815,0x942d27c2127c9f,0x2beb608c0ca980d,0x300c0940e03402,0x942508c2530cc3,0x7c250080c03002,0x7c19064250641f,0x80c0941a06821,0x30c020342503002,0xadc0c032a60300c,0xb41b030c330eb8,0x2303402]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_19 : List (List Nat) := [[w126,w147,w179,w235,w274,w282],[w80,w147,w173,w179,w235,w274,w282],[w80,w147,w175,w179,w235,w274,w282],[w147,w175,w179,w235,w274,w282],[w80,w147,w179,w224,w235,w274,w282],[w80,w147,w179,w224,w274,w282],[w46,w80,w147,w179,w274,w282],[w18,w80,w147,w179,w235,w274,w282],[w21,w80,w147,w179,w235,w274,w282],[w147,w179,w235,w250,w274,w282],[w38,w147,w179,w235,w274,w282],[w147,w179,w235,w258,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_19 : LevelN true n69_T 6 n69_d6_19 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0x80d0340202c1b,0x681b07c190641f,0x80d030020841a,0x8c1b310c40340d,0x58af07c12aeab9,0x5802284a10b6a7,0x941b286bb28402,0x28402084a10941b,0x7c0205c1728417,0x8150b41f06419,0x80205c17058a1,0x5ea705c1728417,0x8ca1286bc28421,0xb6bd07ca1284a1,0x681f0641907c1f,0x8ebe000020b421,0xaa2b9452b74b8af,0x2841fb02bf07c00,0x286bb0681a068a1,0xb067487400002bc,0xa100000,0x4af00000aa000,0x2bc19284a1b0ec2,0x4af2bcaf2bc19,0xae12f2bcaf000af,0x68a1006a9ae915,0x9d61e004012841a,0x401aa401004a1,0x581907c12284a1,0x7cd507c16008a1,0x358d607c60354d5,0xb402094029dc25,0x14d50101a358d5,0x641f354d5358d5,0xb102508c1902408,0x6c2d0086107c25,0x36005010d735c02,0x640902019068d7,0x35cd708c1bb141b,0x6e43360d835c1f,0x35c1f35cd807cd7,0x28c1f0002d0b400,0x941b0941b,0xa300000000a3,0x28c000001f,0xb4000b40010000,0x8100080000000,0x1f28ca300000,0x4020000200000,0xb6c60b423]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_20 : List (List Nat) := [[w147,w235,w258,w274,w282],[w147,w179,w235,w274,w282,w307],[w147,w179,w235,w274,w307],[w53,w147,w179,w235,w274,w282],[w53,w147,w179,w235,w274],[w147,w179,w224,w250,w274,w282],[w38,w147,w179,w224,w274,w282],[w147,w179,w224,w258,w274,w282],[w147,w224,w258,w274,w282],[w41,w147,w224,w274,w282],[w147,w179,w224,w274,w282,w307],[w147,w179,w224,w274,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_20 : LevelN true n69_T 6 n69_d6_20 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0x28ca328ca307ca3,0x10040b202d0b6c7,0xa46789122010040,0x28ca3100a3,0x28ca328ca3100a3,0x28c1f28ca328ca3,0x28c00000a328ca3,0x100400b6ca0b6c9,0x9162107c3c10040,0x96ccb2c1ba4a79,0x7c3cb3acd0941b,0xb402af844aa844,0x7c3c0f0450b402,0xf03c0f03c0f03c,0xf0140f01206845,0x5819114450f045,0x45c4407ca906019,0xf03c0f03c11155,0x114451144507c3c,0xb52d3b4ad1b42cf,0x7c3c1103c0f044,0xb54441144411444,0xf03c1143cb5844,0xf03c1143c0f03c,0x1143c0f03c0f03c,0xb40206c250941b,0x50120f43d0082d,0x60160641a0f43e,0x8c3d07cb307c19,0x11aab118239ea46,0xf43d0f43d0f823,0xf83d07c1f0f43d,0x8ed708c3d0f83e,0xf44608ed911ad8,0xf43e0f43d0f43d,0x559181183d0f43e,0xf43d0f41f0f446,0x1183e0f83e0f83d,0x1183e1183d1183d,0xf43d0f43e0f43e,0x7eda07c1f07c3d,0x9f648358d607c71,0xb6c004680007c1f,0x354d5b68d810842,0x641f07eddb701f,0xb7e4fb78190681a,0x562e00005f07e94,0x681a064d6b6800,0x7ee29f2e189419,0x924d83601f07eda,0x7c1fb901fb8e7e,0x7c1f35cd710c43,0x56519002e6b941f,0x5611ab9ee307c00,0x2e8,0x1f0001f,0x400000000040,0x28c00002c1002ad,0x7c1fbaae907ca3,0,0xb02ecac2eb06400,0x7ee407c1f07c1f,0x10040bc2efbbaed,0xa567f92a2610040,0x28ca328c0000000,0x7ef2bc41f07c1f,0x102f31001f07c1f,0xbdaf5bd0a300000,0x4010040102f7,0x100000000000000,0,0x7c1f0000000000,0x294a5294a507c1f,0x3b0eca5a8092e27,0x7c1f07c1f07c01,0xb70a5294a52941f,0xbe297a064c8a01f,0xbf2fb9f24fbeaf9,0x7c1fbc41fba6fd,0xb0844ab84411044,0xf03cbf800ac000,0xc02ff07c1f07c1f,0x1144511445bfc3e,0x7ca70681906819,0x7c1f1115a47044,0x1144507c1f07edd,0xc1303c0b0111445,0x7eea07c44c1b05,0x1101f07c1f112f2,0x110451104411444,0xf03c0f30811307,0xf045117000f81f,69]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_21 : List (List Nat) := [[w53,w147,w179,w224,w274,w282],[w53,w147,w179,w224,w274],[w147,w179,w235,w252,w274,w282],[w36,w147,w179,w235,w274,w282],[w147,w179,w235,w259,w274,w282],[w147,w235,w259,w274,w282],[w48,w147,w179,w235,w274,w282],[w147,w148,w179,w235,w274,w282],[w142,w147,w179,w235,w274,w282],[w147,w179,w183,w235,w274,w282],[w147,w179,w235,w268,w274,w282],[w147,w179,w235,w267,w274,w278,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_21 : LevelN true n69_T 6 n69_d6_21 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0xc2c00c2a94c2625,0x6819116ff002c0,0xb941f3bc1f0641a,0x7c1fa628293629,0xb0c46abc4611846,0xc02ff07c1f0f43d,0xf83e0f81f07c1f,0x11b0fc3b0dc303e,0x1170007c46c4710,0x474460f83e0f83d,0x7c1f07c1f1195b,0xf83e0f83e07ee6,0x7c1f1181f07c46,0xf8461183e11846,0x982607c3d0f43d,0x8cb02c01f0a426,0x982d0082500825,0x98050980407c1f,0x682107c260981f,0x640d030190941a,0x81b0b4020781f,0x681b09c0501027,0x640d030190841a,0x8c1b2e0b809c27,0x442d0b41109c1f,0x941b0941b0b81f,0x7c110b8110b811,0xb8110b41133011,0x813008110b411,0x682107c2e0b81f,0x5002008110b41a,0xb82e0b82e07c2e,0x33021c4c2d0b712,0x8e8395423084cc,0x7c2e0442e0b82e,0xb82e0b82e0b82e,0x330210b81f0b82e,0xb8110b82e0b4cc,0x941b3302133023,0x82d0b40206c25,0x4012a40f2a41f,0x5c16064b307ca9,0x3bc213bca907c19,0x2a4a907cef2a421,0x7c263bc2307ca9,0xa1025094210a429,0x10290082d09402,0x941a068210a405,0xa41f038190640b,0x81b0b40209c1f,0x781f014040781e,0x2c210681a06c1f,0x7c1e0780e06419,0x781b9582106c1e,0x6c1e07c1e07c1f,0x4c1f04c2506c25,0x4c130b413350af,0x681a0841100802,0x7c0204c120082d,0x842506c1f2ccaf,0x2cc25c542106f14,0x2cc2d0082d0081f,0x4b3004b303c1f,0x7cb32cc1f29cb3,0x6419054a907cb3,0x971608c2129c18,0x240a3172cc21]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_22 : List (List Nat) := [[w147,w179,w235,w274,w278,w282],[w179,w235,w267,w274,w278,w282],[w179,w235,w274,w278,w282],[w23,w147,w179,w235,w267,w274,w282],[w23,w147,w179,w235,w274,w282],[w23,w179,w235,w267,w274,w282],[w23,w179,w235,w274,w282],[w147,w179,w235,w267,w274,w281,w282],[w147,w179,w235,w274,w281,w282],[w21,w147,w179,w235,w267,w282],[w21,w147,w149,w179,w235,w274,w282],[w147,w149,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_22 : LevelN true n69_T 6 n69_d6_22 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0x2c4211795f0945e,0x902409024094b1,0x9685090230942a,0x90240b40209402,0x641f0641f0941f,0x24240202406425,0x301a0931709024,0x8c5ec605e0680d,0x90242c4212c423,0xc582809023c6421,0x8c240902409028,0x17821178b117824,0x178251782417824,0x902317ab417b1a,0x84242c4242c424,0x8f1c2c4252c71b,0x9024090b1084b1,0x90240902409024,0xc581b09024a1424,0x6c2d0082006c23,0xa01f0641907c02,0x340c0682802408,0x6c4806d201201a,0xa0280a0212c8b2,0xa0230a25b06c28,0xc744809024c5828,0x2c8212c82308c48,0xa0280a0230a028,0xc78480a0230a028,0x84b22c81b1201b,0x96c280a0280a028,0x84482c8480a028,0xad4480a0480a048,0xa0b20a02808c48,0x2c8212c8230a0b2,0xc77180a0280a028,0x542d27c020b415,0x54f30941b0941b,0xb4150b41527c15,0x641f0641f27c9f,0x27c9f0081700815,0x84210600200815,0xc5c1a0680205417,0x841a0682308c23,0x842ac831f08025,0x94210942408c1a,0x9402a18250a82a,0x7c190641f0082d,0x680b0a8090202a,0xa82a0a82a0381a]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6_23 : List (List Nat) := [[w21,w141,w147,w179,w235,w274,w282],[w141,w147,w179,w235,w274,w282],[w21,w147,w179,w184,w235,w274,w282],[w21,w147,w184,w235,w274,w282],[w147,w179,w184,w235,w274,w282],[w147,w184,w235,w274,w282],[w21,w147,w177,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_23 : LevelN true n69_T 6 n69_d6_23 :=
  levelStep_fast (nl := 560) (nx := n69_x5) (hintWords 1024 6 [0x2a722c842106c2a,0xa01b0842106821,0x6c1f0081b0b402,0x7c1f06c1906419,0x801b0240808020,0x6c0e0681a02cf6,0x9702006c2008021,0x5c2d05c200801b,0xc8421c7c2128402,0x2a0a80840205c17,0x284a1284a108421,0x28421284a1084a1,0x5c2d0b417284a1,0xb4170941b0941b,0x284170b4172a017,0x284170b41728417,0x81707c190641f,0x8170580205402,0xb723284a1284a1,0x84a82a021c902d,0x9762c284a1284a1,0xb4a82a021a6687,0x2841728417284a1,0x284a8284a1284a1,0x2a0212a021284a8,0x284a1284a1284a1,0x5ca1c8821c8021,0x84213d0f4084a1,0x5c213181631815,0x318c6084c631817,0xc6]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6 : List (List Nat) := ((((n69_d6_0 ++ (n69_d6_1 ++ n69_d6_2)) ++ (n69_d6_3 ++ (n69_d6_4 ++ n69_d6_5))) ++ ((n69_d6_6 ++ (n69_d6_7 ++ n69_d6_8)) ++ (n69_d6_9 ++ (n69_d6_10 ++ n69_d6_11)))) ++ (((n69_d6_12 ++ (n69_d6_13 ++ n69_d6_14)) ++ (n69_d6_15 ++ (n69_d6_16 ++ n69_d6_17))) ++ ((n69_d6_18 ++ (n69_d6_19 ++ n69_d6_20)) ++ (n69_d6_21 ++ (n69_d6_22 ++ n69_d6_23)))))
theorem n69_l6 : LevelN true n69_T 6 n69_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n69_l6_0 (LevelN_append n69_l6_1 n69_l6_2)) (LevelN_append n69_l6_3 (LevelN_append n69_l6_4 n69_l6_5))) (LevelN_append (LevelN_append n69_l6_6 (LevelN_append n69_l6_7 n69_l6_8)) (LevelN_append n69_l6_9 (LevelN_append n69_l6_10 n69_l6_11)))) (LevelN_append (LevelN_append (LevelN_append n69_l6_12 (LevelN_append n69_l6_13 n69_l6_14)) (LevelN_append n69_l6_15 (LevelN_append n69_l6_16 n69_l6_17))) (LevelN_append (LevelN_append n69_l6_18 (LevelN_append n69_l6_19 n69_l6_20)) (LevelN_append n69_l6_21 (LevelN_append n69_l6_22 n69_l6_23)))))
def n69_x6 := toC16 n69_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len6 : 283 = n69_d6.length := by decide +kernel
def n69_d7_0 : List (List Nat) := [[w147,w179,w220,w235,w274,w282],[w66,w147,w179,w235,w274,w282],[w132,w147,w179,w235,w274,w282],[w92,w147,w179,w235,w274,w282],[w138,w147,w179,w235,w274,w282],[w102,w147,w179,w235,w274,w282],[w140,w147,w179,w235,w274,w282],[w147,w179,w235,w274,w282,w299],[w7,w147,w179,w235,w274,w282],[w105,w147,w179,w235,w274,w282],[w72,w147,w179,w235,w274,w282],[w77,w147,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l7_0 : LevelN true n69_T 7 n69_d7_0 :=
  levelStep_fast (nl := 283) (nx := n69_x6) (hintWords 512 7 [0x804f9010080402,0x94582c7d0080402,0x3f44afc128ac56fb,0x804027c8080425,0x80402158080402,0x3fc0402013f80402,0x7c4a1916064581f,0x94342b0d0ae0300,0x41e0d0512c120702,0xb0562c854261025,0xae1c2c868b2190b,0x3e4040201008570f,0x6492192487c3602,0x130344c8886c3f10,0x45a2b140dc4e241a,0x472371a8c86e3117,0x804f901008051d,0x130371e249243602,0xa421b9006e3e4c,0x80402010080402,0x1264722010080402,0x1264c4992c90924c,0x643219264a09927,0xc3e1f9487c0403,0x17c3e1f0c87c3202,0x7c3f2a0f868be1a,0xe581f0f87e561f,0x6432190c80c36fa,0x17cbe5f0d87c3219,0x4bc372e9686c425f,0x7c32030c8640730,0xe62031080cbe03,0x6432190c87c3332,0x8432190c8643e19,0x1832190c97c425f,0x80c1f0fccc3e02,0x68e21f0f8643e19,0x7c3e1f9a07c3471,0x940d360f87c3f35,0x6432190f8640d1e,0x1c4e271388843219,0x4e84b3912ce26e25,0x18e2060c8183206,0x7c333c034ec0c21,0x6432190c8643219,0x1c44271108643e19,0x4fa7a0203868341a,0xa82078886e813f,0x64c2193087c3602,0x50c361aa10683e21,0x526901ba3d1a8b44,0x1c36fb03d32974a,0x68341a10984c21b,0x53a9a1ba1068341a,0x840e6103d429e1b,0x1ea2070d01c3407,0x68c21a308683552,0x68341a30884c221,0x54c040a0d068341a,0x7c4a02054084b54,0x683e210c9803260,0x96af56aa8943542,0x2a3e250556ab358,0x6a841a12980c021,0x96b95b0d068341a,0x841460055784b5d,0x2abe0a0d028340a,0x68c01a300683560,0x68341a30084c021,0x2def620d86ac21a,0x4503766b2d92c602,0x783e1b0100ace0b,0x5aad2190f0643368,0x6ad820a186ed61f,0x5c2df6eb6868401a,0x2c36fc05be2e223,0x6e71370f07a5a1b,0x5cee55cad880414d,0x78177111d883774,0x2eec0b1002eea0b,0x5eef5791182ef177,0x5f43c23be078401e,0x941820bf080461e,0x5384a26134b81920,0x5cee425120904824,0x3e04b8112e02ff74,0x901982060981981,0x30198406033060c,0x81905128081985,0x984826c4e230f86,0x7f1a26c609b178a,0x983e250c89b1f8e,0x6484824c88672019,0x943424ca64c4824,0x6f00f7bf8684958,0x6f2d9501035eb62,0x644e1f0d8081b19,0xa2901b0fe5c3227,0x602ff99cc068501a,0x9c360d0dbf41af6,0xa050281406e7227,0x66f3580bfd88375d,0xa01b9d0689c1b9c,0x6841ba0cf8373c0d,0x6944e2813e9347a2,0x6a451a813e9c4fa6,0x6a8040e7b6044a28,0x7c4a02074204bab,0x943fac0c8a43229,0x6bb5a1a150685555,0x3a4225073d6e223,0x53e7425148a6612f,0x5c4475e128a85550,0xa41d9ccde6b0225,0x3b600e1503b5e0e,0x6cf64230703b620e,0x6d45223da0a45429,0xa855b6150a84629,0x7c3e1fdb87c3e1f,0x804020106405b8,0x7c349d0d2743e1f,0x7c3fba0f87c3fb9,0x6404020100b761f,0x27442190c864321f,0xb5f9dc15d4429d,0x80402010640402,0x80402010080402,0x6432190c8643e19,0x27442190f8643219,0xb77bbc888b53a21,0xb4041a016ff7d02,0x7c42194f0653c1f,0x70b83c0168080402,0x80402e2f13862d,0x6834214f2784202,0xb619ec1dd8341a,0x680402010080402,0xb8c02010080402,0x278349e0d0680402,0x68349e10a78421a,0x341a]) n69_cfg n69_l6 n69_len6 rfl (by decide +kernel)
def n69_d7_1 : List (List Nat) := [[w147,w179,w235,w274,w282,w301],[w80,w147,w179,w235,w274,w282],[w147,w179,w224,w235,w274,w282],[w147,w179,w224,w274,w282],[w46,w147,w179,w274,w282],[w147,w179,w229,w235,w274,w282],[w18,w147,w179,w235,w274,w282],[w147,w179,w235,w267,w274,w282],[w21,w147,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l7_1 : LevelN true n69_T 7 n69_d7_1 :=
  levelStep_fast (nl := 283) (nx := n69_x6) (hintWords 1024 6 [0x802008fe00802,0x27d514ec2e0b931,0x67d845e17757c9f,0x4142d721c76c5a0,0x802729c94642d,0x802008020082e,0x8027180200802,0x9cb0080200802,0x27c2e735cc72c02,0xb9d00b9cf7382e,0x7c2d0642e07dd1,0x74c9f27dd20642e,0x689f755d427c9f,0x8020689f70c2d,0xb5d7759140b402,0x9cb009d976108,0x64af064af07c2d,0x68a17002d07dda,0x802771db068a1,0x4c8020080200802,0x284a15493c2bcaf,0x689a16157908d60,0x8020080200823,0x8020080228402,0x802009cb00802,0x77caf284af779dd,0x284232bde02bc23,0x42400284a1784a1,0x7881f07c1f00122,0x7c1907c1f78c1f,0x7c190641906419,0x6217a0681a0681a,0x7901f008006c9a3,0x81f008007941f,0x64190000007c1f,0x7c1900000,0x73000068000001a,0x64190681977400,0x7c1f07c1f06419,0x7c1f07c1f79de6,0x6419064197a5e8,0x6419064190641a,0x641f064190641f,0x1a0681a06819,0x7adea07c0048d0a,0x5ec1a0681a0681f,0x7b5ec001b369189,0x68000001f7b800,0x1cd0001a00000,0x7bc1f06419065de,0x681a7c9f107df0,0x6419064190681a,0x4190640106419,0x64190641a06419,0x68014910b00419,0x6958a5f01a0681a,0x41a0041a005b4,0x681a069df005ce,0x7c114950c0441a,0x7df407df307c1f,0x64190641f0641f,0x8c213bcef08419,0x7c02044236998b,0x7c02045f607df5,0x44190441f07c02,0x4421044ef04419,0x641f06423045cf,0x68ef068ef07c1f,0x6419064197dc1f,0x6419064190641f,0x641907c1906419,0x7c1f3bc213bc23,0x7e41f07c1f7e01f,0x7c1f7e81f00813,0x7c1907c1900813,0x7c1a29c1a29c1f,0x4341306419065fb,0x64190641904d26,0x84a729c2107c19,0x64136d5a76317d,0x29c1307c1904c19,0x780137401308413,0x64190641907c19,0x64190641907c19,0x54a7084a708419,0x2ccb30841549d0e,0x7f9fd7f14308c21,0x8e0380a01801ff,0x8c1a0681a06955,0x54b3054236a191,0x56058100205421,0x541a055c008c02,0x8c23055d20541a,0x2cc1f084192cc1f,0x2cc1a2cc1a06819,0x68b3084b308c1a,0x681a0681a06a06,0x681a8181a0681a,0x560218220752021,0x8320b0081782a09,0x83c1770c2183a0d,0x64a907c2100802,0x8181a07c21064a9,0x43c170681a0681a,0x84a92a42105d28,0x5841a0681a0681a,0x2a4176d9a96497e,0x68170681708417,0x681a7841774c17,0x2a421068a9068a9,0x681a8181a2a421,0x1a0681a]) n69_cfg n69_l6 n69_len6 rfl (by decide +kernel)
def n69_d7 : List (List Nat) := (n69_d7_0 ++ n69_d7_1)
theorem n69_l7 : LevelN true n69_T 7 n69_d7 := (LevelN_append n69_l7_0 n69_l7_1)
def n69_x7 := toC16 n69_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len7 : 21 = n69_d7.length := by decide +kernel
def n69_d8_0 : List (List Nat) := [[w147,w179,w235,w274,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l8_0 : LevelN true n69_T 8 n69_d8_0 :=
  levelStep_fast (nl := 21) (nx := n69_x7) (hintWords 512 7 [0x6432f7013d9ea02,0x3f1f6fa0d069f2f8,0x9fe020c809fcfd,0x408050101400041a,0x41a0a190d0660903,0x6a121a840660e19]) n69_cfg n69_l7 n69_len7 rfl (by decide +kernel)
def n69_d8 : List (List Nat) := n69_d8_0
theorem n69_l8 : LevelN true n69_T 8 n69_d8 := n69_l8_0
def n69_x8 := toC16 n69_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len8 : 1 = n69_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 9 :=
  lowSearch n69_B n69_l8 (by decide +kernel)

def n70_T : Nat := 0x155a0cca3ffa0cc
def n70_R : List Nat := [0,1,2,3,4,5]
def n70_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,2,10),(4,0,16),(5,17,49)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s0 : SliceProp true n70_R n70_T (0xffffffff00000000,9,[0,1,2,3,4],false) :=
  mkSlice (w := 32) n70_B n69_B n69_L (by decide +kernel)
def n70_Z : List SliceD := [(0xffffffff00000000,9,[0,1,2,3,4],false)]
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by
  simp only [n70_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n70_s0
def n70_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(0,[]),(0,[(0,2,3)]),(0,[(3,2,3)]),(0,[(1,2,4)]),(0,[(3,2,4)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)])]
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[],[2,3,6,13,15,16,17,19,24,25,31,35,45,47,52,56],[0,1,4,5,9,10,11,12,14,26,27,28,30,49,51,55])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [4,8,64,0x2000,0x8000,0x10000,0x20000,0x80000,0x1000000,0x2000000,0x80000000,0x800000000,0x200000000000,0x800000000000,0x10000000000000,0x100000000000000]
def n70_QM : List Nat := [1,2,16,32,0x200,0x400,0x800,0x1000,0x4000,0x4000000,0x8000000,0x10000000,0x40000000,0x2000000000000,0x8000000000000,0x80000000000000]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d9_0 : List (List Nat) := [[w147,w179,w235,w274,w282,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l9_0 : LevelN true n70_T 9 n70_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x4138d00030b289,0x5134910c340f082,0x595104104104104,0x81f79d71b699617,0x8a1145104104104,0x1042089071e3186,0xa279a5104104104,0x104104104104104,0x104104]) n70_cfg (LevelN_nil true n70_T 8) rfl rfl (by decide +kernel)
def n70_d9 : List (List Nat) := n70_d9_0
theorem n70_l9 : LevelN true n70_T 9 n70_d9 := n70_l9_0
def n70_x9 := toC16 n70_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len9 : 1 = n70_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_L : LowN true n70_R n70_T 10 :=
  lowSearch n70_B n70_l9 (by decide +kernel)


def raw : Nat := 96159767843545292
def wit : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [16, 13]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n70_T) (V := 12) (p0 := 2) (p1 := 10) (p2 := 15) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n70_B n70_L h hlt

end PEqualNP.Outside.V_meta_127315__k12

theorem PEqualNP.Outside.V_meta_127315__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (96159767843545292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (96159767843545292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127315__k12.upper, PEqualNP.Outside.V_meta_127315__k12.lower⟩
