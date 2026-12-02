import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127781__k13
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


def w0 : Nat := 0x2a2a2a2a

def w1 : Nat := 0xaaaaaa0a

def w2 : Nat := 0xaaaaaaaa

def w3 : Nat := 0xcccccccc

def w4 : Nat := 0xf0f0f0f0

def w5 : Nat := 0xa0000000a

def w6 : Nat := 0xc0000000c

def w7 : Nat := 0x2a0000002a

def w8 : Nat := 0xaa000000aa

def w9 : Nat := 0xcc000000cc

def w10 : Nat := 0xccaaaaaaee

def w11 : Nat := 0xf0000000f0

def w12 : Nat := 0xf0aaaaaafa

def w13 : Nat := 0xfc000000fc

def w14 : Nat := 0xc0c00000c0c

def w15 : Nat := 0xcccc0000cccc

def w16 : Nat := 0xf0f00000f0f0

def w17 : Nat := 0xfcfc0000fcfc

def w18 : Nat := 0xffcc0000ffcc

def w19 : Nat := 0xfff00000fff0

def w20 : Nat := 0xa000a000a000a

def w21 : Nat := 0xc000c000c000c

def w22 : Nat := 0x22002200220022

def w23 : Nat := 0x2a002a002a002a

def w24 : Nat := 0x88008800880088

def w25 : Nat := 0x8a008a008a008a

def w26 : Nat := 0xa000a000a000a0

def w27 : Nat := 0xaa000a00aa000a

def w28 : Nat := 0xaa00aa00aa00aa

def w29 : Nat := 0xcc00cc00cc00cc

def w30 : Nat := 0xcc00ccaaeeaaee

def w31 : Nat := 0xee00ee00ee00ee

def w32 : Nat := 0xf000f000f000f0

def w33 : Nat := 0xf000f0aafaaafa

def w34 : Nat := 0xfa00fa00fa00fa

def w35 : Nat := 0xfc00fc00fc00fc

def w36 : Nat := 0xff000000ff0000

def w37 : Nat := 0xff00cc00ff00cc

def w38 : Nat := 0x808080808080808

def w39 : Nat := 0xa0a0a0a0a0a0a0a

def w40 : Nat := 0xa0a0aaa0a0a0aaa

def w41 : Nat := 0xc0c0c0c0c0c0c0c

def w42 : Nat := 0xf000f000f000f00

def w43 : Nat := 0xf0c0f0c0f0c0f0c

def w44 : Nat := 0xf0f0f000f0f0f00

def w45 : Nat := 0xf0f0f080f0f0f08

def w46 : Nat := 0xf0f0f0f0f0f0000

def w47 : Nat := 0x1010101010101010

def w48 : Nat := 0x1100110011001100

def w49 : Nat := 0x2222222222222222

def w50 : Nat := 0x222222aa222222aa

def w51 : Nat := 0x2a2a2a2a00000000

def w52 : Nat := 0x2a2a2a2a2a2a2a2a

def w53 : Nat := 0x3000300030003000

def w54 : Nat := 0x3030303030303030

def w55 : Nat := 0x3030303032323232

def w56 : Nat := 0x3030303230303032

def w57 : Nat := 0x303030ba303030ba

def w58 : Nat := 0x3300330033003300

def w59 : Nat := 0x3333330033333300

def w60 : Nat := 0x3f3f3f003f3f3f00

def w61 : Nat := 0x3f3f3f303f3f3f30

def w62 : Nat := 0x4444444444444444

def w63 : Nat := 0x4f444f444f444f44

def w64 : Nat := 0x5000500050005000

def w65 : Nat := 0x5050505050505050

def w66 : Nat := 0x5500550055005500

def w67 : Nat := 0x7777777077777770

def w68 : Nat := 0x8888888888888888

def w69 : Nat := 0x888888aa888888aa

def w70 : Nat := 0x8a8a8a8a8a8a8a8a

def w71 : Nat := 0x8f8f8f888f8f8f88

def w72 : Nat := 0xa0a0a0a0a0a0a0a0

def w73 : Nat := 0xa0a0a0aaa0a0a0aa

def w74 : Nat := 0xa0f0a0f0a0f0a0f0

def w75 : Nat := 0xa2a2a2a2a2a2a2a2

def w76 : Nat := 0xa8a8a8a8a8a8a8a8

def w77 : Nat := 0xaa00aa00aa00aa00

def w78 : Nat := 0xaa0aaa0aaa0aaa0a

def w79 : Nat := 0xaa22aa22aa22aa22

def w80 : Nat := 0xaa88aa88aa88aa88

def w81 : Nat := 0xaaa0aaa0aaa0aaa0

def w82 : Nat := 0xaaaaaa00aaaaaa00

def w83 : Nat := 0xaaaaaa0aaaaaaa0a

def w84 : Nat := 0xaaaaaa22aaaaaa22

def w85 : Nat := 0xaaaaaa80aaaaaa80

def w86 : Nat := 0xaaaaaa88aaaaaa88

def w87 : Nat := 0xaaaaaaa0aaaaaaa0

def w88 : Nat := 0xaaaaaaaa00000000

def w89 : Nat := 0xaaaaaaaa00880088

def w90 : Nat := 0xaaaaaaaa00a000a0

def w91 : Nat := 0xaaaaaaaa0a0a0a0a

def w92 : Nat := 0xaaaaaaaa22222222

def w93 : Nat := 0xaaaaaaaa80808080

def w94 : Nat := 0xaaaaaaaa88888888

def w95 : Nat := 0xaaaaaaaaa0a0a0a0

def w96 : Nat := 0xaaaaaaaaaaaaaaaa

def w97 : Nat := 0xaeaeaeaeaeaeaeae

def w98 : Nat := 0xaf00af00af00af00

def w99 : Nat := 0xafaaafaaafaaafaa

def w100 : Nat := 0xb0a0b0a0b0a0b0a0

def w101 : Nat := 0xb0b0b0b0b0b0b0b0

def w102 : Nat := 0xbababa30bababa30

def w103 : Nat := 0xbabababababababa

def w104 : Nat := 0xbbaabbaabbaabbaa

def w105 : Nat := 0xc0c0c0c0c0c0c0c0

def w106 : Nat := 0xc0c0c0c0c0c0cccc

def w107 : Nat := 0xc0c0c0c0c8c8c8c8

def w108 : Nat := 0xc0c0c0c0eaeaeaea

def w109 : Nat := 0xc0c0c0c8c0c0c0c8

def w110 : Nat := 0xc0c0c0ccc0c0c0cc

def w111 : Nat := 0xc0c0c0eac0c0c0ea

def w112 : Nat := 0xc0c0c0f0c0c0c0f0

def w113 : Nat := 0xc0c8c0c8c0c8c0c8

def w114 : Nat := 0xc0f0c0f0c0f0c0f0

def w115 : Nat := 0xc4c4c4c4c4c4c4c4

def w116 : Nat := 0xcc00cc00cc00cc00

def w117 : Nat := 0xcc44cc44cc44cc44

def w118 : Nat := 0xccc0ccc0ccc0ccc0

def w119 : Nat := 0xcccccc00cccccc00

def w120 : Nat := 0xcccccc44cccccc44

def w121 : Nat := 0xccccccc0ccccccc0

def w122 : Nat := 0xcccccccc44444444

def w123 : Nat := 0xccccccccc0c0c0c0

def w124 : Nat := 0xcccccccccccc0000

def w125 : Nat := 0xcccccccccccccccc

def w126 : Nat := 0xcccccccceeeeeeee

def w127 : Nat := 0xcccccceeccccccee

def w128 : Nat := 0xcf00cf00cf00cf00

def w129 : Nat := 0xcfcfcfcccfcfcfcc

def w130 : Nat := 0xdcdcdcdcdcdcdcdc

def w131 : Nat := 0xddccddccddccddcc

def w132 : Nat := 0xe0e0e0e0e0e0e0e0

def w133 : Nat := 0xeaeaeac0eaeaeac0

def w134 : Nat := 0xeaeaeaeac0c0c0c0

def w135 : Nat := 0xeaeaeaeaeaeaeaea

def w136 : Nat := 0xee00ee00ee00ee00

def w137 : Nat := 0xeeaaeeaaeeaaeeaa

def w138 : Nat := 0xeecceecceecceecc

def w139 : Nat := 0xeeeeeeeeeeeeeeee

def w140 : Nat := 0xefccefccefccefcc

def w141 : Nat := 0xf000f000f000f000

def w142 : Nat := 0xf030f030f030f030

def w143 : Nat := 0xf0f0f000f0f0f000

def w144 : Nat := 0xf0f0f050f0f0f050

def w145 : Nat := 0xf0f0f0f050505050

def w146 : Nat := 0xf0f0f0f0f0f0f0f0

def w147 : Nat := 0xf0f0f0f0fafafafa

def w148 : Nat := 0xf0f0f0f0fcfcfcfc

def w149 : Nat := 0xf0f0f0faf0f0f0fa

def w150 : Nat := 0xf0f0f0fcf0f0f0fc

def w151 : Nat := 0xf0f0fcfcf0f0fcfc

def w152 : Nat := 0xf0f8f0f8f0f8f0f8

def w153 : Nat := 0xf0faf0faf0faf0fa

def w154 : Nat := 0xf0fcf0fcf0fcf0fc

def w155 : Nat := 0xf2f2f2f2f2f2f2f2

def w156 : Nat := 0xf3f3f3f0f3f3f3f0

def w157 : Nat := 0xf500f500f500f500

def w158 : Nat := 0xf8f8f8f8f8f8f8f8

def w159 : Nat := 0xfaaafaaafaaafaaa

def w160 : Nat := 0xfafafaf0fafafaf0

def w161 : Nat := 0xfafafafaf0f8f0f8

def w162 : Nat := 0xfafafafafafafafa

def w163 : Nat := 0xfcccfcccfcccfccc

def w164 : Nat := 0xfcfcfcf0fcfcfcf0

def w165 : Nat := 0xfcfcfcfcfcfcfcfc

def w166 : Nat := 0xfefefefefefefefe

def w167 : Nat := 0xff00ff00ff00ff00

def w168 : Nat := 0xff00ff0aff00ff0a

def w169 : Nat := 0xff00ff0cff00ff0c

def w170 : Nat := 0xff00ffccff00ffcc

def w171 : Nat := 0xff00fff0ff00fff0

def w172 : Nat := 0xff0aff0aff0aff0a

def w173 : Nat := 0xff0eff0eff0eff0e

def w174 : Nat := 0xff22ff22ff22ff22

def w175 : Nat := 0xff30ff30ff30ff30

def w176 : Nat := 0xff88ff88ff88ff88

def w177 : Nat := 0xffa0ffa0ffa0ffa0

def w178 : Nat := 0xffa8ffa8ffa8ffa8

def w179 : Nat := 0xffaaffaaffaaffaa

def w180 : Nat := 0xffc0ffc0ffc0ffc0

def w181 : Nat := 0xffccffccffccffcc

def w182 : Nat := 0xfff0fff0fff0fff0

def w183 : Nat := 0xfff8fff8fff8fff8

def w184 : Nat := 0xffff0000ffff0000

def w185 : Nat := 0xffff000cffff000c

def w186 : Nat := 0xffff00ccffff00cc

def w187 : Nat := 0xffffc0c0ffffc0c0

def w188 : Nat := 0xffffccc0ffffccc0

def w189 : Nat := 0xffffccccffffcccc

def w190 : Nat := 0xfffff0f0fffff0f0

def w191 : Nat := 0xffffff00ffffff00

def w192 : Nat := 0xffffff0affffff0a

def w193 : Nat := 0xffffff22ffffff22

def w194 : Nat := 0xffffff30ffffff30

def w195 : Nat := 0xffffff88ffffff88

def w196 : Nat := 0xffffffa0ffffffa0

def w197 : Nat := 0xffffffa8ffffffa8

def w198 : Nat := 0xffffffc0ffffffc0

def w199 : Nat := 0xffffffccffffffcc

def w200 : Nat := 0xfffffff0fffffff0

def w201 : Nat := 0xfffffff8fffffff8

def w202 : Nat := 0xffffffff00000000

def w203 : Nat := 0xffffffff00cc00cc

def w204 : Nat := 0xffffffff00f000f0

def w205 : Nat := 0xffffffffc0c0c0c0

def w206 : Nat := 0xffffffffcccccccc

def w207 : Nat := 0xfffffffff0f0f0f0

def w208 : Nat := 0xffffffffffff0000

def n3_T : Nat := 0x2e2e2e2e2e2e2e2e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,32]
def n3_QM : List Nat := [1,16,64,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 15 4 4 16 0x1111 0xffff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d2_0 : List (List Nat) := [[w96,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n3_cfg (LevelN_nil true n3_T 1) rfl rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 1 = n3_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 3 :=
  lowSearch n3_B n3_l2 (by decide +kernel)

def n6_T : Nat := 0xefe0efe0efe0efe
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s0 : SliceProp true n6_R n6_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n6_B n3_B n3_L (by decide +kernel)
def n6_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n6_s0
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n6_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d3_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)

def n8_T : Nat := 0x1a1a1a1a1a1a1a1a
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,16]
def n8_QM : List Nat := [1,4,32,64,0x80]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 31 3 5 32 0x421 0x7fff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d1_0 : List (List Nat) := [[w96,w101],[w135,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l1_0 : LevelN true n8_T 1 n8_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 0) rfl rfl (by decide +kernel)
def n8_d1 : List (List Nat) := n8_d1_0
theorem n8_l1 : LevelN true n8_T 1 n8_d1 := n8_l1_0
def n8_x1 := toC16 n8_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len1 : 2 = n8_d1.length := by decide +kernel
def n8_d2_0 : List (List Nat) := [[w96,w139,w146],[w62,w96,w146],[w96,w105,w146],[w54,w96,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 :=
  levelStep_fast (nl := 2) (nx := n8_x1) (hintWords 2 64 [2]) n8_cfg n8_l1 n8_len1 rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 4 = n8_d2.length := by decide +kernel
def n8_d3_0 : List (List Nat) := [[w96,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 4) (nx := n8_x2) (hintWords 4 32 [0xe4]) n8_cfg n8_l2 n8_len2 rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0xacacacacacacacac
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,32,0x80]
def n9_QM : List Nat := [1,2,16,64]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 4 4 16 0x1111 0xffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d2_0 : List (List Nat) := [[w96,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 1) rfl rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 1 = n9_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 3 :=
  lowSearch n9_B n9_l2 (by decide +kernel)

def n10_T : Nat := 0x3e3e3e3e3e3e3e3e
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,16,32]
def n10_QM : List Nat := [1,64,0x80]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 7 5 3 8 0x1249 0x7fff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d1_0 : List (List Nat) := [[w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l1_0 : LevelN true n10_T 1 n10_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 0) rfl rfl (by decide +kernel)
def n10_d1 : List (List Nat) := n10_d1_0
theorem n10_l1 : LevelN true n10_T 1 n10_d1 := n10_l1_0
def n10_x1 := toC16 n10_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len1 : 1 = n10_d1.length := by decide +kernel
def n10_d2_0 : List (List Nat) := [[w125,w139,w146],[w39,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2_0 : LevelN true n10_T 2 n10_d2_0 :=
  levelStep_fast (nl := 1) (nx := n10_x1) (hintWords 2 64 [1]) n10_cfg n10_l1 n10_len1 rfl (by decide +kernel)
def n10_d2 : List (List Nat) := n10_d2_0
theorem n10_l2 : LevelN true n10_T 2 n10_d2 := n10_l2_0
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 2 = n10_d2.length := by decide +kernel
def n10_d3_0 : List (List Nat) := [[w96,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 :=
  levelStep_fast (nl := 2) (nx := n10_x2) (hintWords 4 32 [0x6c]) n10_cfg n10_l2 n10_len2 rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)

def n12_T : Nat := 0x3ce03ce03ce03ce
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n12_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s1 : SliceProp true n12_R n12_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n12_B n10_B n10_L (by decide +kernel)
def n12_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xf0f,4,[0,1,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n12_s0
  · exact n12_s1
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,1)]),(1,[]),(1,[(2,0,2)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,64,0x80,0x100,0x200]
def n12_QM : List Nat := [1,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xac84]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 1 = n12_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 :=
  lowSearch n12_B n12_l4 (by decide +kernel)

def n15_T : Nat := 0xeefaeefaeefaeefa
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n15_QM : List Nat := [1,4,0x100,0x1000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d3_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)

def n16_T : Nat := 0x606060606060606
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4]
def n16_QM : List Nat := [1,8,16,32,64,0x80]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 63 2 6 64 65 0xfff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d1_0 : List (List Nat) := [[w162,w165],[w39,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l1_0 : LevelN true n16_T 1 n16_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 0) rfl rfl (by decide +kernel)
def n16_d1 : List (List Nat) := n16_d1_0
theorem n16_l1 : LevelN true n16_T 1 n16_d1 := n16_l1_0
def n16_x1 := toC16 n16_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len1 : 2 = n16_d1.length := by decide +kernel
def n16_d2_0 : List (List Nat) := [[w96,w146,w165],[w39,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 2) (nx := n16_x1) (hintWords 2 64 [2]) n16_cfg n16_l1 n16_len1 rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 2 = n16_d2.length := by decide +kernel
def n16_d3_0 : List (List Nat) := [[w96,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 2) (nx := n16_x2) (hintWords 4 32 [0xc6]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)

def n17_T : Nat := 0x3e003e003e003e
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n17_B n16_B n16_L (by decide +kernel)
def n17_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,16,32]
def n17_QM : List Nat := [1,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)

def n18_T : Nat := 0x776077607760776
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n18_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n18_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n18_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n18_B n10_B n10_L (by decide +kernel)
def n18_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xff,4,[2,0,1],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
  · exact n18_s3
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[(2,0,1),(1,2,3)]),(0,[(2,0,2)]),(3,[]),(1,[(1,0,1)]),(0,[(1,0,2)]),(3,[(1,0,1)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[2],[0],[0,2],[1,0,2,1],[1,0,2,1,2]],[1,2,4,5,6,8,9,10],[0,3,7,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,16,32,64,0x100,0x200,0x400]
def n18_QM : List Nat := [1,8,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d3_0 : List (List Nat) := [[w96,w125,w146,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
def n18_d4_0 : List (List Nat) := [[w96,w125,w146,w166,w167],[w31,w96,w125,w146,w167],[w96,w125,w146,w179,w181],[w34,w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 :=
  levelStep_fast (nl := 1) (nx := n18_x3) (hintWords 16 16 [0x852b3]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 4 = n18_d4.length := by decide +kernel
def n18_d5_0 : List (List Nat) := [[w96,w125,w139,w146,w167],[w96,w125,w146,w162,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 :=
  levelStep_fast (nl := 4) (nx := n18_x4) (hintWords 64 10 [0x80001001000000,0x70062ce1823ca,0x42400802002000,0x35a18908001d04a,6]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
def n18_x5 := toC16 n18_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len5 : 2 = n18_d5.length := by decide +kernel
def n18_d6_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l6_0 : LevelN true n18_T 6 n18_d6_0 :=
  levelStep_fast (nl := 2) (nx := n18_x5) (hintWords 32 12 [0x301a01016008140,0x30a4230621105e1]) n18_cfg n18_l5 n18_len5 rfl (by decide +kernel)
def n18_d6 : List (List Nat) := n18_d6_0
theorem n18_l6 : LevelN true n18_T 6 n18_d6 := n18_l6_0
def n18_x6 := toC16 n18_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len6 : 1 = n18_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 7 :=
  lowSearch n18_B n18_l6 (by decide +kernel)

def n21_T : Nat := 0xbba0bba0bba0bba
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n21_B n16_B n16_L (by decide +kernel)
def n21_Z : List SliceD := [(0x5555,4,[2,3,1],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,3,4,5,7,8,9,11],[0,2,6,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,8,16,32,0x80,0x100,0x200,0x800]
def n21_QM : List Nat := [1,4,64,0x400,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)

def n24_T : Nat := 0x2c2c2c2c2c2c2c2c
def n24_R : List Nat := [0,1,2]
def n24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,32]
def n24_QM : List Nat := [1,2,16,64,0x80]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 31 3 5 32 0x421 0x7fff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d1_0 : List (List Nat) := [[w125,w132],[w130,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l1_0 : LevelN true n24_T 1 n24_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n24_cfg (LevelN_nil true n24_T 0) rfl rfl (by decide +kernel)
def n24_d1 : List (List Nat) := n24_d1_0
theorem n24_l1 : LevelN true n24_T 1 n24_d1 := n24_l1_0
def n24_x1 := toC16 n24_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len1 : 2 = n24_d1.length := by decide +kernel
def n24_d2_0 : List (List Nat) := [[w125,w139,w146],[w49,w125,w146],[w72,w125,w146],[w65,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l2_0 : LevelN true n24_T 2 n24_d2_0 :=
  levelStep_fast (nl := 2) (nx := n24_x1) (hintWords 2 64 [2]) n24_cfg n24_l1 n24_len1 rfl (by decide +kernel)
def n24_d2 : List (List Nat) := n24_d2_0
theorem n24_l2 : LevelN true n24_T 2 n24_d2 := n24_l2_0
def n24_x2 := toC16 n24_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len2 : 4 = n24_d2.length := by decide +kernel
def n24_d3_0 : List (List Nat) := [[w96,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 4) (nx := n24_x2) (hintWords 4 32 [0xe4]) n24_cfg n24_l2 n24_len2 rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)

def n25_T : Nat := 0x6a6a6a6a6a6a6a6a
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,8,32,64]
def n25_QM : List Nat := [1,4,16,0x80]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 15 4 4 16 0x1111 0xffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d1_0 : List (List Nat) := [[w96,w105]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l1_0 : LevelN true n25_T 1 n25_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 0) rfl rfl (by decide +kernel)
def n25_d1 : List (List Nat) := n25_d1_0
theorem n25_l1 : LevelN true n25_T 1 n25_d1 := n25_l1_0
def n25_x1 := toC16 n25_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len1 : 1 = n25_d1.length := by decide +kernel
def n25_d2_0 : List (List Nat) := [[w96,w105,w125],[w96,w105],[w41,w96,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2_0 : LevelN true n25_T 2 n25_d2_0 :=
  levelStep_fast (nl := 1) (nx := n25_x1) (hintWords 2 64 [0]) n25_cfg n25_l1 n25_len1 rfl (by decide +kernel)
def n25_d2 : List (List Nat) := n25_d2_0
theorem n25_l2 : LevelN true n25_T 2 n25_d2 := n25_l2_0
def n25_x2 := toC16 n25_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len2 : 3 = n25_d2.length := by decide +kernel
def n25_d3_0 : List (List Nat) := [[w96,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 3) (nx := n25_x2) (hintWords 8 21 [0x5458]) n25_cfg n25_l2 n25_len2 rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n27_T : Nat := 0x1e1e1e1e1e1e1e1e
def n27_R : List Nat := [0,1,2]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,4,8,16]
def n27_QM : List Nat := [1,32,64,0x80]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 15 4 4 16 0x1111 0xffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d1_0 : List (List Nat) := [[w139,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l1_0 : LevelN true n27_T 1 n27_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 0) rfl rfl (by decide +kernel)
def n27_d1 : List (List Nat) := n27_d1_0
theorem n27_l1 : LevelN true n27_T 1 n27_d1 := n27_l1_0
def n27_x1 := toC16 n27_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len1 : 1 = n27_d1.length := by decide +kernel
def n27_d2_0 : List (List Nat) := [[w96,w139,w146],[w139,w146],[w49,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2_0 : LevelN true n27_T 2 n27_d2_0 :=
  levelStep_fast (nl := 1) (nx := n27_x1) (hintWords 2 64 [0]) n27_cfg n27_l1 n27_len1 rfl (by decide +kernel)
def n27_d2 : List (List Nat) := n27_d2_0
theorem n27_l2 : LevelN true n27_T 2 n27_d2 := n27_l2_0
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 3 = n27_d2.length := by decide +kernel
def n27_d3_0 : List (List Nat) := [[w96,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 3) (nx := n27_x2) (hintWords 8 21 [0x5458]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 1 = n27_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 :=
  lowSearch n27_B n27_l3 (by decide +kernel)

def n28_T : Nat := 0x1aee1aee1aee1aee
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n28_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n28_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n28_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s3 : SliceProp true n28_R n28_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n28_B n8_B n8_L (by decide +kernel)
def n28_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
  · exact n28_s3
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[(1,0,1)]),(3,[(3,0,1)]),(3,[]),(0,[]),(2,[]),(1,[]),(2,[(1,0,1)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(0,[(0,0,2)]),(2,[(3,0,1)]),(0,[(2,0,1)]),(3,[(3,1,2)]),(0,[(3,0,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[1,2,3,5,6,7,9,11,12],[0,4,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800,0x1000]
def n28_QM : List Nat := [1,16,0x100,0x400,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 14 14 127 9 7 128 0x102040810204081 0x7fffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d3_0 : List (List Nat) := [[w66,w125,w139,w141],[w103,w139,w146,w167],[w104,w139,w146,w167],[w96,w125,w136,w141],[w66,w136,w139,w146],[w66,w139,w141,w146],[w66,w139,w141],[w96,w136,w139,w141],[w139,w146,w159,w167],[w139,w141,w159,w167],[w63,w96,w167],[w96,w140,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1bec3ed97]) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3_1 : List (List Nat) := [[w96,w98,w125,w141],[w66,w125,w141,w159],[w96,w125,w128,w141],[w96,w100,w125,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_1 : LevelN true n28_T 3 n28_d3_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [7]) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := (n28_d3_0 ++ n28_d3_1)
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := (LevelN_append n28_l3_0 n28_l3_1)
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 16 = n28_d3.length := by decide +kernel
def n28_d4_0 : List (List Nat) := [[w66,w125,w139,w146,w167],[w54,w96,w139,w146,w167],[w58,w96,w139,w146,w167],[w96,w125,w132,w146,w167],[w47,w96,w125,w146,w167],[w96,w125,w136,w146,w167],[w48,w96,w125,w146,w167],[w96,w125,w139,w141,w167],[w42,w96,w125,w139,w167],[w66,w139,w146,w167],[w96,w132,w139,w146,w167],[w47,w96,w139,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 16) (nx := n28_x3) (hintWords 32 12 [0x31842818837b845,0x300a81440771e20,0x31800a026090066,0x19e6]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_d4_1 : List (List Nat) := [[w96,w136,w139,w146,w167],[w48,w96,w139,w146,w167],[w96,w139,w141,w146,w167],[w96,w139,w141,w167],[w42,w96,w139,w167],[w62,w96,w141,w146,w167],[w62,w96,w141,w167],[w42,w62,w96,w167],[w96,w125,w130,w146,w167],[w64,w96,w125,w146,w167],[w96,w98,w125,w146,w167],[w65,w96,w125,w141,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_1 : LevelN true n28_T 4 n28_d4_1 :=
  levelStep_fast (nl := 16) (nx := n28_x3) (hintWords 32 12 [0x34cc61d810ac8a0,0x302b4024004dce1,0x50008080c6318c0,0x4282a4842739c07,0x16845c810152958,0x7a]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_d4_2 : List (List Nat) := [[w96,w125,w131,w146,w167],[w74,w96,w125,w146,w167],[w66,w96,w125,w141,w146],[w66,w96,w125,w141],[w96,w103,w125,w146,w167],[w53,w96,w125,w146,w167],[w96,w125,w128,w146,w167],[w54,w96,w125,w141,w167],[w96,w104,w125,w146,w167],[w96,w114,w125,w146,w167],[w96,w125,w146,w159,w167],[w96,w125,w146,w163,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_2 : LevelN true n28_T 4 n28_d4_2 :=
  levelStep_fast (nl := 16) (nx := n28_x3) (hintWords 32 12 [0xa392421ce214c84,0x10b8262c2f4ed29,0x821589d0c19c]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_d4_3 : List (List Nat) := [[w96,w125,w141,w159,w167],[w64,w96,w125,w141,w167],[w96,w125,w141,w163,w167],[w53,w96,w125,w141,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_3 : LevelN true n28_T 4 n28_d4_3 :=
  levelStep_fast (nl := 16) (nx := n28_x3) (hintWords 32 12 [0x338221d3a20b77]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_d4 : List (List Nat) := ((n28_d4_0 ++ n28_d4_1) ++ (n28_d4_2 ++ n28_d4_3))
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := (LevelN_append (LevelN_append n28_l4_0 n28_l4_1) (LevelN_append n28_l4_2 n28_l4_3))
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 40 = n28_d4.length := by decide +kernel
def n28_d5_0 : List (List Nat) := [[w96,w125,w139,w146,w167],[w96,w139,w146,w167],[w62,w96,w146,w167],[w65,w96,w125,w146,w167],[w66,w96,w125,w146,w167],[w54,w96,w125,w146,w167],[w58,w96,w125,w146,w167],[w96,w125,w141,w146,w167],[w96,w125,w141,w167],[w42,w96,w125,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5_0 : LevelN true n28_T 5 n28_d5_0 :=
  levelStep_fast (nl := 40) (nx := n28_x4) (hintWords 64 10 [0x1861431450c30c3,0x53c61850c3383,0x502093484111400,0x1861860c50c3595,0x1866170c00030c3,0x18001d71b000699,0x1452852850c50de,0x430ca283141045,0x10484a04181f0c1,0x9020a3103152885,0x821251041030c3,0x839c4123154985,0xa020820c30d7383,0x1040d2a83082a42,0x10b14fb020ab105,0xb8312d30c104105,0x85bc412b0820d4,0x7dc082082085150,0xa029441098c3c03,0x87b44107ac5c45,0x102102082084082,0xcc9c8980725d549,0xd47d07a42082082,0x1021020820821c2,0x84104104104104,0x8284835e58d084,0x82082082]) n28_cfg n28_l4 n28_len4 rfl (by decide +kernel)
def n28_d5 : List (List Nat) := n28_d5_0
theorem n28_l5 : LevelN true n28_T 5 n28_d5 := n28_l5_0
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 10 = n28_d5.length := by decide +kernel
def n28_d6_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l6_0 : LevelN true n28_T 6 n28_d6_0 :=
  levelStep_fast (nl := 10) (nx := n28_x5) (hintWords 32 12 [0x10e2420e051bdc3,0xb56821166421642,0xb9042]) n28_cfg n28_l5 n28_len5 rfl (by decide +kernel)
def n28_d6 : List (List Nat) := n28_d6_0
theorem n28_l6 : LevelN true n28_T 6 n28_d6 := n28_l6_0
def n28_x6 := toC16 n28_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len6 : 1 = n28_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 7 :=
  lowSearch n28_B n28_l6 (by decide +kernel)

def n32_T : Nat := 0x88a088a088a088a0
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [32,0x80,0x800,0x8000]
def n32_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d3_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)

def n33_T : Nat := 0xefa0efa0efa0efa
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n33_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n33_B n10_B n10_L (by decide +kernel)
def n33_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n33_s0
  · exact n33_s1
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n33_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)

def n34_T : Nat := 0x3eee3eee3eee3eee
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n34_B n10_B n10_L (by decide +kernel)
def n34_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n34_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)

def n35_T : Nat := 0xaefeaefeaefeaefe
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := []
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by simp [n35_Z]
def n35_C : List (Nat × List (Nat × Nat × Nat)) := []
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n35_QM : List Nat := [1,0x100,0x1000,0x4000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)

def n36_T : Nat := 0x3fe03fe03fe03fe
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n36_B n10_B n10_L (by decide +kernel)
def n36_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200]
def n36_QM : List Nat := [1,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440]) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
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

def n38_T : Nat := 0x6e6e6e6e6e6e6e6e
def n38_R : List Nat := [0,1,2]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,8,32,64]
def n38_QM : List Nat := [1,16,0x80]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 7 5 3 8 0x1249 0x7fff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d1_0 : List (List Nat) := [[w75,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l1_0 : LevelN true n38_T 1 n38_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 0) rfl rfl (by decide +kernel)
def n38_d1 : List (List Nat) := n38_d1_0
theorem n38_l1 : LevelN true n38_T 1 n38_d1 := n38_l1_0
def n38_x1 := toC16 n38_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len1 : 1 = n38_d1.length := by decide +kernel
def n38_d2_0 : List (List Nat) := [[w72,w96,w125],[w39,w96,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l2_0 : LevelN true n38_T 2 n38_d2_0 :=
  levelStep_fast (nl := 1) (nx := n38_x1) (hintWords 2 64 [1]) n38_cfg n38_l1 n38_len1 rfl (by decide +kernel)
def n38_d2 : List (List Nat) := n38_d2_0
theorem n38_l2 : LevelN true n38_T 2 n38_d2 := n38_l2_0
def n38_x2 := toC16 n38_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len2 : 2 = n38_d2.length := by decide +kernel
def n38_d3_0 : List (List Nat) := [[w96,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 2) (nx := n38_x2) (hintWords 4 32 [0xe4]) n38_cfg n38_l2 n38_len2 rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)

def n39_T : Nat := 0x6e006e006e006e
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n39_B n38_B n38_L (by decide +kernel)
def n39_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,4,8,32,64]
def n39_QM : List Nat := [1,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x124a3488]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 :=
  lowSearch n39_B n39_l4 (by decide +kernel)

def n41_T : Nat := 0xbebebebebebebebe
def n41_R : List Nat := [0,1,2]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,16,32,0x80]
def n41_QM : List Nat := [1,64]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 3 6 2 4 0x555 0xfff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d1_0 : List (List Nat) := [[w62,w162]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l1_0 : LevelN true n41_T 1 n41_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 0) rfl rfl (by decide +kernel)
def n41_d1 : List (List Nat) := n41_d1_0
theorem n41_l1 : LevelN true n41_T 1 n41_d1 := n41_l1_0
def n41_x1 := toC16 n41_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len1 : 1 = n41_d1.length := by decide +kernel
def n41_d2_0 : List (List Nat) := [[w96,w125,w162],[w62,w96,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2_0 : LevelN true n41_T 2 n41_d2_0 :=
  levelStep_fast (nl := 1) (nx := n41_x1) (hintWords 2 64 [0]) n41_cfg n41_l1 n41_len1 rfl (by decide +kernel)
def n41_d2 : List (List Nat) := n41_d2_0
theorem n41_l2 : LevelN true n41_T 2 n41_d2 := n41_l2_0
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 2 = n41_d2.length := by decide +kernel
def n41_d3_0 : List (List Nat) := [[w96,w125,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 2) (nx := n41_x2) (hintWords 4 32 [0xc6]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)

def n42_T : Nat := 0xbe00be00be00be
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n42_B n16_B n16_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,2,3,4,5,7],[0,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,4,8,16,32,0x80]
def n42_QM : List Nat := [1,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 5 :=
  lowSearch n42_B n42_l4 (by decide +kernel)

def n43_T : Nat := 0x1e001e001e001e
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n43_B n16_B n16_L (by decide +kernel)
def n43_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,4,8,16]
def n43_QM : List Nat := [1,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x11a200000]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_d4 : List (List Nat) := n43_d4_0
theorem n43_l4 : LevelN true n43_T 4 n43_d4 := n43_l4_0
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)

def n44_T : Nat := 0x1bee1bee1bee1bee
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n44_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n44_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n44_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n44_B n9_B n9_L (by decide +kernel)
def n44_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[(1,0,1)]),(2,[(1,0,1)]),(1,[(3,0,2),(1,0,1)]),(2,[]),(1,[]),(1,[(3,0,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[1,2,3,5,6,7,8,9,11,12],[0,4,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x800,0x1000]
def n44_QM : List Nat := [1,16,0x400,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 8 8 63 10 6 64 0x41041041041041 0xfffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w77,w139,w146,w167],[w66,w139,w146,w167],[w96,w138,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x11b]) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 3 = n44_d3.length := by decide +kernel
def n44_d4_0 : List (List Nat) := [[w96,w139,w146,w167],[w77,w96,w125,w146,w167],[w66,w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 3) (nx := n44_x3) (hintWords 16 16 [0x60a3232983333200,0x796585]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 3 = n44_d4.length := by decide +kernel
def n44_d5_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 3) (nx := n44_x4) (hintWords 16 16 [0xa119555565000800,0x55116501100000]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5 : List (List Nat) := n44_d5_0
theorem n44_l5 : LevelN true n44_T 5 n44_d5 := n44_l5_0
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 1 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 6 :=
  lowSearch n44_B n44_l5 (by decide +kernel)

def n45_T : Nat := 0x1bee00001bee
def n45_R : List Nat := [0,1,2,3,4]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n45_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n45_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n45_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n45_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s4 : SliceProp true n45_R n45_T (0xff00ff00,4,[4,2,1,0],true) :=
  mkSlice (w := 8) n45_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s5 : SliceProp true n45_R n45_T (0xffff,6,[0,1,2,3],false) :=
  mkSlice (w := 0) n45_B n44_B n44_L (by decide +kernel)
def n45_Z : List SliceD := [(0x5050505,4,[1,3,4],false),(0x33333333,5,[0,3,2,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,4,[4,2,1,0],true),(0xffff,6,[0,1,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
  · exact n45_s4
  · exact n45_s5
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(0,[]),(2,[]),(3,[]),(5,[])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,2,3,5,6,7,8,9,11,12],[0,4,10,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x800,0x1000]
def n45_QM : List Nat := [1,16,0x400,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 6 6 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d6_0 : List (List Nat) := [[w96,w125,w146,w167,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6_0 : LevelN true n45_T 6 n45_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x255244a71b6c0080,0x464b600a00240002,0x36d35b71b]) n45_cfg (LevelN_nil true n45_T 5) rfl rfl (by decide +kernel)
def n45_d6 : List (List Nat) := n45_d6_0
theorem n45_l6 : LevelN true n45_T 6 n45_d6 := n45_l6_0
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 1 = n45_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 7 :=
  lowSearch n45_B n45_l6 (by decide +kernel)

def n46_T : Nat := 0xef00ef00ef00ef0
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n46_B n24_B n24_L (by decide +kernel)
def n46_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800]
def n46_QM : List Nat := [1,2,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4_0 : LevelN true n46_T 4 n46_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
def n46_d4 : List (List Nat) := n46_d4_0
theorem n46_l4 : LevelN true n46_T 4 n46_d4 := n46_l4_0
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 1 = n46_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 5 :=
  lowSearch n46_B n46_l4 (by decide +kernel)

def n47_T : Nat := 0x3cec3cec3cec3cec
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n47_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n47_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n47_B n10_B n10_L (by decide +kernel)
def n47_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n47_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d3_0 : List (List Nat) := [[w96,w125,w142,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3_0 : LevelN true n47_T 3 n47_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n47_cfg (LevelN_nil true n47_T 2) rfl rfl (by decide +kernel)
def n47_d3 : List (List Nat) := n47_d3_0
theorem n47_l3 : LevelN true n47_T 3 n47_d3 := n47_l3_0
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 1 = n47_d3.length := by decide +kernel
def n47_d4_0 : List (List Nat) := [[w96,w116,w125,w146,w167],[w96,w125,w146,w167,w181],[w29,w96,w125,w146,w167],[w58,w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 :=
  levelStep_fast (nl := 1) (nx := n47_x3) (hintWords 8 21 [0x22e4410c8]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_d4 : List (List Nat) := n47_d4_0
theorem n47_l4 : LevelN true n47_T 4 n47_d4 := n47_l4_0
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 4 = n47_d4.length := by decide +kernel
def n47_d5_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5_0 : LevelN true n47_T 5 n47_d5_0 :=
  levelStep_fast (nl := 4) (nx := n47_x4) (hintWords 16 16 [0x20010000,0x2222229876222201]) n47_cfg n47_l4 n47_len4 rfl (by decide +kernel)
def n47_d5 : List (List Nat) := n47_d5_0
theorem n47_l5 : LevelN true n47_T 5 n47_d5 := n47_l5_0
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 1 = n47_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 6 :=
  lowSearch n47_B n47_l5 (by decide +kernel)

def n48_T : Nat := 0xaefaaefaaefaaefa
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n48_B n24_B n24_L (by decide +kernel)
def n48_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,3,4,5,6,7,9,10,11,13,15],[0,2,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n48_QM : List Nat := [1,4,0x100,0x1000,0x4000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
def n48_d4 : List (List Nat) := n48_d4_0
theorem n48_l4 : LevelN true n48_T 4 n48_d4 := n48_l4_0
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 1 = n48_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 5 :=
  lowSearch n48_B n48_l4 (by decide +kernel)

def n53_T : Nat := 0xeaeaeeaaeaeaeeaa
def n53_R : List Nat := [0,1,2,3,4]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,18,22),(3,2,10),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
def n53_Z : List SliceD := []
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by simp [n53_Z]
def n53_C : List (Nat × List (Nat × Nat × Nat)) := []
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[1,3,5,7,9,10,11,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,2,4,6,8,12,16,18,20,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,8,32,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n53_QM : List Nat := [1,4,16,64,0x100,0x1000,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 0 0 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w96,w125,w146,w167,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_d4 : List (List Nat) := n53_d4_0
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := n53_l4_0
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 1 = n53_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 5 :=
  lowSearch n53_B n53_l4 (by decide +kernel)

def n54_T : Nat := 0x672067206720672
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n54_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n54_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xcccc,4,[2,3,0],false) :=
  mkSlice (w := 2) n54_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n54_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xff,3,[2,0,1],false) :=
  mkSlice (w := 0) n54_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s5 : SliceProp true n54_R n54_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n54_B n16_B n16_L (by decide +kernel)
def n54_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[2,3,0],false),(0xf0f,4,[3,0,1],false),(0xff,3,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
  · exact n54_s4
  · exact n54_s5
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(4,[]),(5,[]),(3,[]),(5,[(1,0,2)]),(2,[(1,0,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[],[1,0,2,1]],[1,4,5,6,9,10],[0,2,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,16,32,64,0x200,0x400]
def n54_QM : List Nat := [1,4,8,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d4_0 : List (List Nat) := [[w96,w99,w125,w146,w167],[w42,w96,w125,w162,w167],[w96,w97,w125,w146,w167],[w96,w125,w137,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x908]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 4 = n54_d4.length := by decide +kernel
def n54_d5_0 : List (List Nat) := [[w42,w96,w125,w146,w167],[w96,w125,w146,w162,w167],[w41,w96,w125,w146,w167],[w96,w116,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 4) (nx := n54_x4) (hintWords 16 16 [0x3359334303102383,0x107766525222d234,0x20a03443952210,0xb001100010304010,0x303050f0001002,67]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5 : List (List Nat) := n54_d5_0
theorem n54_l5 : LevelN true n54_T 5 n54_d5 := n54_l5_0
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 4 = n54_d5.length := by decide +kernel
def n54_d6_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_0 : LevelN true n54_T 6 n54_d6_0 :=
  levelStep_fast (nl := 4) (nx := n54_x5) (hintWords 16 16 [0x1a15e4425292c112,0x8445141b]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6 : List (List Nat) := n54_d6_0
theorem n54_l6 : LevelN true n54_T 6 n54_d6 := n54_l6_0
def n54_x6 := toC16 n54_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len6 : 1 = n54_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 7 :=
  lowSearch n54_B n54_l6 (by decide +kernel)

def n55_T : Nat := 0x676067606760676
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n55_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n55_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n55_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s3 : SliceProp true n55_R n55_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n55_B n16_B n16_L (by decide +kernel)
def n55_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
  · exact n55_s3
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(1,0,1)]),(2,[]),(2,[(2,0,1),(1,2,3)]),(2,[(2,0,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [2,4,16,32,64,0x200,0x400]
def n55_QM : List Nat := [1,8,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d3_0 : List (List Nat) := [[w96,w130,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_0 : LevelN true n55_T 3 n55_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n55_cfg (LevelN_nil true n55_T 2) rfl rfl (by decide +kernel)
def n55_d3 : List (List Nat) := n55_d3_0
theorem n55_l3 : LevelN true n55_T 3 n55_d3 := n55_l3_0
def n55_x3 := toC16 n55_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len3 : 1 = n55_d3.length := by decide +kernel
def n55_d4_0 : List (List Nat) := [[w96,w125,w139,w146,w167],[w96,w125,w146,w162,w167],[w54,w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_0 : LevelN true n55_T 4 n55_d4_0 :=
  levelStep_fast (nl := 1) (nx := n55_x3) (hintWords 16 16 [0x6180431]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4 : List (List Nat) := n55_d4_0
theorem n55_l4 : LevelN true n55_T 4 n55_d4 := n55_l4_0
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 3 = n55_d4.length := by decide +kernel
def n55_d5_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5_0 : LevelN true n55_T 5 n55_d5_0 :=
  levelStep_fast (nl := 3) (nx := n55_x4) (hintWords 16 16 [0x92b20101c1812171,0x400202]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_d5 : List (List Nat) := n55_d5_0
theorem n55_l5 : LevelN true n55_T 5 n55_d5 := n55_l5_0
def n55_x5 := toC16 n55_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len5 : 1 = n55_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 6 :=
  lowSearch n55_B n55_l5 (by decide +kernel)

def n56_T : Nat := 0xaf80af80af80af8
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n56_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n56_B n3_B n3_L (by decide +kernel)
def n56_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n56_s0
  · exact n56_s1
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,1)]),(0,[(2,0,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [8,16,32,64,0x80,0x200,0x800]
def n56_QM : List Nat := [1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xd904]) n56_cfg (LevelN_nil true n56_T 3) rfl rfl (by decide +kernel)
def n56_d4 : List (List Nat) := n56_d4_0
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := n56_l4_0
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 1 = n56_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 5 :=
  lowSearch n56_B n56_l4 (by decide +kernel)

def n62_T : Nat := 0xbebfae00bebfae
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x55555555,7,[1,2,3,4],false) :=
  mkSlice (w := 0) n62_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n62_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n62_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n62_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s4 : SliceProp true n62_R n62_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n62_B n42_B n42_L (by decide +kernel)
def n62_Z : List SliceD := [(0x55555555,7,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[0,4,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
  · exact n62_s4
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(4,[]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(3,0,3)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(3,2,3)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[1,2,3,5,7,8,9,10,11,12,13,15,17,18,19,20,21,23],[0,4,6,14,16,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [2,4,8,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000]
def n62_QM : List Nat := [1,16,64,0x4000,0x10000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 11 11 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d7_0 : List (List Nat) := [[w96,w125,w146,w167,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l7_0 : LevelN true n62_T 7 n62_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3113112121101110,0x7440306350201441,0xa34324493823]) n62_cfg (LevelN_nil true n62_T 6) rfl rfl (by decide +kernel)
def n62_d7 : List (List Nat) := n62_d7_0
theorem n62_l7 : LevelN true n62_T 7 n62_d7 := n62_l7_0
def n62_x7 := toC16 n62_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len7 : 1 = n62_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 8 :=
  lowSearch n62_B n62_l7 (by decide +kernel)

def n63_T : Nat := 0x7777200077772
def n63_R : List Nat := [0,1,2,3,4]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n63_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n63_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0xcccccccc,5,[2,3,4,0],false) :=
  mkSlice (w := 2) n63_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s3 : SliceProp true n63_R n63_T (0xf0f0f0f,6,[3,4,0,1],false) :=
  mkSlice (w := 0) n63_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s4 : SliceProp true n63_R n63_T (0xffff,4,[2,3,0,1],false) :=
  mkSlice (w := 0) n63_B n6_B n6_L (by decide +kernel)
def n63_Z : List SliceD := [(0x11111111,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[2,3,4,0],false),(0xf0f0f0f,6,[3,4,0,1],false),(0xffff,4,[2,3,0,1],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
  · exact n63_s3
  · exact n63_s4
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(4,[]),(3,[]),(3,[(1,0,1)]),(3,[(2,0,1)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[1,4,5,6,8,9,10,12,13,14,16,17,18],[0,2,3,7,11,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000]
def n63_QM : List Nat := [1,4,8,0x80,0x800,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 7 7 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d6_0 : List (List Nat) := [[w96,w125,w146,w167,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_0 : LevelN true n63_T 6 n63_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1a4d2492481000,0x48e4924923018000,0x3d5b]) n63_cfg (LevelN_nil true n63_T 5) rfl rfl (by decide +kernel)
def n63_d6 : List (List Nat) := n63_d6_0
theorem n63_l6 : LevelN true n63_T 6 n63_d6 := n63_l6_0
def n63_x6 := toC16 n63_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len6 : 1 = n63_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 7 :=
  lowSearch n63_B n63_l6 (by decide +kernel)

def n69_T : Nat := 0x7aa07aa07aa07aa
def n69_R : List Nat := [0,1,2,3]
def n69_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s0 : SliceProp true n69_R n69_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n69_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s1 : SliceProp true n69_R n69_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n69_B n38_B n38_L (by decide +kernel)
def n69_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,3,1],false)]
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by
  simp only [n69_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n69_s0
  · exact n69_s1
def n69_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(1,[]),(1,[(2,1,2)])]
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400]
def n69_QM : List Nat := [1,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_0 : LevelN true n69_T 4 n69_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xac24]) n69_cfg (LevelN_nil true n69_T 3) rfl rfl (by decide +kernel)
def n69_d4 : List (List Nat) := n69_d4_0
theorem n69_l4 : LevelN true n69_T 4 n69_d4 := n69_l4_0
def n69_x4 := toC16 n69_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len4 : 1 = n69_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 5 :=
  lowSearch n69_B n69_l4 (by decide +kernel)

def n70_T : Nat := 0xbee0bee0bee0bee
def n70_R : List Nat := [0,1,2,3]
def n70_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s0 : SliceProp true n70_R n70_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n70_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s1 : SliceProp true n70_R n70_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n70_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s2 : SliceProp true n70_R n70_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n70_B n41_B n41_L (by decide +kernel)
def n70_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by
  simp only [n70_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n70_s0
  · exact n70_s1
  · exact n70_s2
def n70_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,1,2)]),(0,[(3,1,2)]),(2,[])]
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[[]],[1,2,3,5,6,7,8,9,11],[0,4,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x800]
def n70_QM : List Nat := [1,16,0x400,0x1000,0x2000,0x4000,0x8000]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d3_0 : List (List Nat) := [[w43,w96,w125,w167],[w104,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l3_0 : LevelN true n70_T 3 n70_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n70_cfg (LevelN_nil true n70_T 2) rfl rfl (by decide +kernel)
def n70_d3 : List (List Nat) := n70_d3_0
theorem n70_l3 : LevelN true n70_T 3 n70_d3 := n70_l3_0
def n70_x3 := toC16 n70_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len3 : 2 = n70_d3.length := by decide +kernel
def n70_d4_0 : List (List Nat) := [[w96,w125,w146,w167,w181],[w58,w96,w125,w146,w167],[w42,w96,w125,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l4_0 : LevelN true n70_T 4 n70_d4_0 :=
  levelStep_fast (nl := 2) (nx := n70_x3) (hintWords 8 21 [0x6d41ac]) n70_cfg n70_l3 n70_len3 rfl (by decide +kernel)
def n70_d4 : List (List Nat) := n70_d4_0
theorem n70_l4 : LevelN true n70_T 4 n70_d4 := n70_l4_0
def n70_x4 := toC16 n70_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len4 : 3 = n70_d4.length := by decide +kernel
def n70_d5_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l5_0 : LevelN true n70_T 5 n70_d5_0 :=
  levelStep_fast (nl := 3) (nx := n70_x4) (hintWords 8 21 [0x1a61840000001001,0x1e4926]) n70_cfg n70_l4 n70_len4 rfl (by decide +kernel)
def n70_d5 : List (List Nat) := n70_d5_0
theorem n70_l5 : LevelN true n70_T 5 n70_d5 := n70_l5_0
def n70_x5 := toC16 n70_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len5 : 1 = n70_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_L : LowN true n70_R n70_T 6 :=
  lowSearch n70_B n70_l5 (by decide +kernel)

def n71_T : Nat := 0x1ee01ee01ee01ee
def n71_R : List Nat := [0,1,2,3]
def n71_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n71_B n8_B n8_L (by decide +kernel)
def n71_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n71_s0
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [2,4,8,32,64,0x80,0x100]
def n71_QM : List Nat := [1,16,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_0 : LevelN true n71_T 4 n71_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x11a200000]) n71_cfg (LevelN_nil true n71_T 3) rfl rfl (by decide +kernel)
def n71_d4 : List (List Nat) := n71_d4_0
theorem n71_l4 : LevelN true n71_T 4 n71_d4 := n71_l4_0
def n71_x4 := toC16 n71_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len4 : 1 = n71_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 5 :=
  lowSearch n71_B n71_l4 (by decide +kernel)

def n72_T : Nat := 0x1beeee001beeee
def n72_R : List Nat := [0,1,2,3,4]
def n72_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,16,24),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s0 : SliceProp true n72_R n72_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n72_B n69_B n69_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s1 : SliceProp true n72_R n72_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n72_B n70_B n70_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s2 : SliceProp true n72_R n72_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n72_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s3 : SliceProp true n72_R n72_T (0xffff0000,4,[3,2,1,0],true) :=
  mkSlice (w := 16) n72_B n15_B n15_L (by decide +kernel)
def n72_Z : List SliceD := [(0x33333333,5,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff0000,4,[3,2,1,0],true)]
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by
  simp only [n72_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n72_s0
  · exact n72_s1
  · exact n72_s2
  · exact n72_s3
def n72_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[(1,0,1)]),(2,[]),(1,[]),(1,[(0,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(1,[(0,0,3)]),(1,[(3,0,3)]),(1,[(0,2,3)]),(1,[(3,2,3)])]
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14,15,16,17,19,20],[0,4,8,12,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000]
def n72_QM : List Nat := [1,16,0x100,0x1000,0x40000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 13 13 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d6_0 : List (List Nat) := [[w96,w125,w146,w167,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l6_0 : LevelN true n72_T 6 n72_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x8765333343000200,0x11000000000a119,0x11bb331143343333,0xcc]) n72_cfg (LevelN_nil true n72_T 5) rfl rfl (by decide +kernel)
def n72_d6 : List (List Nat) := n72_d6_0
theorem n72_l6 : LevelN true n72_T 6 n72_d6 := n72_l6_0
def n72_x6 := toC16 n72_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len6 : 1 = n72_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 7 :=
  lowSearch n72_B n72_l6 (by decide +kernel)

def n84_T : Nat := 0x7f207f207f207f2
def n84_R : List Nat := [0,1,2,3]
def n84_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_B : baseOK n84_T n84_R n84_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s0 : SliceProp true n84_R n84_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n84_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s1 : SliceProp true n84_R n84_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n84_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s2 : SliceProp true n84_R n84_T (0xcccc,4,[2,0,3],false) :=
  mkSlice (w := 2) n84_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s3 : SliceProp true n84_R n84_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n84_B n3_B n3_L (by decide +kernel)
def n84_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0x3333,4,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false)]
theorem n84_Z_ok : ∀ s ∈ n84_Z, SliceProp true n84_R n84_T s := by
  simp only [n84_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n84_s0
  · exact n84_s1
  · exact n84_s2
  · exact n84_s3
def n84_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(1,[(2,0,1),(1,2,3)]),(2,[(3,0,1),(2,2,3)]),(1,[(2,0,1)]),(2,[(3,0,1)]),(2,[(0,1,2)]),(1,[(2,0,2)])]
def n84_t : Tabs := (n84_C.map (mkCut true n84_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_tp : TabsP true n84_R n84_T n84_t :=
  mkTabsP (cutsGood n84_Z_ok (by decide +kernel)) (by decide +kernel)
def n84_PM : List Nat := [2,16,32,64,0x80,0x100,0x200,0x400]
def n84_QM : List Nat := [1,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def n84_C16 := toC16 n84_t.cuts
def n84_K16 := toC16 (n84_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_cfg : DagCfg true n84_R n84_T n84_E n84_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n84_PM n84_QM n84_C16 n84_K16 := mkDagCfg n84_B n84_tp (by decide +kernel)
def n84_d3_0 : List (List Nat) := [[w96,w125,w146,w172],[w96,w125,w146,w157],[w39,w125,w146,w172],[w39,w125,w146,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l3_0 : LevelN true n84_T 3 n84_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xb2c]) n84_cfg (LevelN_nil true n84_T 2) rfl rfl (by decide +kernel)
def n84_d3 : List (List Nat) := n84_d3_0
theorem n84_l3 : LevelN true n84_T 3 n84_d3 := n84_l3_0
def n84_x3 := toC16 n84_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len3 : 4 = n84_d3.length := by decide +kernel
def n84_d4_0 : List (List Nat) := [[w125,w146,w162,w167],[w39,w96,w125,w146,w167],[w39,w125,w146,w167],[w77,w96,w125,w146,w167],[w28,w96,w125,w146,w167],[w96,w125,w146,w167,w182],[w42,w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l4_0 : LevelN true n84_T 4 n84_d4_0 :=
  levelStep_fast (nl := 4) (nx := n84_x3) (hintWords 16 16 [0x76076ba32010011,0x9811dc0]) n84_cfg n84_l3 n84_len3 rfl (by decide +kernel)
def n84_d4 : List (List Nat) := n84_d4_0
theorem n84_l4 : LevelN true n84_T 4 n84_d4 := n84_l4_0
def n84_x4 := toC16 n84_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len4 : 7 = n84_d4.length := by decide +kernel
def n84_d5_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_0 : LevelN true n84_T 5 n84_d5_0 :=
  levelStep_fast (nl := 7) (nx := n84_x4) (hintWords 32 12 [0x316a0040310042,0x1082210c410380d,0x20178442]) n84_cfg n84_l4 n84_len4 rfl (by decide +kernel)
def n84_d5 : List (List Nat) := n84_d5_0
theorem n84_l5 : LevelN true n84_T 5 n84_d5 := n84_l5_0
def n84_x5 := toC16 n84_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len5 : 1 = n84_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_L : LowN true n84_R n84_T 6 :=
  lowSearch n84_B n84_l5 (by decide +kernel)

def n86_T : Nat := 0x7f807f807f807f8
def n86_R : List Nat := [0,1,2,3]
def n86_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_B : baseOK n86_T n86_R n86_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_s0 : SliceProp true n86_R n86_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n86_B n27_B n27_L (by decide +kernel)
def n86_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n86_Z_ok : ∀ s ∈ n86_Z, SliceProp true n86_R n86_T s := by
  simp only [n86_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n86_s0
def n86_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n86_t : Tabs := (n86_C.map (mkCut true n86_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_tp : TabsP true n86_R n86_T n86_t :=
  mkTabsP (cutsGood n86_Z_ok (by decide +kernel)) (by decide +kernel)
def n86_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400]
def n86_QM : List Nat := [1,2,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n86_C16 := toC16 n86_t.cuts
def n86_K16 := toC16 (n86_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_cfg : DagCfg true n86_R n86_T n86_E n86_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n86_PM n86_QM n86_C16 n86_K16 := mkDagCfg n86_B n86_tp (by decide +kernel)
def n86_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_l4_0 : LevelN true n86_T 4 n86_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x24000]) n86_cfg (LevelN_nil true n86_T 3) rfl rfl (by decide +kernel)
def n86_d4 : List (List Nat) := n86_d4_0
theorem n86_l4 : LevelN true n86_T 4 n86_d4 := n86_l4_0
def n86_x4 := toC16 n86_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_len4 : 1 = n86_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_L : LowN true n86_R n86_T 5 :=
  lowSearch n86_B n86_l4 (by decide +kernel)

def n88_T : Nat := 0x256025602560256
def n88_R : List Nat := [0,1,2,3]
def n88_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_B : baseOK n88_T n88_R n88_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_s0 : SliceProp true n88_R n88_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n88_B n8_B n8_L (by decide +kernel)
def n88_Z : List SliceD := [(0x3333,4,[0,3,2],false)]
theorem n88_Z_ok : ∀ s ∈ n88_Z, SliceProp true n88_R n88_T s := by
  simp only [n88_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n88_s0
def n88_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n88_t : Tabs := (n88_C.map (mkCut true n88_Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_tp : TabsP true n88_R n88_T n88_t :=
  mkTabsP (cutsGood n88_Z_ok (by decide +kernel)) (by decide +kernel)
def n88_PM : List Nat := [2,4,16,64,0x200]
def n88_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n88_C16 := toC16 n88_t.cuts
def n88_K16 := toC16 (n88_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_cfg : DagCfg true n88_R n88_T n88_E n88_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n88_PM n88_QM n88_C16 n88_K16 := mkDagCfg n88_B n88_tp (by decide +kernel)
def n88_d4_0 : List (List Nat) := [[w96,w125,w146,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_l4_0 : LevelN true n88_T 4 n88_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n88_cfg (LevelN_nil true n88_T 3) rfl rfl (by decide +kernel)
def n88_d4 : List (List Nat) := n88_d4_0
theorem n88_l4 : LevelN true n88_T 4 n88_d4 := n88_l4_0
def n88_x4 := toC16 n88_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_len4 : 1 = n88_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_L : LowN true n88_R n88_T 5 :=
  lowSearch n88_B n88_l4 (by decide +kernel)

def n89_T : Nat := 0x3f5f2c003f5f2c
def n89_R : List Nat := [0,1,2,3,4]
def n89_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_B : baseOK n89_T n89_R n89_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s0 : SliceProp true n89_R n89_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n89_B n84_B n84_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s1 : SliceProp true n89_R n89_T (0x33333333,5,[0,2,4,3],false) :=
  mkSlice (w := 0) n89_B n86_B n86_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s2 : SliceProp true n89_R n89_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n89_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s3 : SliceProp true n89_R n89_T (0xf0f0f0f0,5,[3,0,4,1],false) :=
  mkSlice (w := 4) n89_B n88_B n88_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s4 : SliceProp true n89_R n89_T (0xff00ff,5,[4,0,1,2],false) :=
  mkSlice (w := 0) n89_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s5 : SliceProp true n89_R n89_T (0xffff,7,[3,1,0,2],false) :=
  mkSlice (w := 0) n89_B n28_B n28_L (by decide +kernel)
def n89_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0x33333333,5,[0,2,4,3],false),(0x5050505,4,[1,3,4],false),(0xf0f0f0f0,5,[3,0,4,1],false),(0xff00ff,5,[4,0,1,2],false),(0xffff,7,[3,1,0,2],false)]
theorem n89_Z_ok : ∀ s ∈ n89_Z, SliceProp true n89_R n89_T s := by
  simp only [n89_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n89_s0
  · exact n89_s1
  · exact n89_s2
  · exact n89_s3
  · exact n89_s4
  · exact n89_s5
def n89_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(4,[]),(2,[]),(0,[]),(5,[(3,2,3)]),(5,[]),(5,[(1,0,1)]),(5,[(3,0,1)])]
def n89_t : Tabs := (n89_C.map (mkCut true n89_Z),[],[],[2,3,5,8,9,10,11,12,14,16,17,18,19,20,21],[0,1,4,6,7,13,15,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_tp : TabsP true n89_R n89_T n89_t :=
  mkTabsP (cutsGood n89_Z_ok (by decide +kernel)) (by decide +kernel)
def n89_PM : List Nat := [4,8,32,0x100,0x200,0x400,0x800,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n89_QM : List Nat := [1,2,16,64,0x80,0x2000,0x8000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n89_C16 := toC16 n89_t.cuts
def n89_K16 := toC16 (n89_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_cfg : DagCfg true n89_R n89_T n89_E n89_t 9 9 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n89_PM n89_QM n89_C16 n89_K16 := mkDagCfg n89_B n89_tp (by decide +kernel)
def n89_d7_0 : List (List Nat) := [[w96,w125,w146,w167,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_l7_0 : LevelN true n89_T 7 n89_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x4323425300431341,0x6128177230014436,0x62620303030261]) n89_cfg (LevelN_nil true n89_T 6) rfl rfl (by decide +kernel)
def n89_d7 : List (List Nat) := n89_d7_0
theorem n89_l7 : LevelN true n89_T 7 n89_d7 := n89_l7_0
def n89_x7 := toC16 n89_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_len7 : 1 = n89_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_L : LowN true n89_R n89_T 8 :=
  lowSearch n89_B n89_l7 (by decide +kernel)

def n114_T : Nat := 0x1515153a3f153f38
def n114_R : List Nat := [0,1,2,3,4,5]
def n114_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16),(5,1,33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_B : baseOK n114_T n114_R n114_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s0 : SliceProp true n114_R n114_T (0x55555555,4,[3,4,2,1],false) :=
  mkSlice (w := 0) n114_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s1 : SliceProp true n114_R n114_T (0xcccccccccccccccc,7,[3,4,5,0,2],false) :=
  mkSlice (w := 2) n114_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s2 : SliceProp true n114_R n114_T (0xf0f0f0f0f0f0f0f0,5,[1,0,5,4,3],true) :=
  mkSlice (w := 4) n114_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s3 : SliceProp true n114_R n114_T (0xffffffff,8,[3,4,0,2,1],false) :=
  mkSlice (w := 0) n114_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s4 : SliceProp true n114_R n114_T (0xffffffff00000000,7,[2,1,3,4,0],false) :=
  mkSlice (w := 32) n114_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s5 : SliceProp true n114_R n114_T (0x2222222222222222,5,[2,3,4,5],false) :=
  mkSlice (w := 1) n114_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s6 : SliceProp true n114_R n114_T (0x8888888888888888,4,[2,5,4,3],true) :=
  mkSlice (w := 3) n114_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s7 : SliceProp true n114_R n114_T (0xa5a5a5a5a5a5a5a5,7,[3,4,5,1,0],false) :=
  mkEqSlice (src := 0) (dst := 2) n114_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s8 : SliceProp true n114_R n114_T (0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false) :=
  mkSlice (w := 1) n114_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s9 : SliceProp true n114_R n114_T (0xa0a0a0a0a0a0a0a0,4,[1,5,4,3],true) :=
  mkSlice (w := 5) n114_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s10 : SliceProp true n114_R n114_T (0x550055,3,[4,2,1],false) :=
  mkSlice (w := 0) n114_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s11 : SliceProp true n114_R n114_T (0xaa00aa00aa00aa,5,[5,1,2,4],false) :=
  mkSlice (w := 1) n114_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s12 : SliceProp true n114_R n114_T (0x5555,3,[3,2,1],false) :=
  mkSlice (w := 0) n114_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s13 : SliceProp true n114_R n114_T (0xaaaa0000aaaa,7,[1,2,3,5],false) :=
  mkSlice (w := 1) n114_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s14 : SliceProp true n114_R n114_T (0xaaaaaaaa55555555,7,[2,1,3,4,0],false) :=
  mkEqSlice (src := 0) (dst := 5) n114_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s15 : SliceProp true n114_R n114_T (0xaaaaaaaa,5,[3,4,1,2],false) :=
  mkSlice (w := 1) n114_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s16 : SliceProp true n114_R n114_T (0x5555555500000000,4,[3,4,2,1],false) :=
  mkSlice (w := 32) n114_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s17 : SliceProp true n114_R n114_T (0xc0c0c0c0c0c0c0c,6,[3,4,5,0],false) :=
  mkSlice (w := 2) n114_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s18 : SliceProp true n114_R n114_T (0x3030303030303030,4,[0,5,4,3],true) :=
  mkSlice (w := 4) n114_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s19 : SliceProp true n114_R n114_T (0xcc33cc33cc33cc33,8,[5,4,0,1,2],false) :=
  mkEqSlice (src := 1) (dst := 3) n114_B n89_B n89_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s20 : SliceProp true n114_R n114_T (0x33003300330033,5,[2,5,4,0],false) :=
  mkSlice (w := 0) n114_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s21 : SliceProp true n114_R n114_T (0xcc00cc,4,[0,4,2],false) :=
  mkSlice (w := 2) n114_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s22 : SliceProp true n114_R n114_T (0x333300003333,5,[2,3,0,5],false) :=
  mkSlice (w := 0) n114_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s23 : SliceProp true n114_R n114_T (0xcccc0000cccc,5,[0,3,5,2],false) :=
  mkSlice (w := 2) n114_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s24 : SliceProp true n114_R n114_T (0x33333333,4,[3,2,4,0],false) :=
  mkSlice (w := 0) n114_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s25 : SliceProp true n114_R n114_T (0xcccccccc,5,[3,0,4,2],false) :=
  mkSlice (w := 2) n114_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s26 : SliceProp true n114_R n114_T (0x3333333300000000,5,[2,3,4,0],false) :=
  mkSlice (w := 32) n114_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s27 : SliceProp true n114_R n114_T (0xcccccccc00000000,5,[3,4,0,2],false) :=
  mkSlice (w := 34) n114_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s28 : SliceProp true n114_R n114_T (0xf000f000f000f,5,[1,5,4,0],false) :=
  mkSlice (w := 0) n114_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s29 : SliceProp true n114_R n114_T (0xf0f00000f0f,6,[1,3,0,5],false) :=
  mkSlice (w := 0) n114_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s30 : SliceProp true n114_R n114_T (0xf0f0f0f,5,[3,1,4,0],false) :=
  mkSlice (w := 0) n114_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s31 : SliceProp true n114_R n114_T (0x303030300000000,4,[3,4,0],false) :=
  mkSlice (w := 32) n114_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s32 : SliceProp true n114_R n114_T (0xff000000ff,5,[0,5,2,1],false) :=
  mkSlice (w := 0) n114_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s33 : SliceProp true n114_R n114_T (0xff00ff,7,[2,1,4,0],false) :=
  mkSlice (w := 0) n114_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s34 : SliceProp true n114_R n114_T (0xff00ff00000000,6,[0,4,2,1],false) :=
  mkSlice (w := 32) n114_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s35 : SliceProp true n114_R n114_T (0xffff,5,[3,0,2,1],false) :=
  mkSlice (w := 0) n114_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s36 : SliceProp true n114_R n114_T (0xffff00000000,6,[0,3,2,1],false) :=
  mkSlice (w := 32) n114_B n55_B n55_L (by decide +kernel)
def n114_Z : List SliceD := [(0x55555555,4,[3,4,2,1],false),(0xcccccccccccccccc,7,[3,4,5,0,2],false),(0xf0f0f0f0f0f0f0f0,5,[1,0,5,4,3],true),(0xffffffff,8,[3,4,0,2,1],false),(0xffffffff00000000,7,[2,1,3,4,0],false),(0x2222222222222222,5,[2,3,4,5],false),(0x8888888888888888,4,[2,5,4,3],true),(0xa5a5a5a5a5a5a5a5,7,[3,4,5,1,0],false),(0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false),(0xa0a0a0a0a0a0a0a0,4,[1,5,4,3],true),(0x550055,3,[4,2,1],false),(0xaa00aa00aa00aa,5,[5,1,2,4],false),(0x5555,3,[3,2,1],false),(0xaaaa0000aaaa,7,[1,2,3,5],false),(0xaaaaaaaa55555555,7,[2,1,3,4,0],false),(0xaaaaaaaa,5,[3,4,1,2],false),(0x5555555500000000,4,[3,4,2,1],false),(0xc0c0c0c0c0c0c0c,6,[3,4,5,0],false),(0x3030303030303030,4,[0,5,4,3],true),(0xcc33cc33cc33cc33,8,[5,4,0,1,2],false),(0x33003300330033,5,[2,5,4,0],false),(0xcc00cc,4,[0,4,2],false),(0x333300003333,5,[2,3,0,5],false),(0xcccc0000cccc,5,[0,3,5,2],false),(0x33333333,4,[3,2,4,0],false),(0xcccccccc,5,[3,0,4,2],false),(0x3333333300000000,5,[2,3,4,0],false),(0xcccccccc00000000,5,[3,4,0,2],false),(0xf000f000f000f,5,[1,5,4,0],false),(0xf0f00000f0f,6,[1,3,0,5],false),(0xf0f0f0f,5,[3,1,4,0],false),(0x303030300000000,4,[3,4,0],false),(0xff000000ff,5,[0,5,2,1],false),(0xff00ff,7,[2,1,4,0],false),(0xff00ff00000000,6,[0,4,2,1],false),(0xffff,5,[3,0,2,1],false),(0xffff00000000,6,[0,3,2,1],false)]
theorem n114_Z_ok : ∀ s ∈ n114_Z, SliceProp true n114_R n114_T s := by
  simp only [n114_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n114_s0
  · exact n114_s1
  · exact n114_s2
  · exact n114_s3
  · exact n114_s4
  · exact n114_s5
  · exact n114_s6
  · exact n114_s7
  · exact n114_s8
  · exact n114_s9
  · exact n114_s10
  · exact n114_s11
  · exact n114_s12
  · exact n114_s13
  · exact n114_s14
  · exact n114_s15
  · exact n114_s16
  · exact n114_s17
  · exact n114_s18
  · exact n114_s19
  · exact n114_s20
  · exact n114_s21
  · exact n114_s22
  · exact n114_s23
  · exact n114_s24
  · exact n114_s25
  · exact n114_s26
  · exact n114_s27
  · exact n114_s28
  · exact n114_s29
  · exact n114_s30
  · exact n114_s31
  · exact n114_s32
  · exact n114_s33
  · exact n114_s34
  · exact n114_s35
  · exact n114_s36
def n114_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(10,[]),(6,[]),(2,[]),(11,[]),(18,[]),(16,[]),(12,[]),(22,[]),(23,[]),(30,[]),(8,[]),(25,[]),(3,[]),(26,[]),(4,[]),(28,[]),(3,[(1,1,3)]),(32,[]),(3,[(1,0,1)]),(3,[(3,0,1)]),(13,[]),(1,[]),(34,[]),(36,[]),(17,[]),(19,[]),(33,[]),(5,[]),(31,[]),(9,[]),(7,[]),(20,[]),(13,[(1,0,1)]),(24,[]),(13,[(1,1,2),(1,0,4)]),(31,[(1,0,1)]),(8,[(1,1,2)]),(20,[(1,0,2)]),(13,[(1,0,1),(3,2,4)]),(26,[(1,1,2)]),(13,[(1,0,2)]),(23,[(1,1,3)]),(13,[(1,0,2),(1,1,2)]),(3,[(0,2,4)]),(30,[(0,1,3)]),(19,[(3,3,4)]),(13,[(3,0,1)]),(27,[]),(27,[(1,0,1)]),(21,[]),(13,[(1,1,2)]),(4,[(1,0,2)]),(30,[(1,0,2)]),(4,[(1,2,3)]),(13,[(2,1,2)]),(13,[(2,0,2)]),(5,[(1,1,2)]),(17,[(1,0,1)]),(25,[(1,0,2)]),(29,[]),(33,[(3,0,3)]),(34,[(2,0,2)]),(3,[(2,2,3)]),(1,[(2,3,4)]),(11,[(1,0,1)]),(36,[(2,0,2)]),(19,[(0,2,4)]),(35,[]),(32,[(2,0,2)]),(8,[(3,1,2)]),(33,[(3,0,3),(1,2,4)]),(13,[(3,1,2)]),(0,[(1,0,1)]),(16,[(1,0,1)]),(21,[(2,0,2)]),(33,[(0,1,3),(1,0,4)]),(3,[(3,0,2)]),(33,[(0,1,3)]),(34,[(2,2,3)]),(3,[(3,0,2),(1,0,3)]),(3,[(3,0,2),(1,0,1)]),(17,[(3,0,3)]),(17,[(3,0,3),(1,0,1)]),(33,[(0,0,3)]),(34,[(1,0,2)]),(3,[(3,0,2),(1,3,5)]),(33,[(0,0,1),(2,3,4)]),(13,[(0,0,1)]),(23,[(2,0,3)]),(30,[(3,0,3)]),(33,[(0,0,1)]),(13,[(0,0,1),(1,2,4)]),(30,[(3,0,3),(1,0,2)]),(33,[(0,0,1),(1,2,4)]),(29,[(3,1,2)]),(34,[(0,2,3)]),(1,[(1,0,4)]),(5,[(1,0,1)]),(13,[(0,0,1),(1,1,2)]),(17,[(1,0,1),(3,0,3)]),(11,[(1,2,3)]),(33,[(0,0,1),(2,2,4)]),(33,[(0,0,1),(1,0,2)]),(25,[(3,0,1)]),(25,[(3,0,1),(1,0,2)]),(13,[(2,0,1)]),(33,[(3,0,1)]),(13,[(2,0,1),(1,1,2)]),(33,[(3,0,1),(1,0,2)]),(13,[(3,0,1),(1,2,4)]),(3,[(1,0,3),(3,0,2)]),(3,[(1,0,1),(3,0,2)]),(33,[(0,1,2)]),(33,[(0,1,2),(1,0,4)]),(11,[(1,1,3)]),(33,[(2,1,2),(1,0,4)]),(11,[(2,1,3)]),(33,[(2,1,2)]),(22,[(1,0,1)]),(26,[(1,1,2),(1,0,4)]),(13,[(3,0,2),(1,1,4)]),(20,[(2,0,2)]),(22,[(2,0,1)]),(26,[(1,1,2),(2,0,4)]),(13,[(3,0,2)]),(4,[(1,2,3),(0,0,5)]),(33,[(0,0,2)]),(4,[(1,2,3),(1,0,5)]),(33,[(1,0,2)]),(11,[(2,2,3)]),(4,[(1,2,3),(2,0,5)]),(33,[(2,0,2)]),(4,[(1,2,3),(3,0,5)]),(13,[(3,1,2),(1,0,4)]),(33,[(3,0,2),(2,1,4)]),(33,[(3,0,2)]),(20,[(0,1,3)]),(22,[(0,2,3)]),(13,[(0,0,1),(1,3,4)]),(25,[(2,1,3)]),(25,[(1,0,3)]),(30,[(1,0,3)]),(25,[(1,2,3)]),(23,[(0,0,2)]),(3,[(3,3,4)]),(19,[(0,0,2)]),(15,[]),(14,[]),(23,[(2,0,2)]),(22,[(2,2,3)]),(20,[(3,1,3)]),(8,[(2,0,3)]),(8,[(1,0,3)]),(28,[(3,1,3)]),(13,[(0,0,1),(2,3,4)]),(15,[(1,0,1)]),(27,[(1,0,3)]),(27,[(1,1,3)]),(29,[(2,2,3)]),(17,[(3,2,3)]),(26,[(1,0,1)]),(26,[(2,0,1)]),(32,[(2,0,1)]),(17,[(3,2,3),(1,0,1)]),(13,[(0,0,1),(2,1,2)]),(13,[(2,0,1),(2,1,2)]),(11,[(2,0,1)]),(3,[(1,0,3)]),(36,[(1,1,2)]),(11,[(2,0,2)]),(4,[(2,0,2)]),(3,[(1,0,1),(1,3,5)]),(34,[(1,1,2)]),(15,[(3,0,1)]),(36,[(3,1,2)]),(3,[(1,0,1),(3,3,5)]),(32,[(0,0,1)]),(29,[(1,1,2)]),(30,[(3,0,1)]),(34,[(0,0,1),(1,2,4)]),(34,[(0,0,1)]),(21,[(1,1,2)]),(34,[(2,0,1)]),(34,[(0,2,3),(1,1,2)]),(28,[(2,0,2)]),(25,[(3,0,2)]),(27,[(3,0,1)]),(4,[(3,2,3)]),(13,[(1,1,2),(2,0,1)]),(3,[(3,3,4),(1,1,3)]),(26,[(1,0,2)]),(26,[(1,0,2),(1,1,2)]),(5,[(3,1,2)]),(26,[(3,1,2)]),(23,[(2,1,2)]),(36,[(2,2,3)]),(13,[(2,0,2),(3,0,1)]),(13,[(2,0,2),(1,1,4)]),(4,[(1,0,3)]),(3,[(3,1,4)]),(13,[(1,0,3)]),(3,[(1,0,3),(3,1,5)]),(34,[(3,1,2)]),(11,[(1,0,2)]),(3,[(1,1,3),(1,0,1)]),(1,[(1,1,4)]),(29,[(2,0,1)]),(3,[(1,0,1),(1,1,3)]),(13,[(1,1,3)]),(34,[(2,1,2)]),(29,[(0,1,2)]),(33,[(0,2,3),(1,0,4)]),(32,[(1,0,2)]),(33,[(0,2,3),(1,0,2)]),(33,[(0,2,3)]),(13,[(0,0,2)]),(13,[(3,1,2),(2,0,4)]),(33,[(3,2,3),(1,0,4)]),(13,[(3,1,2),(2,1,2)]),(13,[(3,1,2),(1,1,2)]),(13,[(0,1,2)]),(33,[(3,2,3)]),(33,[(3,2,3),(1,0,2)]),(21,[(2,1,2)]),(33,[(3,2,3),(3,0,2)]),(29,[(0,0,1)]),(17,[(3,0,1),(1,0,1)]),(33,[(2,0,2),(2,3,4)]),(28,[(1,0,2)]),(30,[(2,1,2)])]
def n114_t : Tabs := (n114_C.map (mkCut true n114_Z),[],[[]],[3,4,5,8,9,10,11,12,13,16,18,20,24,25,26,27,28,29,33,35,36,37,40,42,44,48,50,52,56,58,60],[0,1,2,6,7,14,15,17,19,21,22,23,30,31,32,34,38,39,41,43,45,46,47,49,51,53,54,55,57,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_tp : TabsP true n114_R n114_T n114_t :=
  mkTabsP (cutsGood n114_Z_ok (by decide +kernel)) (by decide +kernel)
def n114_PM : List Nat := [8,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x10000000000,0x40000000000,0x100000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x100000000000000,0x400000000000000,0x1000000000000000]
def n114_QM : List Nat := [1,2,4,64,0x80,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x40000000,0x80000000,0x100000000,0x400000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n114_C16 := toC16 n114_t.cuts
def n114_K16 := toC16 (n114_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_cfg : DagCfg true n114_R n114_T n114_E n114_t 231 231 8589934591 31 33 8589934592 0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n114_PM n114_QM n114_C16 n114_K16 := mkDagCfg n114_B n114_tp (by decide +kernel)
def n114_d5_0 : List (List Nat) := [[w28,w85,w125,w146,w198,w202],[w28,w125,w133,w146,w191,w202],[w28,w82,w125,w146,w198,w202],[w28,w82,w105,w125,w200,w202],[w28,w41,w82,w125,w200,w202],[w28,w82,w125,w146,w194,w202],[w28,w54,w84,w146,w191,w202],[w23,w88,w125,w146,w198],[w23,w85,w125,w146,w198,w202],[w96,w111,w125,w167,w200,w202],[w82,w125,w146,w168,w200,w202],[w8,w96,w109,w167,w200,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l5_0 : LevelN true n114_T 5 n114_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 9 [0x176eddbaa1465]) n114_cfg (LevelN_nil true n114_T 4) rfl rfl (by decide +kernel)
def n114_d5 : List (List Nat) := n114_d5_0
theorem n114_l5 : LevelN true n114_T 5 n114_d5 := n114_l5_0
def n114_x5 := toC16 n114_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len5 : 12 = n114_d5.length := by decide +kernel
def n114_d6_0 : List (List Nat) := [[w96,w125,w146,w167,w191,w201,w202],[w54,w96,w146,w167,w191,w195,w202],[w96,w125,w146,w167,w195,w200,w202],[w44,w96,w125,w146,w167,w195,w202],[w45,w96,w125,w146,w167,w191,w202],[w67,w96,w125,w146,w167,w191,w202],[w71,w96,w125,w146,w167,w191,w202],[w39,w82,w125,w146,w167,w200,w202],[w39,w96,w125,w150,w167,w191,w202],[w39,w96,w110,w146,w167,w191,w202],[w28,w96,w125,w146,w152,w191,w202],[w24,w28,w54,w96,w146,w191,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_0 : LevelN true n114_T 6 n114_d6_0 :=
  levelStep_fast (nl := 12) (nx := n114_x5) (hintWords 128 9 [0x912200a6109c226,0x329ec82209810435]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_1 : List (List Nat) := [[w23,w96,w125,w146,w191,w202],[w28,w52,w125,w146,w191,w202],[w28,w96,w125,w146,w198,w202],[w28,w82,w105,w125,w146,w191,w202],[w28,w96,w125,w146,w191,w198,w202],[w28,w60,w96,w125,w146,w202],[w28,w96,w105,w125,w191,w200,w202],[w28,w82,w125,w146,w165,w191,w202],[w13,w28,w96,w125,w146,w191,w202],[w28,w41,w82,w125,w146,w191,w202],[w28,w41,w96,w125,w191,w200,w202],[w28,w96,w125,w146,w191,w194,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_1 : LevelN true n114_T 6 n114_d6_1 :=
  levelStep_fast (nl := 12) (nx := n114_x5) (hintWords 256 8 [0x3949494908494949,0x4949494949574949,0x4912494949084949,0x808202049493249,0x395e5d3939e72828,0x4a12e949e849045d,0x39e904490808ea49,0x28202008085e0449,0x3912122012121228,0x1267ea655d39665d,0x32494a4904490453,0x49ec04496deb12eb,0x3204]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_2 : List (List Nat) := [[w28,w54,w82,w125,w146,w191,w202],[w9,w28,w54,w96,w146,w191,w202],[w28,w82,w125,w146,w200,w202],[w28,w96,w125,w146,w164,w191,w202],[w28,w86,w125,w146,w191,w202],[w28,w84,w125,w146,w191,w202],[w28,w96,w125,w146,w150,w191,w202],[w28,w96,w125,w156,w191,w202],[w28,w96,w112,w125,w191,w202],[w28,w87,w125,w146,w191,w200,w202],[w28,w87,w125,w146,w191,w202],[w28,w83,w125,w146,w191,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_2 : LevelN true n114_T 6 n114_d6_2 :=
  levelStep_fast (nl := 12) (nx := n114_x5) (hintWords 256 8 [0x6565324fed0912ec,0x1212ebea25120404,0x4904494949494972,0x4949495353325349,0x4949324949044949,0x97726262074ed20,0x7932693212127878,0x7c097b25257a7a69,0x326925121225257c,0x1212252512256925,0x449494949490412,0x4949494949494949,0x4949044949494549,0x2525494932]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_3 : List (List Nat) := [[w28,w96,w129,w146,w191,w202],[w28,w96,w110,w146,w191,w202],[w23,w88,w125,w146,w180,w184],[w88,w96,w125,w146,w180,w198],[w96,w108,w125,w146,w167,w191],[w2,w52,w125,w146,w167,w191],[w2,w96,w125,w146,w180,w191],[w2,w96,w125,w146,w167,w198],[w2,w96,w125,w146,w180,w198],[w2,w96,w125,w146,w167,w191,w198],[w2,w60,w96,w125,w146,w167],[w2,w96,w105,w125,w167,w191,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_3 : LevelN true n114_T 6 n114_d6_3 :=
  levelStep_fast (nl := 12) (nx := n114_x5) (hintWords 256 8 [0x1212313109091212,0x2020206986326932,0x1220202828080820,0x2020393987873912,0x8e1c0e0e12122020,0x15a5a5a5a5a5a5a,0x3528288989ee5c89,0x3989893535353535,0x280128018a8aee89,0x282828289c9c9c28,0x4949010101019696,0x4949352807014949,0x3528079628284949,0x3528969639972828,0x9696969639972828,0xa3a328a328283528,0x2897399707962828,0xa5a4a39797]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_4 : List (List Nat) := [[w2,w41,w96,w125,w167,w191,w200],[w2,w96,w125,w146,w167,w191,w194],[w10,w96,w125,w146,w167,w191],[w2,w96,w125,w156,w167,w191],[w2,w96,w112,w125,w167,w191],[w12,w96,w125,w146,w167,w191],[w2,w83,w125,w146,w167,w191],[w2,w96,w129,w146,w167,w191],[w2,w96,w110,w146,w167,w191],[w23,w52,w125,w146,w191,w202],[w0,w52,w125,w146,w167,w191],[w82,w96,w125,w146,w180,w191,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_4 : LevelN true n114_T 6 n114_d6_4 :=
  levelStep_fast (nl := 12) (nx := n114_x5) (hintWords 256 8 [0x9c2828010195a631,0xa378783b3b96969c,0x7c31253b3b959579,0x25a32525a325257c,0x19595a331a331a3,0xae9c9c9c9c01359c,0x49494901010101af,0x313b3b0701252549,0x288928959586a331,0x2828283997282828,0x499696a3a3979728,0x4939494949084949,0x4949010149495749,0x49494907014949]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_5 : List (List Nat) := [[w8,w96,w125,w146,w180,w191,w202],[w85,w96,w125,w146,w167,w198,w202],[w7,w96,w125,w146,w167,w198,w202],[w23,w96,w125,w146,w198,w202],[w85,w96,w125,w146,w180,w198,w202],[w7,w96,w125,w146,w180,w198,w202],[w96,w125,w133,w146,w167,w191,w202],[w96,w105,w125,w160,w167,w191,w202],[w82,w96,w125,w146,w167,w198,w202],[w82,w96,w105,w125,w167,w200,w202],[w96,w111,w125,w146,w167,w191,w202],[w8,w96,w125,w146,w167,w198,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_5 : LevelN true n114_T 6 n114_d6_5 :=
  levelStep_fast (nl := 12) (nx := n114_x5) (hintWords 256 8 [0x2020b2e708200815,0x5d3939ef28280808,0x45cef08205d39ee,0xb4120101080801e8,0x804eab6e908207b,0x45cf0080115]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_6 : List (List Nat) := [[w8,w96,w105,w125,w167,w200,w202],[w61,w96,w125,w167,w191,w200,w202],[w96,w125,w146,w167,w191,w197,w202],[w41,w96,w125,w160,w167,w191,w202],[w41,w82,w96,w125,w167,w200,w202],[w8,w41,w96,w125,w167,w200,w202],[w54,w89,w96,w146,w167,w184],[w82,w96,w125,w146,w167,w194,w202],[w8,w96,w125,w146,w167,w194,w202],[w96,w102,w125,w146,w167,w191,w202],[w57,w96,w125,w146,w167,w191,w202],[w54,w84,w96,w146,w167,w191,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_6 : LevelN true n114_T 6 n114_d6_6 :=
  levelStep_fast (nl := 12) (nx := n114_x5) (hintWords 256 8 [0x1073c3a2626b6f0,0x1c0e0e22223aeb7b,0x404ec32328a8a32,0xed3109090901]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_7 : List (List Nat) := [[w89,w96,w125,w146,w161,w167,w184],[w96,w125,w146,w170,w191,w200,w202],[w96,w125,w150,w167,w190,w191,w202],[w5,w82,w125,w146,w167,w200,w202],[w8,w96,w109,w146,w167,w191,w202],[w8,w56,w96,w146,w167,w191,w202],[w8,w96,w125,w149,w167,w200,w202],[w96,w109,w146,w149,w167,w191,w202],[w56,w96,w146,w149,w167,w191,w202],[w96,w125,w149,w167,w191,w200,w202],[w11,w96,w125,w149,w167,w191,w202],[w8,w96,w125,w144,w167,w200,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_7 : LevelN true n114_T 6 n114_d6_7 :=
  levelStep_fast (nl := 12) (nx := n114_x5) (hintWords 256 8 [0x908090826302222,0xd925f1d535cf0108,0x26d50809f2d586f2,0x7adc01db01]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_8 : List (List Nat) := [[w8,w87,w125,w146,w167,w200,w202],[w96,w125,w150,w167,w191,w200,w202],[w96,w125,w146,w168,w191,w200,w202],[w96,w125,w146,w169,w191,w200,w202],[w27,w83,w125,w146,w191,w202],[w1,w83,w125,w146,w167,w191]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_8 : LevelN true n114_T 6 n114_d6_8 :=
  levelStep_fast (nl := 12) (nx := n114_x5) (hintWords 256 8 [0x13701f1cf012604,0x491201e308268012,0x4949494549494949,0x25254949e4494945,0x2525494949490101,0x701]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6 : List (List Nat) := (((n114_d6_0 ++ n114_d6_1) ++ (n114_d6_2 ++ n114_d6_3)) ++ ((n114_d6_4 ++ n114_d6_5) ++ (n114_d6_6 ++ (n114_d6_7 ++ n114_d6_8))))
theorem n114_l6 : LevelN true n114_T 6 n114_d6 := (LevelN_append (LevelN_append (LevelN_append n114_l6_0 n114_l6_1) (LevelN_append n114_l6_2 n114_l6_3)) (LevelN_append (LevelN_append n114_l6_4 n114_l6_5) (LevelN_append n114_l6_6 (LevelN_append n114_l6_7 n114_l6_8))))
def n114_x6 := toC16 n114_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len6 : 102 = n114_d6.length := by decide +kernel
def n114_d7_0 : List (List Nat) := [[w96,w105,w158,w167,w184,w202],[w96,w125,w146,w167,w183,w184,w202],[w96,w125,w146,w158,w167,w191,w202],[w54,w96,w146,w167,w176,w184,w202],[w96,w125,w146,w176,w182,w184,w202],[w54,w68,w96,w146,w167,w191,w202],[w96,w125,w146,w167,w191,w195,w202],[w68,w96,w125,w146,w167,w191,w200,w202],[w44,w68,w96,w125,w146,w167,w191,w202],[w96,w125,w146,w167,w191,w193,w202],[w96,w125,w146,w167,w191,w196,w202],[w39,w79,w125,w146,w167,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_0 : LevelN true n114_T 7 n114_d7_0 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 256 8 [0x302020808080205,0x208022002200203,0x20e0e021c220208,0x8050808051d0805,0x508080508080508,0x2003200822050822,0x808080308032020,0x200808030e032203,0x22220e0e22080808,0x303000202220808,0x303200302020202,0x303020303040302,0x2303072020032003,0x120200306030003,0x2121200401040101,0x2004250820200824,0x101012509040904,0x11224e712012020,0x228280808012828,0x202020202020208,0x503030505020202,0x200e022002202002,0x2005051d2b00002a,0x505050505050505,0x501050505050105,0x804042025050008,0xe820202025090908,0x825252520313120,0x101012920282808,0x8e8202929040104,0x35eae90904090408,0x808080808eb35e7,0x128280101012828,0x826ec01e70112e9,0x8320112ed013732,0x4010101393912ea,0x909323939390401,0x3a35393504080408,0x131310909090909,0x3628392832013901,0x104010101331001,0x809083a3a333304,0x1012041204353509,0x1011024373c1033,0x8000001282801,0x105000500000000,0x5000000001e00,0x101050500]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_1 : List (List Nat) := [[w39,w96,w125,w146,w167,w184,w203],[w39,w92,w125,w146,w167,w184,w202],[w96,w125,w146,w167,w191,w192,w202],[w5,w96,w125,w146,w167,w191,w202],[w39,w82,w125,w146,w167,w191,w202],[w39,w96,w119,w125,w146,w167,w191,w202],[w9,w39,w96,w125,w146,w167,w191,w202],[w39,w96,w125,w146,w167,w191,w200,w202],[w39,w44,w96,w125,w146,w167,w191,w202],[w28,w96,w125,w146,w152,w167,w184,w202],[w24,w28,w54,w96,w146,w167,w184,w202],[w24,w28,w96,w125,w146,w182,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_1 : LevelN true n114_T 7 n114_d7_1 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 256 8 [0x606300506060606,0x41063e0605060805,0x606060608064206,0x50606060605,0x800003e3e0505,0x105000500000000,0x1e000000,0x100060505000005,0x145014501252501,0x2525450401041025,0x435252509080908,0x4733253337460435,0x2528320125010147,0x109010101013628,0x2501370101480108,0x4501494901010101,0x1014a4a07010101,0x101010401010110,0x10101014b010145,0x145ee0401494935,0x4080125014a4a07,0xef01040108250101,0x12250832013e2925,0x370401ee04010401,0x104122504010401,0x30300030045f03a,0xf11e021e04204c04,0xf23204054f023202,0x50170b020b1e322a,0x204e04]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_2 : List (List Nat) := [[w24,w28,w96,w125,w146,w191,w202],[w22,w28,w96,w125,w146,w191,w202],[w26,w28,w96,w125,w146,w191,w202],[w96,w113,w146,w167,w184,w202],[w20,w28,w96,w125,w146,w191,w202],[w23,w96,w125,w146,w167,w184,w202],[w28,w52,w125,w146,w167,w184,w202],[w28,w96,w125,w146,w180,w184,w202],[w28,w96,w125,w146,w167,w187,w202],[w28,w96,w105,w125,w182,w184,w202],[w28,w96,w105,w125,w146,w191,w202],[w28,w96,w125,w146,w165,w191,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_2 : LevelN true n114_T 7 n114_d7_2 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 256 8 [0x4904493249494949,0x49124929492549f1,0x4951494949174949,0x4904494949044949,0x49494e4949044949,0x492049494949f220,0x4939492549534904,0x4949494949494912,0x4904494904044949,0x4949324949044949,0x493d494949493253,0x4933490449204932,0x4949491749494912,0x4949490449494951,0x5449490449494904,0x1e0804041e054949,0x1e041e041e03031e,0x41e04221e041e04,0x405050303051e04,0x805080504040508,0x304082205082205,0x808030803040404,0x404030e03220308,0x2204042204040404,0x4949494922080822,0x4904492049324910,0x4949494949124925,0x4904494949490449,0x3d49490449494904,0x500020300004949,0x700010009030300,0x700,0xb00005700000100,0x101f3070101,0x59000000000400,0x1000a00050005,0x70007,0x320000010000,0x200101f40701010b,0x5050a052a2a0520,0x40804202002050a,0x220e0e22085c5c08,0x1c5b5a1c20020220,0x2020f55c201e1e5a,0x50a050909052020,0x85f5f08201c0a05,0x20201c20220e0e22,0x20200b5a1c5e5a1c,0x200420202020f55f,0x612a522a20042004,0x6210622020200a0a,0x201e1e5a625b5a62,0x631e1e2020202032,0x4920201063206020,0x2004f32049042004,0x2004492828080864,0xf6392004f4204904,0x20205d395b5d3939,0x2020f5f720202520,0x204a174a2049f812,0x2053202025205149,0x449202025f92060,0x449282809080449,0x2132693221fa0449,0x2025252520252069,0x4a4a4912fb321220,73]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_3 : List (List Nat) := [[w28,w41,w96,w125,w182,w184,w202],[w28,w41,w96,w125,w146,w191,w202],[w25,w96,w125,w146,w167,w184,w202],[w28,w96,w125,w146,w175,w184,w202],[w28,w54,w96,w125,w146,w191,w202],[w28,w82,w125,w146,w191,w202],[w28,w96,w119,w125,w146,w191,w202],[w28,w96,w125,w146,w191,w199,w202],[w9,w28,w96,w125,w146,w191,w202],[w28,w59,w96,w125,w146,w191,w202],[w28,w96,w125,w143,w146,w191,w202],[w28,w96,w125,w146,w191,w200,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_3 : LevelN true n114_T 7 n114_d7_3 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 512 7 [0xa83c200f0783c04,0x783c200f0783c2a,0x783c6b190783c1e,0x1240849360783c1e,0xa05008040804004,0x804020248100849,0x12892121014c4032,0x1ac64391cbf0924a,0x3f44a20100807239,0x140602000000053,0x4000280c0600,0x1c0007,0x84020008040000,0x240802010281402,0x1a0160b010086404,0x783c20101a01632,0x80084902124646e,0xa05009040c9e420,0x806425248100849,0x128921212bf82420,0x944aff12894924a,0x804a20348946469,0x1249232194006425,0x1240849021249204,0x109204248109204,0x1249249020109204,0x489212248489249,0x489204020102449,0x3f1f4f6191249249,0x12892120904824ff,0x48250109048924a,0x1289249251289212,0x124084910080924a,0x109228140201004,0x1c46439090480849,0x820420100807239,0x124944a248484025,0x1cc4020100802420,0x101008248241073,0x485028020c80849,0x109204818c89212,0x1a45232348c80832,0x482420090806453,0x14c4a321294ca612,0x124924a251244020,0x249209020100820,0x1244004020104049,0x944105100804104,0x1282e4a101246420,0x1d4ea20101449220,0xe42412140a01008,0x8200201c8e4ec32,0x109204248484020,0x1245028048204020,0x482432091240804,0x820e250904a0c53,0x482449251289220,0x4840693e8c8d232,0x12424120914c2420,0x1f8fc12090109204,0x942412021240849,0x8064202e894fe5d,0x1289212090942412,0x48241209094924a,0x48661219994ca12,0xcc0849020dc7849,0xce021219a010004,0x10920484c209212,0xcc6681408cc0833,0x8064202994dfaf9,0x482412128484a32,0x924a251244a25]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_4 : List (List Nat) := [[w11,w28,w96,w125,w146,w191,w202],[w28,w44,w96,w125,w146,w191,w202],[w96,w125,w134,w146,w167,w184],[w52,w88,w125,w146,w167,w184],[w88,w96,w125,w146,w180,w184],[w88,w96,w125,w146,w167,w187],[w96,w107,w146,w167,w184,w202],[w2,w96,w107,w146,w167,w184],[w2,w55,w96,w146,w167,w184],[w96,w108,w125,w146,w167,w184],[w2,w52,w125,w146,w167,w184],[w2,w96,w125,w146,w167,w180,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_4 : LevelN true n114_T 7 n114_d7_4 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 512 7 [0x1244a04020104a49,0x940804020949233,0x484025190821449,0x5c9425248cc4a12,0x2082412289244a4a,0x482483418482482,0x14c4a5d12a10ba25,0x1240849090944a12,0x489012090482404,0x809204021250a85,0x43040120942c6412,0x1289449090486612,0x1202448090482449,0x482453241211088,0x30181c110484a12,0x38140a05088441c,0x28140a050881c0e,0x229125b0e0703889,0x88442211228381c,0x16c1822060881822,0x89168a110303822,0x88182205089141c,0x228440a11028440a,0x228140a0516c140a,0x22d148a05029160a,0x140045a29125b,0x230000007038000a,0x1400050004400,0x1c00012b8003801,0x88000a110000e00,0x28140005028000a,0xe00008000200,0x230448c112304407,0x40e22450880222,0x1c140a03804140a,0x38b0070095cb001,0x88440a110881c0e,0x28142205028440a,0x881422050881422,0x28142246a34448a,0x434381c0e224140a,0x234448a0e0711489,0x891a22468891a22,0x291a0a05228448a,0x438b88a45028148a,0x881c0e071711489,0x28440a110881422,0x88142205028440a,0x23c448a11028440a,0x224140a05028448f,0x7114892f070381c,0x891e2247889141c,0x228448a1123c448f,0x23c148a05028140a,0x17914892f179148a,0x783c08040203c05,0x79261e498780603,0x7926220f0203c08,0x140603028781c0e,0x141005040141005,0x204405040880a08,0x200608018b4062d,0x2010030700c4403,0x381c22040201020,0x381c22040204422,0x2581c0e070392c93,0x381c0e070783c0e,0x792c96070392c0e,0x783c1e0f0381c0e,0x792c1e49879261e,0x2581c1e0f2583c93,0x2592c964b0392c0e,0x2603c960f2603c97,0x1812c97301812c1e,0x30180c010386002,0xc0600e180783c0e,0x2541c304aa4c600e,0x83c02010080402,0x2540430010c0040e,0x24c041e010792a02,0x926024a8092602,0x2643c950f2643c99,0x13d2a322793d2a1e,0x38180e070381c0e,0x259260e070392c96,0x24d26930524d260a,0x392c9649a4d2c93,0x381c0e4b0381c0e,0x392c0e070381c0e,0x2581c96072592c0e,0x2592c964b0392c0e,0x2816964b828160a,0x26d2c9787a6d2c96,0x300000070001c00,0x38009600038000a,0x200008001c00,0x258000e0001c0007,0x200050003800,0x392c070001c0001,0x1c0296070041c96,0x4140b0081d2c96,0x440b001038281607,0x381c0a071600e01,0x25c1c00070001c0e,0x800020025c381c,0x780496072581c96,0x7860970502c1402,0x1712e964b2583c02,0x25c0e5c4b25d2f11,0x30074ba5e245c]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_5 : List (List Nat) := [[w2,w96,w125,w146,w180,w184],[w2,w96,w125,w146,w167,w187],[w2,w96,w105,w125,w167,w182,w184],[w2,w96,w105,w125,w146,w167,w191],[w2,w96,w125,w146,w165,w167,w191],[w2,w41,w96,w125,w167,w182,w184],[w2,w41,w96,w125,w146,w167,w191],[w2,w96,w125,w146,w167,w175,w184],[w2,w54,w96,w125,w146,w167,w191],[w30,w96,w125,w146,w167,w184],[w33,w96,w125,w146,w167,w184],[w2,w96,w119,w125,w146,w167,w191]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_5 : LevelN true n114_T 7 n114_d7_5 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 512 7 [0x2581c0e4b0281c0e,0x381c0e070381c0e,0x392c96070392c0e,0x25c141c0e0292c0e,0x258381c4b25c381c,0x2581c96072581c96,0x2c14964b2592c0e,0x2592c0a05a592e9d,0x381c5c4b25e265c,0x381c96070392c0a,0x2581c0e070381c0e,0x2581c0e4b2581c0e,0x70389705070380a,0x392c960e0712c97,0x2581c96072581c96,0x25c140b052592c96,0x4493e964b2781696,0x285420a50a7d2c97,0x25cc4a150a8542a1,0x542a1008783c62,0x25d42a1508c94204,0x83c1e0128542a0,0x18d2e97052894263,0x43c5028008d4509a,0xa05028140d85001,0xa00204140100228,0xa072971c8a00910,0x4452e28008c45028,0x4505028020045028,0x945115518a05112,0x25c50a41425c5028,0xec76964b0962c97,0x45028188046201,0x945021190100204,0x45028188c46228,0xc44831518046431,0x79421e0f2852a95,0x783c020f0043c1e,0x83ca1508783c04,0x792e970f2883c02,0x2245028008a0026c,0xa00204020045028,0x45097008c45028,0xa07297518a14828,0x922e974b8945028,0x6000060312c96,0x800020002c1630,0x1004010100942a1,0x792c1e070281402,0xc8dc07190c80402,0xec7631008c40207,0x100801140a06231,0xc80228140c46201,0x9546318c0c40231,0x945031140944a31,0x392a95120c46431,0x392c0c0729d4e0e,0x29c1c0e070394e0e,0x2581c0e4b29c1c0e,0x24d4e93538394e96,0x29d2ca753a9d4ea7,0x29c1c96072594e93,0x2592c964b29d2c0e,0x743a96538c864a7,0xc92ca7190c94e96,0x24c180a552a92693,0x2a926930524d2693,0x24d26935524d26aa,0x2a814aa49aa92693,0x24d54aa552a95493,0x28160b052a926aa,0x743a1d550743aaa,0x2c14aa0502d541d,0x5d54170baa8160a,0xa0022800a245017,0x25c0801020045028,0x945024140a05039,0x25c6228008a12e01,0x2592c281428c5028]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_6 : List (List Nat) := [[w2,w96,w125,w146,w167,w191,w199],[w2,w9,w96,w125,w146,w167,w191],[w2,w59,w96,w125,w146,w167,w191],[w2,w96,w125,w143,w146,w167,w191],[w2,w96,w125,w146,w167,w191,w200],[w2,w11,w96,w125,w146,w167,w191],[w2,w44,w96,w125,w146,w167,w191],[w52,w96,w125,w146,w167,w191,w202],[w23,w52,w125,w146,w167,w184,w202],[w51,w52,w125,w146,w167,w184],[w0,w52,w125,w146,w167,w184],[w52,w125,w146,w167,w191,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_6 : LevelN true n114_T 7 n114_d7_6 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 512 7 [0x46201140a0763b,0x100204008a46431,0xc46228518a062a4,0x290623112a914831,0xa05038188c92a95,0xd850018c8a05001,0x100228142245028,0xa04828140a00204,0x25c622814a5c5025,0x28c5028140905039,0xec6201188052c96,0x40804008a0503b,0xc634a4188c46231,0x462a300c6c4a31,0xa146313ea8c5028,0x2552aa35228c5031,0x28d38014e0046a35,0x95460400810027e,0x44aa3188a06228,0x28d46a35180546a3,0x2b146a351a8d4625,0x270029c00a0100ac,0x40801198cc66ad,0xc450a45245e2c04,0x28d4625518946228,0x946e9f56aa55aa3,0x94031c12a700225,0x506831a8d53836,0x4740225020100825,0x9546a3140c46228,0x944a2556894669a,0x2bc8ca3128954624,0x28d62b04e0053801,0x28c5001020100285,0x28e3e28518c63c31,0x28d460151a8c02ad,0x28d46a42428c90a3,0x28d46a312a8d46a3,0x41001020040201,0x40801248d40204,0x4720100bcc0249,0x40201190040212,0x41001100040236,0x44001248d40239,0x4720100bd00249,0x402012b8040239,0x944a038040310,0x140005001640000,0xe00008001400,7,0x57000000200,0x4032003804020b,0x1422000381c00,0x28000a050001422,0x1c000100004000a,0x4400460000e00,0x380100028000a,0x880e00038000257,0x4448c11230448c,0x281401038891422,0x15c0207050280e01,0x281c002b81c0257,0x1c004b0001c00,0x1c000100004000e,0x12c00070000e00,0x4000100028001c,0x2581c96038000e00,0x2580e014b038020e,0x1c020a058040e96,0x6429f0081c140b,0x41001100053e07,0x40220008d40239,0x472011c8040320,0x801001908040257,0x200208100046a08,0x41028008801020,0xd42035008d44001,0x201001140a00210,0x45001140040208,0x8a05001]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_7 : List (List Nat) := [[w96,w125,w146,w180,w191,w202],[w96,w125,w146,w167,w198,w202],[w23,w96,w125,w146,w180,w184,w202],[w96,w125,w146,w180,w198,w202],[w93,w96,w125,w146,w167,w184],[w96,w105,w146,w167,w184,w203],[w82,w96,w105,w125,w146,w167,w191,w202],[w8,w96,w105,w125,w146,w167,w191,w202],[w96,w125,w146,w167,w191,w198,w202],[w60,w96,w125,w146,w167,w202],[w96,w105,w125,w167,w191,w200,w202],[w96,w125,w146,w167,w178,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_7 : LevelN true n114_T 7 n114_d7_7 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 512 7 [0x947235040804008,0x81e620100804035,0xa0b6351cc8c7322,0xd41020040d62228,0x204008100204008,0x806a28040a01020,0xd42035080d44035,0x804020100d45028,0xa05035040201008,0xd450281a8d45028,0x947235040804008,0x81ea20100804035,0xa0bc351cc947324,0xd41020040d62428,0x204008100204008,0x806a28040a01020,0xd42035080d44035,0xd41008040d45028,0xa06a35140a05028,0xa85405100806a28,0x80380a028145405,0x381c2204170b808,0x1683820100704022,0x170400105968390d,0x204020040804126,0x8040201a8947235,0xe65039938824c20,0x206b13140a21c35,0x801020040d41020,0x205008100204008,0x406a201a8806a28,0x206a28140d42035,0xa05028140d41008,0x380035140a06a35,0x28002200088000e,0x200008001400,0x8800300001c0007,0x700200050001400,0x1c0007000042e00,0x886022180886022,0x280207112284401,0x40e0a0501c020a,0x200a17038042e17,0x140ab3028201008,0x2010201008040b3,0x381c0e0e0881008,0x201005180200a22,0x141008028201005,0x880a08110141008,0x1440b3100156608,0x880a08040200a08,0x204008040141c05,0x88440e070881008,0x200329008881008,0x1010201aca81032,0x2d4252b00c89ec01,0x201001968065801,0x4b8032300810b032,0x4adee20978056e12,0x100204008e65c39,0x20400810022285e,0x406a101a8241009,0x201008090242435,0x201028140201008,0xa050011a8a05035,0x801012090482401,0x482435100204012,0x804020100486a12,0xa05035040201008,0xe46a08100801035,0x3e04020100806a25,0xd62a28141986a20,0x8040081a8204008,0xa01028040804008,0xd440201a8804035,0xa050281a8d45028,0x987426130986a28,0x984d1633cbe58f9,0x482426130984c26,0x984c261309a6026,0x98740913098743a,0xf04c773b8997009,0x351a9e0f03c,0x7804020100c0400,0xc3c02010080402,0x40201000000602,0xc02000080202]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_8 : List (List Nat) := [[w76,w96,w125,w146,w167,w191,w202],[w17,w96,w125,w146,w167,w191,w202],[w13,w96,w125,w146,w167,w184,w191,w202],[w82,w96,w125,w146,w165,w167,w191,w202],[w8,w96,w125,w146,w165,w167,w191,w202],[w13,w96,w125,w146,w167,w191,w202],[w41,w96,w125,w167,w184,w200,w202],[w19,w41,w96,w125,w167,w184,w202],[w41,w96,w125,w167,w190,w191,w202],[w41,w96,w125,w167,w184,w191,w200,w202],[w41,w82,w96,w125,w146,w167,w191,w202],[w8,w41,w96,w125,w146,w167,w191,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_8 : LevelN true n114_T 7 n114_d7_8 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 512 7 [0x40801048040201,0x40201008100220,0x40201090066201,0x1249201120041201,0x1280e01128940201,0x24100102010024a,0x41008048d41009,0x40209190241209,0x40804048c81203,0x906421190045009,0xc0402048217208,0xc81231188201003,0x41201049106c03,0x412017d0204024,0x200204020044224,0xd410201a8201209,0x900209048241209,0xc86401190a06c28,0xc8f4b93d09064fb,0xc41209120901209,0xc0603018140631,0x783c1e0f0240603,0x80603028143c1e,0xcee033d9dc4c03,0xcf67701008ee77,0x2f57abd3d1dcee03,0x20100804020ee7a,0x982408040202412,0x20106a351a8d46a,0x984c26040207408,0x9980c004020783c,0x1dc1212019e81426,0x4103a009ecf47b,0x666fc040802132,0x13435020023a]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_9 : List (List Nat) := [[w41,w96,w125,w167,w191,w200,w202],[w70,w96,w125,w146,w167,w191,w202],[w54,w96,w146,w167,w184,w203],[w96,w125,w146,w167,w191,w194,w202],[w54,w82,w96,w125,w146,w167,w191,w202],[w8,w54,w96,w125,w146,w167,w191,w202],[w9,w54,w96,w146,w167,w191,w202],[w96,w125,w146,w167,w186,w190,w202],[w89,w96,w125,w146,w167,w184],[w37,w96,w125,w146,w191,w202],[w96,w125,w146,w151,w167,w191,w202],[w96,w125,w146,w170,w182,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_9 : LevelN true n114_T 7 n114_d7_9 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 512 7 [0x982426130984c26,0x4cdfa26090484c09,0x244c261345cdb34,0xf078263b9dc7409,0x40201081e8f078,0xd40204008100209,0x44a01008040201,0x41201008040212,0x44a01249246a01,0x15864a2501c0201,0x158608040140ac3,0x30c0ac3028200ac3,0x2cc0a05598158605,0x3103808100c83820,0xc0600e074d46008,0x2cc0a0802acc0ab3,0xc81005070146005,0x39860c190204032,0x3f86430040381030,0xc80801020066f36,0x241009048984d18,0x2024351a8d41208,0xc41209048241212,0x45028008241231,0x4d80204008267001,0x5fe08100801212,0x4dc5e09100240339,0x81733a100c84012,0xc44009048241209,0x48240804080624f,0xa01008120ca0020,0x140a1d5b2d81028,0x140a05028140a08,0x140a05040140a05,0x1410b6028201205,0x1c0e000140a08,0x74013b000880022,0xe00008000200,0x886000181040007,0x700200208008200,0xe8a000042e00,0xc044300e0891407,0x2284401110c04535,0x1c021d0b8040e22,0x42e170081c3a18,0x201008040202e07,0x201008040201032,0x201008040201008,0x206c28040201004,0x201008040201008,0xe070121c0e07038,0xec7031188c87612,0x206408040201008,0x201012040201008,0xec243a1d0481008,0xec62311d8ec6231,0x844220020040801,0x241009040801024,0x241209048201220,0x480220048041008,0x45009008246409,0xac5420140a01008,0x140a05100140a1d,0x140a05028140a05,0x200a05028145405,0x14542a028141005,42]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_10 : List (List Nat) := [[w96,w125,w146,w170,w191,w202],[w15,w96,w125,w146,w167,w191,w200,w202],[w96,w125,w146,w167,w188,w202],[w96,w125,w146,w167,w182,w184,w185,w202],[w90,w96,w125,w146,w167,w184],[w9,w96,w125,w146,w167,w190,w191,w202],[w96,w125,w146,w171,w191,w202],[w96,w125,w146,w150,w167,w184,w191,w202],[w96,w110,w146,w167,w184,w202],[w96,w125,w146,w160,w167,w191,w202],[w82,w96,w125,w146,w167,w200,w202],[w8,w96,w125,w127,w146,w167,w191,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_10 : LevelN true n114_T 7 n114_d7_10 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 512 7 [0xa47224040241208,0x241209048801239,0xa05232090a47212,0x201220040e45228,0x201208048201209,0x241009048201220,0x481209048241208,0xc8502819048493c,0x241008040240809,0xa02409140241209,0x2410125b4f06428,0x146e09040981208,0x700a050e0141008,0x201008100804020,0x881c0e070704408,0x141005028140a05,0x880a08028200a08,0x200a20028804405,0x141c05110141005,0x881008040801008,0x881008110881c0e,0xc0e03018b81077,0xc0000e070000612,0x19800050001c00,0x1c0007000040001,0x299800660019800,0x1601003301400,0x380e00038000217,0x41c30008c01c30,0x281401038386007,0x5c0207050280e01,0x24213d0b81c0217,0x3355a09190206408,0x944820678c81008,0x406a25128d44a33,0x942425198404a10,0xcc4825198d42433,0xd47410080406a35,0x907412080402010,0x406a35120906a12,0x486a10090d42435,0x1024351a8d46a12,0xa02035040486a10,0xd424241a8d45010,0xc8101d018927a08,0x200609018281032,0xc061e0f0203c05,0x78101e10078401e,0x381c1e0e0883c08,0x200a050180c0a1e,0x201005040200a08,0x141022028201005,0x804020018801022,0xc10080400c1003,0x801008018380622,0x881c0e110201008,0x40201110201022,0xcc6633090100204,0x4120804822652a,0x2d16812090040201,0xdc24d3090100212,0xa002041a8480801,0x4824d4090480228,0x4824351a8496c33,0x49dc33128482412,0x4f86604808486612,0x482533960cc6604,0x20020109359a612,0x7d]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_11 : List (List Nat) := [[w8,w96,w120,w125,w146,w167,w191,w202],[w8,w96,w125,w146,w149,w167,w191,w202],[w96,w125,w146,w149,w167,w191,w202],[w8,w96,w125,w144,w146,w167,w191,w202],[w8,w96,w125,w146,w167,w191,w199,w202],[w8,w9,w96,w125,w146,w167,w191,w202],[w8,w96,w125,w146,w167,w191,w200,w202],[w8,w96,w125,w146,w167,w200,w202],[w8,w11,w96,w125,w146,w167,w191,w202],[w8,w44,w96,w125,w146,w167,w202],[w50,w96,w125,w146,w167,w191,w202],[w96,w125,w146,w164,w167,w191,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_11 : LevelN true n114_T 7 n114_d7_11 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 512 7 [0x402d56c0040209,0x480941a04fc9035,0x1200801020040201,0x508104824355aa48,0x46543048201220,0x540345a2369b401,0x42404020d40215,0x369b448240045028,0x51824046e8040248,0x100204008a44009,0x408011c0100212,0xa402041c0206404,0x1002330851002b7,0xcc2404008480801,0x5046ab65b0482437,0x100835198cc6b46,0x100947198cc0810,0x4a692f198cc0833,0x1002df6f97c6e12,0x408371ad140801,0x484a1200adc6633,0x1206a35703802412,0xcc2412090100812,0x489048240480e12,0x10020100849c212,0x46a011c8041001,0x480204008040201,0xe41001008040201,0x40212009249201,0x40801251280e01,0x201024394084004,0x204020048201208,0x44020008482408,0xa05001048d42412,0x28140201001]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_12 : List (List Nat) := [[w86,w96,w125,w146,w167,w191,w202],[w84,w96,w125,w146,w167,w191,w202],[w96,w125,w146,w150,w167,w191,w202],[w9,w96,w125,w146,w167,w191,w200,w202],[w69,w96,w125,w146,w167,w191,w202],[w96,w125,w156,w167,w191,w202],[w96,w112,w125,w167,w191,w202],[w40,w96,w125,w146,w167,w191,w202],[w87,w96,w125,w146,w167,w191,w200,w202],[w87,w96,w125,w146,w167,w191,w202],[w5,w96,w125,w146,w167,w191,w200,w202],[w96,w121,w125,w146,w167,w191,w200,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_12 : LevelN true n114_T 7 n114_d7_12 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 512 7 [0x40801048040201,0x40801248d4023a,0x44001008200249,0x41201008040204,0x40c0249009240229,0x40232008040229,0x1280e011d0e8643a,0x20020400804024a,0x1002491a8047201,0xe40201048049201,0x40232008040801,0x47208008046c01,0x47304009240249,0x1280e019d0800201,0x10020400bbc484a,0x204008121d20a20,0x2410091008010b9,0x8040080408040b9,0xd40220048044948,0x45028008486409,0x4f02148140a01008,0x2b15a320402410b6,0x40201678c81026,0xd4023a008100209,0x40801008040201,0x41201008040220,0xe80201090049249,0x244c4a2501c0212,0x98f23a3c8e84c09,0x482426830482412,0x4686231190ec2412,0x244c09130244c3b,0xec1226048981226,0x982412130247609,0xc4623b130482412,0xc4623b04824123b,0xec62311d8ec6231,0x1e86a10128404a35,0x4824123d1e81209,0xec241209048f507,0x246a3b8d8c46232,0x1e86a10090d4f409,0x482435080486a12,0x1e8643b18840623b,0x24f409091e82409,0xec123b04848f412,0xc4623b048241209,0xec62311d8ec6231,0x41001048040201,0x40201008d40204,0x40201090040801,0x1249235008044a01,0x42425008042401,0xd4243c091289407,0x5a60119d1e1004,0x480208008240201,0x1240204009240801,0x100210008046e01,0x1240233008040201,0x40233848049201,0x526884a2501c0201,0x98be3300cf80825,0xe87426048482026,0x1c408]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_13 : List (List Nat) := [[w6,w96,w125,w146,w167,w191,w200,w202],[w83,w96,w125,w146,w167,w191,w202],[w83,w125,w146,w167,w191,w202],[w73,w96,w125,w146,w167,w191,w202],[w96,w129,w146,w167,w191,w202],[w96,w110,w146,w167,w191,w202],[w96,w106,w146,w167,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_13 : LevelN true n114_T 7 n114_d7_13 :=
  levelStep_fast (nl := 102) (nx := n114_x6) (hintWords 512 7 [0x9958ad048ea9548,0x24020100b3c7408,0x1246a01020041001,0x46601248040801,0xc80201020044a01,0x9402011b0040201,0x1246a01128044a01,0x61401248042001,0x3900201228044a01,0x944a018e8040201,0x44a01251280e01,0x400235008940225,0x44a0100d2c0201,0x6980100b900245,0x4020011a8402035,0x900245120e88a01,0xd40235080040224,0xd40210228d42010,0x40237081140235,0x1144801008400224,0x200209008040201,0x40201020049001,0x40212008100201,0x49249009200201,0x1289407008040212,0xe90ce5190241232,0x4a16120904824e5,0xc4643b090482412,0x246409190ee3c31,0x481212048481212,0x4824091d8247609,0xec2412090482412,0xec1209048ec6231,0xc4763b188c46231,0x2e41020100207631,0x804020100e5e039,0x21c241209048410c,0x8010398f8a05087,0x801020100204008,0x804008100801020,0x804028040805008,0x482420100804020,0xa050b9090482412,0xa05020040201024,0x485028090805028,0xc061e0f01c3c05,0x780e1e038780e1e,0x380e1e220883c07,0x200a050180c0a1e,0x1c0a08040141005,0x204405040880a08,0x20060701b9806e6,0xc1c031100c1008,0x881007040801007,0x880e07110881c0e]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7 : List (List Nat) := (((n114_d7_0 ++ (n114_d7_1 ++ n114_d7_2)) ++ ((n114_d7_3 ++ n114_d7_4) ++ (n114_d7_5 ++ n114_d7_6))) ++ ((n114_d7_7 ++ (n114_d7_8 ++ n114_d7_9)) ++ ((n114_d7_10 ++ n114_d7_11) ++ (n114_d7_12 ++ n114_d7_13))))
theorem n114_l7 : LevelN true n114_T 7 n114_d7 := (LevelN_append (LevelN_append (LevelN_append n114_l7_0 (LevelN_append n114_l7_1 n114_l7_2)) (LevelN_append (LevelN_append n114_l7_3 n114_l7_4) (LevelN_append n114_l7_5 n114_l7_6))) (LevelN_append (LevelN_append n114_l7_7 (LevelN_append n114_l7_8 n114_l7_9)) (LevelN_append (LevelN_append n114_l7_10 n114_l7_11) (LevelN_append n114_l7_12 n114_l7_13))))
def n114_x7 := toC16 n114_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len7 : 163 = n114_d7.length := by decide +kernel
def n114_d8_0 : List (List Nat) := [[w96,w125,w146,w158,w167,w184,w202],[w38,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w167,w176,w184,w202],[w68,w96,w105,w146,w167,w184,w202],[w54,w68,w96,w146,w167,w184,w202],[w68,w96,w125,w146,w167,w182,w184,w202],[w68,w96,w125,w146,w167,w191,w202],[w96,w125,w146,w167,w174,w184,w202],[w49,w96,w125,w146,w167,w191,w202],[w96,w125,w146,w167,w177,w184,w202],[w72,w96,w125,w146,w167,w191,w202],[w96,w115,w125,w146,w167,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_0 : LevelN true n114_T 8 n114_d8_0 :=
  levelStep_fast (nl := 163) (nx := n114_x7) (hintWords 256 8 [0x1d1e021d021d0202,0x4031d02021f0303,0x221022004020903,0xe02211d02210208,0x303e70b0805021d,0x3151d08020b0208,0x2050b0902040309,0x205020502050205,0xb03200808030205,0xe030b030b030803,0x31d1de803042003,0x31d1d2103080804,0x30e0e0e030c1d08,0x20210820e921080c,0x1d080e081d0e0e,0x1d08030808051c08,0x401080320010403,0x807080308070803,0xc0008030e000803,0x3001e0800081e00,0x1e001e001e001e03,0xe00001c001e00,0x8050b0503030805,0x600070508050105,0x307032003010006,0x801030603000308,0x6060008070120,0x202020200060600,0x102200102010201,0x902040220020229,0x2901020102010402,0x802200802290102,0x20808020801ea02,0x402040209020802,0x208020102080208,0xa01200120eb2001,0x290820010a02e802,0x801010e0e01081d,0x120080120200108,0x129020801010101,0x10e020c01080220,0x801080e010c020e,0x515080805051c08,0xe70b080505040508,0x520080508050805,0x808050808050808,0x8052208050e2205,0x52d040508080804,0x808202020202d05,0x220e0e0e1c220808,0x8050808050b0805,0x508080508080508,0x20052d0822050822,0x80808050805202d,0x200808050e052205,0x22220e0e22080808,0x2021d0b02220808,0x208080502040204,0x205020502050205,0x205090902050205,0x5ea0205020b050b,0x21d052f0205022e,0x22d023005300205,0x208020b02200205,0x20b0e020b0c020b,0x52d0508052d052d,0x20ec2f08050e050c,0xe080c0e0e0c2f08,0x3051e1e32050c08,0x505eb2005050503,0xe803020805001004,0x3305100502080300,0x51e0a0534051205,0x200020033201e05,0x505052005051d33,0x502050208050505,0x2005050505010516,0x5330507202005,0x404322001000606,0x202001e920200104,0x120012001040110,0x202001ed20200104,0x120013601200112,0x404200120040432,0x101200104010401,0x1501040104010115,0x820200801150101,0x200801082001ec20,0x2001010828012008,0x2801ef24ee240120,0x2801010808080128,0x101282801012801,0x104010401040104,0x11a01011c01011c,0x104010401080104,0x20011c01011c0104,0x90901320920091c,0x2004040401090120,0x109090909090108,0x101323201010c09,0x932010a1c1c1c0a,0x101303001093838,0x3209013232010909,0x1c1c080101010101,0xd0c1c0108093201,0xc010f0e1c010e01,0x420200101093001,0x32013a3932010404,0x3201320104011039,0x3201f03912010401,0x3601360132011239,0x404040420013201,0x1043a0115040120,0x104010115010132,0x2001150101320104,0x200901320920093a,0x3b09010920092001,0x3a3a3a0132320101,0x90909013131013a,0x3101013101310101,0x1e1e1e011e010131,0x1e33011e10011e1e,0x41e1f1e041e101e,0x11e33011e011e01,0x10010a1e1e0a1e33,0x91e080110011019,0x331d331d0901081e,0xa1e0a01011d1d01,0x41e101e0a1e1e0a,0x1e011e0a1e0a041e,0x1010010a0a011e0a,0x101010101101001,0x1081e1001331e08,0x10c1e0e010e1e0c,0x2001151001011d1d,0x404201032013210,0x110011001040104,0x101001f110120104,0x136013601320112,0x1004040401040132,0x101100104041001,0x1501040104010115,0x3510103501150101,0x3a243a2401101001,0x135100101242401,0x135350110351035,0x1001240101151010,0x808050124240101,0x40519081c080804,0x5081c0808080805,0x202020201c05051c,0xe0e1c2208080808,0x50805080805220e,0x80405090504050b,0x808050408080520,0x2208050808080508,0xc082208050f0e08,0x50508050b05050d,0x808050808052008,0x8050e2205080805,0x805080520052022,0x200808050e052205,0x22220e0e22080808,0x220808]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_1 : List (List Nat) := [[w96,w125,w146,w167,w172,w184,w202],[w20,w96,w125,w146,w167,w184,w202],[w29,w39,w96,w125,w146,w167,w184,w202],[w3,w39,w96,w125,w146,w167,w184,w202],[w39,w96,w125,w146,w167,w182,w184,w202],[w39,w96,w125,w146,w167,w184,w202,w207],[w39,w96,w125,w146,w167,w191,w202],[w24,w28,w96,w125,w146,w167,w184,w202],[w22,w28,w96,w125,w146,w167,w184,w202],[w96,w117,w125,w146,w167,w184,w202],[w26,w28,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w153,w167,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_1 : LevelN true n114_T 8 n114_d8_1 :=
  levelStep_fast (nl := 163) (nx := n114_x7) (hintWords 512 7 [0x40801020040801,0x416010082c0204,0x41401020041601,0x2c0204008100204,0x2c160b0082c0201,0x2002011e8f4020b,0xdc12010402c120b,0x47c3e008dc6e37,0x416010582c1601,0x2c020a058100804,0x2c16010582c160b,0xf46e010587c0201,0x40201008dc6e01,0x2c6e010582c1001,0x38020d0602c0208,0x41801078381601,0xc2010000047c3e,0x200a09018240a08,0xc160b008100803,0x200e1f018cc0e08,0x1c03070001803,0xc001e00078000c,0x3c000f0003c03,0x3300078001e,0x140a03018140033,0x1c0a33028040a3d,0x2c0601000180c00,0xc00030580c0e03,0x1c023d198040606,0x180000030180033,0x140a08018140006,0xc80605040140a0b,0xa1e058780a00,0x140603028140af2,0xe051c0148005,0xfc0005033cc0c05,0x146405028148605,0xf40a05028200a05,0x1410051c0140805,0x140a05028880a0e,0x140a050e0700a04,0xc0c381e8040a05,0x200c06060180c08,0x2c3c06000300606,0x1800007a0000c1e,0x40c3e030140603,0x180c06038188406,0x180c0c028180c06,0x187c06028181005,0x180c08031080c20,0x180c06030140c06,0x180005028180c05,0xc3c031f0f80005,0xc0603018140605,0xc16040180c160b,0xc06040180c0803,0xc16030580c061f,0x143c0a018d00612,0x3c1e018780603,0x2c061e0180c2003,0x140a05018143c1e,0xc0601018140603,0x1c2010018280603,0xc0c030000c2003,0xc0a030280c3c03,0x2c060b0182c0603,0xc1c060180c8803,0xc1803018280c03,0xc060e0180c0803,0xc3c03018183c0a,0xc060a018003c1e,0xc0a0503028061e,0xc06030000c0a03,0xc0206050f87c03,0x1814030181c1403,0x944001080400203,0x100820128c80232,0xf4023d008100204,0x5ea25090040801,0xd80232008484af6,0x540801190046c01,0x100810008107401,0x40215008400804,0x1002047b8040215,0x42a01008540215,0xf47a01128e87425,0xf8023a7c8e9f001,0x94022508004023e,0x44a3e00bec4afa,0x47a01008542a15,0x23e1f004023d,0x100032000001200,0xa4020005801f800,0x38000e00,0x4d000000017,0x100a00000100800,0x200020000a00,0x1c0007,0x1380000008000000,0x402fe7e8800000,0x20000000805fe07,0x1480004000800000,0x1c001c008001600,0xe00,0x100004010000000,0x80004000100004,0x38000e00,0x1000000000,0x4a432290000032,0x100a0100c000e01,0x140805020100804,0x140805020100804,0x100804020100805,0x100804110100804,0x100a08020144404,0x141405020143a05,0x100804028100804,0x100805040100805,0x100a0e110100a08,0x140a05028141822,0x200a04020140804,0x144405040200a08,0x141005020140822,0x100a0e028880a08,0x104404020100804,0x4408040884404,0xc8003d000003e00,0xcc0200020004000,0x38000e00,0x4d000000017,0x100800020000800,0x200020100000,0x1c0007,0x1500000008000000,0x4040e010082c0000,0x783c040f0140201,0x103c1e0200c0604,0x10081e0200c0803,0x78081e02078081e,0x143c04020780804,0x4080808028140603,0x1012050200c0803,0x1200a04028100a16,0xcac052a8149005,0x10080401810081f,0xc900b2400c1603,0xc08040182c060b,0x200804018100804,0x100803240100803,0x10060e02010060c,0x100804020100804,0x158aa552b0100804]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_2 : List (List Nat) := [[w20,w28,w96,w125,w146,w167,w184,w202],[w28,w96,w105,w125,w146,w167,w184,w202],[w28,w96,w125,w146,w165,w167,w184,w202],[w28,w41,w96,w125,w146,w167,w184,w202],[w28,w54,w96,w125,w146,w167,w184,w202],[w28,w96,w125,w146,w182,w184,w202],[w28,w96,w125,w146,w191,w202],[w88,w96,w105,w125,w146,w167,w184],[w88,w96,w125,w146,w165,w167,w184],[w41,w88,w96,w125,w146,w167,w184],[w54,w88,w96,w125,w146,w167,w184],[w96,w122,w125,w146,w167,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_2 : LevelN true n114_T 8 n114_d8_2 :=
  levelStep_fast (nl := 163) (nx := n114_x7) (hintWords 512 7 [0x2000000280000,0x40004000800032,0x70001c000b,0x800000000000,0x100004018000005,0x1c0007000780004,0,0x7800001e8000001,0x8002018181c021e,0x104004040140020,0x800805024104000,0x142c09290241005,0x20401c050140a0a,0x881c0e11020b058,0x4144000020800800,0x80401c100704004,0x80405a0e16cb41c,0x820c20100041620,0x41cb020038100220,0x1840000a81c4020,0x2c404d000800c17,0x1804058100804020,0x1604020840801620,0x80402084960400b,0xc1405010080a20,0xc081d190001403,0x1064040480c0004,0x301021108200402,0x100004000301c0e,0xc8d032100080420,0x2c162005880d021,0xc8021e0f080400b,0xe211901c0232,0xca1421190000c06,0x1040040400c0032,0x800803020644000,0xc1405048240a20,0x1a8d4080f0781403,0x100022070384408,0x46420100800004,0x1c406a038044020,0x783c20000180c00,0x80381c358c83820,0x8216200f02c4020,0x82186a101a8d41e,0x100a04048080020,0x800802024340a00,0x8640217015fa20,0x81405028280a09,0x381808178bc1002,0x2c000402000180e,0x438640b008804032,0x2c5e0702004160b,0x2c1600030180007,0xc8d00b100080420,0xc8162005880d00b,0x2c1632190bc6432,0x4008321943c5e32,0x10c25230811fc10,0x10081e02078140b,0x103c040f028160a,0x106604198542004,0xcc3c330205c086f,0x403c1e0f0783c1e,0xcc20040f078081e,0x6ca03328078661e,0x42016500f0cc2e1e,0x783c1005c2c3c1e,0x5ca033198cc6610,0x78160402078a017,0x403c0b0f02c3c0b,0x78201e19840661e,0x10a0170b9403c10,0x4040900023fc2e17,0x5408180a8120604,0xd82e36021c02a04,0x102a040a8102a04,0x102a04880540815,0x5c081b28854a215,0x43e190a849440815,0x5c2e518a44e2511,0x5ca3188bc5a2a51,0x38a2170b944a217,0x281422060881c0e,0x28440d050304519,0x881422110284422,0x28440a05088140a,0x891422050881422,0x70141505010140a,0x3038220208a340a,0x28140a05088380c,0x229125b0e0703889,0x30380a11228381c,0x16c140a02088180c,0x6c080a05028451b,0x8a3858052281422,0x30181522029140a,0x30440c06028440a,0x161142206070445b,0x28b60a052283822,0x28145805228140a,0x16114892d961148a,0x300402060c0180c,0x8180c060783c0c,0x30180c06030040c,0x9200c06240180c,0x83c020f0080402,0x81802020084202,0x86432190086404,0x28180c010840490,0x30180206008181e,0x240049001030040c,0x283c0a060703c02,0x10181e05079201e,0x2400802190301802,0x300421480300444,0x786490190c86490,0x30441c0f244440c,0x78081e02078381e,0x30181e05028441c,0x225241e35a24081e,0x703c6a451103c04,0x88440e07038888a,0x283c910f0884422,0x2444489110c84491,0x783c0c0f0891422,0x70381e448783c1e,0x883c1c0f2283c6b,0x88140c060303c0a,0x228448a11030440c,0x2283c6b051ac3c0a,0x1a9141e35028d41e,0x30180235229126b,0x30040c06030040c,0x81602020080802,0x10040a06030180c,0x8080c06008640c,0x111200c010bd200c,0x81802060c0180c,0x30180c06030180c,0x240180c48030180c,0x28040c010081602,0x2c1602058081402,0x30040b012400432,0x30140c06030040c,0x92002190301802,0x28140a010bd200c,0xc9209005029200a,0x201005192406432,0x200a04028c01004,0x140a93028c01008,0x20109349a4d2693,0x381c0e498881008,0x141005040200a22,0x100a30028200a30,0x140808040146008,0x201008028201008,0x141e0e040881005,0x140a05048204404,0x200a08028200a05,0x141c08110141005,0x144005100204408,0x380a22028200a08,0x201008100201005,0x201022110381c22,34]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_3 : List (List Nat) := [[w96,w125,w146,w147,w167,w184,w202],[w2,w96,w125,w126,w146,w167,w184],[w2,w96,w122,w125,w146,w167,w184],[w2,w96,w125,w146,w147,w167,w184],[w2,w96,w125,w145,w146,w167,w184],[w2,w96,w105,w125,w146,w167,w184],[w2,w96,w125,w146,w165,w167,w184],[w2,w41,w96,w125,w146,w167,w184],[w2,w54,w96,w125,w146,w167,w184],[w2,w96,w125,w146,w167,w181,w184],[w2,w29,w96,w125,w146,w167,w184],[w2,w96,w125,w146,w167,w182,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_3 : LevelN true n114_T 8 n114_d8_3 :=
  levelStep_fast (nl := 163) (nx := n114_x7) (hintWords 512 7 [0xd261e0f0c03c05,0x1006930f0792603,0x24c3c93020781803,0x24c141e49879261e,0xc06050f24c1c1e,0x24071d498200a05,0x142c93048141003,0xc00a30028c00a30,0xd260e0283c1c05,0x28060a018281c0e,0x3806930500c1403,0xc0893018381e0e,0x212604018752693,0x2810030ea4d2603,0x39260e0200c1893,0x5c2e170b830060f,0x3c1c0e498282e17,0x30180a07038140a,0x381c02070381c0c,0x24c1c0e070381c0e,0x381c0e070381c0e,0x92a0e07255260e,0x38040218008040e,0x24c0802180080802,0x92602498092602,0x381c020124c0495,0x38040e01038040e,0x381c024a8092a02,0x386002070386002,0x10040e070c00404,0x81c95180081c95,0x752a320e8746430,0x25464170ba552a1d,0x381c0e498381c17,0x381c0e070381c96,0x381c0e070381c0e,0x392c96070392c0e,0x258089618038080e,0x24d2696180381c0e,0x259269349a4d2693,0x2581c0e4b2592693,0xc01c0e4b0c01c0e,0x381c96180380896,0x392c304b0392c04,0x2581c96072586096,0x2592c964b0392c0e,0x743a964b8743a97,0x5d2c970b85d2c96,0x39260e0724d2693,0x383c0f070381c0f,0x3c1c9349a4d2693,0x39260e49a4c1c93,0x24c3c1e180781c93,0x79261e0f24c3c1e,0x7926040f24c3c04,0x383c930f24c3c93,0x479260e070c03c1e,0x24c603007078601e,0xc01c30070c01d1f,0x78160e07078600e,0x24c3c0b0f02c3c0b,0x103c1d49a4c3c04,0x783a93498783a93,0x5c2e170b85c2e93,0x381c0e07028140a,0x24d260e0724d2693,0x24c1c930703c1c0e,0xc0600e49839260e,0x24d260449a4c140e,0x24d269349828080a,0x24d269349a4d260a,0x386030070392693,0xc01c30070c0600e,0x38600e18038600e,0x24c080a070381c30,0x24c140449a4c1417,0x283093498283093,0x2c140b0502c140b,0x382e174d05c2e9a,0x381c0e07258140e,0x392c0f070381d20,0x392c0e070381c96,0x381c0e070381c0e,0x381c964b0381c96,0x4841c1c070541c04,0x701c0e072580896,0x712e0a0e0701496,0x2592c1c0e2592e1c,0x112c30070381c0e,0x381c9691c881c0e,0x392c0e4b05c080e,0x601c960725a4858,0x381c96058381c18,0x381c96500392c0e,0x292c0e4b1612c96,0x2d2c970582a4a0b,0x498b0964b02c1458,0x38180c061612c97,0xc03c1e070380402,0xc01c02180081c0e,0xc12a30070c01c30,0x780402010092a0e,0x10041d010083c02,0x840432020086002,0x381c02108092a02,0xc00430010383c0b,0x92a02070081c30,0x78160e070780495,0xc03c0b0f2543c0b,0x10041d180c00404,0x83a95180083a95,0x852a32938852a30,0x781c0e070381c1e,0x381c960e0381c0e,0x381c0e0f0781c96,0x792c0e072581c0e,0x703c040f0103c0e,0x78600e0f0381c96,0x101c0e0f2801c04,0x2581c1e352581c1e,0x783c1e070792c18,0x2583c1c0f25c3c1e,0x383c0e4b078381e,0x392c0e4b02c1c0e,0x4a03c974b2592c96,0x2cd41e4b0783a0b,0x2592f29352583c1d,0x381c3018038046a,0xc01c0c060306002,0x38600e070c00402,0xc12a30070c01c30,0x80802180092a0e,0x3860300102c0404,0xa5430020081c0e,0xbd2a30010106030,0x816020c2546002,0x81602050086002,0x2c04950102c040b,0x381c30010381c02,0x83a0e180081c0b,0x28041d4a8c00495,0x254140b4a82c140b,0x305e95194ac5e95,0x381c0201038180c,0x101c30020c01c30,0xc01c02180081c0e,0x80495070c12a30,0x100429010740402,0x100429010080802,0xa40495020086002,0xc0040e012801c02,0x10040e070101c04,0x92a024a8100802,0xc02e040ea802e04,0x2806030010c0040b,0x381c0e4a8745295,0x2542e950205c2e04,0xc004294a8c00418,0x3a580e070381c96,0x381c0e4b03c1c0e,0x381c96070392c92,0x258080e070101c0e,0x10080e4b2581c0e,0x1008040e0380804,0x381c960e8381c96,0x2581c96180381c0b,0x112c184b0392c38,0x10081c02070080e,0x1038044b0100804,0x103a0e4b0381c96,0x258080e020381c04,0x103a1d022592c96,0x5c2e044b0743a96,0xd150a85405d2c04,0x2c3c1e1a074681d,0x781c34020d02e04,0x5c68934d0383c93,0x783c330f0742e34,0x103c17020783c1e,0x78081e198783c33,0x78661e548103c33,0x1017280f07a4a0b,0x393417020754017,0x74609a07078601e,0x2c080b022a43a33,0x2c08040f0103c0b,0x10160b05878161e,0x6134170b8102e17,0x301e19a68661e]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_4 : List (List Nat) := [[w2,w32,w96,w125,w146,w167,w184],[w2,w96,w125,w146,w167,w191],[w52,w96,w125,w146,w167,w184,w202],[w52,w125,w146,w167,w184,w202],[w96,w125,w146,w167,w180,w184,w202],[w96,w125,w146,w180,w184,w202],[w96,w125,w146,w167,w187,w202],[w96,w125,w146,w167,w184,w205],[w29,w96,w105,w146,w167,w184,w202],[w3,w96,w105,w146,w167,w184,w202],[w96,w105,w125,w167,w182,w184,w202],[w96,w105,w125,w146,w167,w191,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_4 : LevelN true n114_T 8 n114_d8_4 :=
  levelStep_fast (nl := 163) (nx := n114_x7) (hintWords 512 7 [0x2ae5a0b4982c1c0a,0x2814930503c160e,0x2c141d55875560a,0x2ac08ab0e81014ab,0x10080b05075561d,0x2c1c0a0582c0804,0x10080e058c01430,0x2c160a0b82c1604,0x1016180582c1437,0x10080b02028080b,0x101604058100804,0x10141d0582c160a,0x743a1d0e8103a1d,0x1016040582c0804,0x5c2e0405828160a,0xd826130985c2e04,0x5c6c171b05c6c17,0xd808361b05c6c04,0x102a040a85c6c17,0x102e04020540815,0x102a040a8102a04,0x5c2e0495ca64f26,0x5c0931984be5c04,0x5e6b3499cc80817,0x200008040003017,0x100804800081c,0x28140b000103809,0x608000e0040800,0x160001c038200004,0x1a0c0e0001007,0x30000f07070000e,0x2038000e0701000,0x2c001c0e0280008,0x380110000140a,0x700e08000800305,0x2838000401cb000,0x4841c1c00038011a,0x414080e0201400,0x1c1008038041020,0x281601000180c00,0x1800070502c0e01,0x1c03362c0040006,0x180000030180058,0x28101c0e0200006,0x826e1c10028161c,0x3a700a040f03808,0x28101d0402a720e,0x201008100204008,0x40140e040381008,0x28100a0c820400a,0x82743c040281c0e,0x20140e070287808,0x20402004028100e,0x8040200502c380a,0x80402010418401c,0x200820820800820,0x381c5b05020b81c,0x201408100201522,0x804008040804008,0x801008048801008,0x381008040201004,0x282020050281c08,0x40400a05080400a,0x28200802080120a,0x20100a070381408,0x4ec7820100201008,0x287808100204020,0x28140e070381c0a,0x82783c100801008,0x301418040801020,0x20180a070381c0e,0x20381c04028100e,0x4f438200502c380a,0x46c14082e0701020,0x203a080548c1c0e,0x20102004080100a,0x281c08070201008,0x201419040801410,0x4f87808050381c0a,0x281c0e050f01020,0x703808050201c08,0x70400a058701408,0x28103c0e0204107,0x74100a920381d1c,0x204008100201408,0x38100e040201008,0x28320810028200a,0xf0100a070381408,0x381c0a1e020413c,0xc0100a04038100a,0x80140b0e0281030,0x20301c040802e1c,0x20140f0703a7e0a,0xc01030040c01030,0x201c08040201008,0x60102005040140e,0x20140e07028100a,0x381417040802e17,0x14140807020140e,0x140a1c040141008,0x100a080285c1008,0x141005080200a05,0x201005100201008,0x381022028201005,0x200a08110200b40,0x140ab3028201008,0x2010201008040b3,0x381c0e0e0881008,0x200805170200a22,0x200a04040200a08,0x204405040200a08,0x2cc4005598204405,0x201008028200a20,0x201005070144405,0x381c22040201020,0x200a22040204422,0x200a050e0200a08,0x141005040141a08,0x200a08028281005,0x141008028801005,0x204408040141008,0x141008040200a0e,0x804020050140a0a,0x284408040201020,0x301005110381c0e,0x141008028201005,0x200a08040141008,0x281808110141022,0x141005050284005,0x380a22028201008,0x201008100201005,0x201022110381c22,0x144020100800a22,0x800a19100804005,0x142020840804020,0x28ee63311dcc405,0x800a0a92a85425b,0x800a20100100a20,0x1464200285c0820,0x2840a203b8144077,0x804005102840a20,0x144020100143220,0x240a20028401205,0x14ee2002864ee05,0x2814a110014c0a1,0x80ee2010080ee0a,0xf00a7705285420a,0x154205050142010,0x804008051dd4277,0x4e84136100544004,0xe84020100200808,0x804035128e46a08,0x5087341104244020,0xd64c281416c6a39,0x2064201a8804008,0x80113b100804004,0x8040080b8104020,0x804020044f28620,0xd84028100228812,0x4c6420140801017,0x806a20040404020,0x204020040804008,0xa01020100207420,0x804035140801060,0xd68a101a8804035,0x206a28140d42010,0xa05028140d41008,0x35140a06a35]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_5 : List (List Nat) := [[w76,w96,w125,w146,w167,w184,w202],[w35,w96,w125,w146,w167,w184,w202],[w17,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w165,w167,w184,w191,w202],[w96,w125,w146,w165,w167,w191,w202],[w36,w96,w125,w146,w165,w167,w202],[w14,w96,w125,w146,w167,w184,w202],[w41,w96,w125,w167,w182,w184,w202],[w41,w96,w125,w167,w184,w190,w202],[w41,w96,w125,w146,w167,w184,w191,w202],[w41,w96,w125,w146,w167,w191,w202],[w36,w41,w96,w125,w146,w167,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_5 : LevelN true n114_T 8 n114_d8_5 :=
  levelStep_fast (nl := 163) (nx := n114_x7) (hintWords 512 7 [0x240408000241200,0x81400020081200,0x10000401020001d,0x8020e8028c02,0x20041d000840408,0x1c00070001800,0x8120004808000c,0x41d000740400,0x80002000080002,0x70001d000004200,0x8020b01078040b,0x4090101c041c,0x78161e008000c02,0x183c000f02c3c07,0x840e01a38840200,0x180c00000180c00,0x106404190746400,0x241209040806432,0x68640a190104009,0x241209020801020,0x243a32190c81009,0x3c1c32180301808,0x801a0c190301c30,0x403a1d080801209,0x9c4e09100c86420,0x303a30180c81809,0x244020048404020,0x241220048244032,0x30120c048241209,0xc840320e8c84009,0xc0600c048403a09,0xc81220190c8120c,0x246009060c0600c,0x10120404874120c,0x241209040201209,0x24120a048201009,0x240809040201008,0x241204048741209,0x381209048301209,0x741009048201209,0xc84221190743a1d,0xc0420c040241208,0x243a08040303a30,0x201208048241008,0x241008048201009,0x743a32048201208,0x2410090e8241032,0x5201208060c0600c,0x306030060241009,0x240821048201208,0x244221048846404,0x204232010840421,0x241209048241010,0x200405010141209,0xc1409080e81208,0x24083204810060a,0x241232048242408,0x482409090201348,0xc3b49048241203,0x241236049101209,0x201009040244008,0x246209100246231,0x24400c07038183b,0xc8203a108404009,0x106432048101347,0x528410a190c86420,0xc462321d8869621,0x804010100807727,0x244032190246409,0xec1220048801220,0x804020100247609,0xe8203a080806432,0x2408201d8c4623b,0x486404048c86432,0xec2409a60c86409,0xc812361d8d81232,0xc462311d8241209,0x207631188ec7631,0x201008040241009,0x241008048201208,0x241209048201009,0x241208048241032,0x844210040241208,0x241204048841210,0x2e84032190800809,0x2010ba10aed7632,0x241209048201010,0x241009040241009,0xc84008040201208,0x2574bb5dae84032,0x101232048241204,0x257809048248809,0x2006ba5daed7409,0x14381e0200c081e,0x1006090400c1008,0x2008080400c4008,0xc1c220400c1008,0x78101e028304408,0x803c200f00c061e,0x70441e04078101e,0xc10050f0381c1e,0x200a08028740a03,0x141008028201005,0xc4003100880a22,0x380622018200608,0x201008100201003,0x201022110381c22,0x800a1e018780622,0x800620100100620,0xc12030200c0820,0xcee030d0404003,0x780aa101a840677,0x42c401e100803c20,0x78ee1e0180c3c1e,0x4a1421e358c83c6c,0x804005100800a1e,0x240a030480c4005,0x2840a77029dc0a10,0x80ee1d100814205,0x2854220101dc4020,0xe9c10a680cee20,0x1dd427701a840632,0x200a1e018780632,0x200608018200608,0xc10080400c1008,0x601003018200608,0x780a08018200618,0x203c6a0f0983c08,0xc3c1e350203c08,0x1a97e1e352f83c03,0x200a08028200a1e,0xc1005040200a08,0x200a19040140608,0x20114f040201005,0xf07803a680c4c08,0x7410085f2fd7e26,0x2fc06be040201008,0x20106a020101003,0x200808100101208,0x20103a040204008,0x201003090201020,0x201008018647408,0x8088081b0202412,0x78d408350e4106a,0x201008351a83c6a,0x200a08040201010,0x207408100801005,0xc14081d020214f,0x20061d1d02a9b50,0x201008040204008,0x205008100205028,0x801022070384432,0x207420020200820,0x101032100804020,0x200820100204020,0x484020040e84020,0xa040081b0a04008,0xe42008100801032,0x430402010080723a,0x1ac6439a90e6a220,0x8040081cca45028,0x204008080804020,0xa01020040801020,0x804020100805008,0xe87410a98e82020,0x201008190a05032,0xc84028140a05020,0x201008040c85028,0x201008040201008,0x201008040201008,0x801008040201008,0x201008040201008,0x1a81004040101008,0x201208040201008,0x101008040801004,0x2010085e0201008,0x3042008040201044,0xc8402010081826a,0x2010c135309846a,0x201010040201008,0x801008040201008,0x3086420100804020,0x40c26108064c2]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_6 : List (List Nat) := [[w70,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w167,w175,w184,w202],[w29,w54,w96,w146,w167,w184,w202],[w3,w54,w96,w146,w167,w184,w202],[w54,w96,w125,w146,w167,w191,w202],[w80,w96,w125,w146,w167,w184,w202],[w18,w96,w125,w146,w167,w184,w202],[w79,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w154,w167,w184,w202],[w96,w125,w146,w167,w184,w186,w202],[w96,w125,w146,w167,w184,w203],[w29,w96,w125,w146,w167,w184,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_6 : LevelN true n114_T 8 n114_d8_6 :=
  levelStep_fast (nl := 163) (nx := n114_x7) (hintWords 512 7 [0x240408000241200,0x81000020081200,0x10000a0102c0004,0x802868001602,0x20042f0002c0408,0x1c00070001800,0x8120004808000c,0x1402000081400,0x80002000080002,0x14000b000001600,0x80a02028080a02,0x180400010140405,0x140e05050140200,0x40006030000a0a,0x18002f03806a82f,0x140006030000006,0x280a05050141209,0xc8410e1902c6420,0x10170d028100a32,0xc0640c049b81609,0x140a20028325430,0x240a09048140a20,0x200a09028100a09,0x141205048141205,0x280a0a050240a09,0x142005050140a0a,0x141405048100a08,0x241209028c00a0c,0x306409100c86409,0xf00a08048306030,0x14180c040146432,0xc0120c02838600e,0xb80a32170141809,0xc80a05190b80a2e,0x141209048145c05,0x380a08170146408,0xb8183002d54602e,0x201005028240a09,0x200805048140809,0x141205048141205,0xc83820598140ab3,0xc81808628701020,0x2cc0ab3060741c0e,0x141805598141005,0x204032190200a0e,0x38100c070381832,0xc00a0c060141808,0x300a05060300a0c,0x14180c028146005,0xc00a0c040141830,0x240a09048241208,0x240a09040200a05,0x301205048141005,0x140a0a060141205,0x70102019070400a,0xc0180c0603010c4,0x14100505014140c,0x200a0c028300a0a,0x301832040806432,0x24180806020180c,0x5504a04048104a32,0x2440201a8c86409,0x104032048c86404,0xc86409ab0c82409,0xd812361d8c81212,0xc8120976080643b,0xc84035128946a20,0x5604b571043c6425,0xee5631188c87625,0x404020190244035,0x801232100c81220,0x247609ac8806409,0xd46435048c87632,0xc476101a8406a20,0xc47609048247631,0xc4623b1d8c46231,0x8100004824003b,0x280004010100009,0x1402100003202,0x100408000800404,0x84000148081000,0x38000e000300008,0x240009010001800,0x80002000080002,0x400010800020,0x5200000a40002,0x42c02100084020,0x81202038084002,0x644001000180400,0x1c5229038800220,0x804001000180c00,0xc06000800e01,0x244009000180c00,0x201009048101204,0x241008020241209,0x24122004824120a,0x201008048240809,0x241809048241204,0x241009048381209,0x805229148a41009,0x201209040804020,0x201829180c0520c,0x241009048201220,0x201009040201208,0x804009040241009,0x301009048204020,0x244009040306030,0x201830180301208,0x1008000241009,0x201009000100804,0x7064000e0701400,0x24001c00810000a,0x3807040000801,0x34181c000200e32,0x1e0e0e0001c00,0x20080002020000c,0x8f2000700800,0x1c0001190003801,0x7000000e0000e00,0xc838080e0701000,0x201007008204001,0xc80200030180007,0xe1d1c01c0232,0x46432008000c06,0x6030006407,0x78381e028000c06,0xc3a1e0f00c061e,0x7840040f0c80604,0xc83cc60f0203c32,0x200a1e0e8383c32,0x1464050400c0610,0x1006090185c6408,0x143420028c81205,0x141005040143420,0x801008018380a0e,0xc1003190c86403,0x80060e018c80610,0x100632190240604,0xc3a321900c1008,0x381c0e018306408,0x204032190201803,0x381032070384032,0x741008040206408,0x80641c10070701c,0x201008040201008,0xc86404040c81004,0x2010080e0e01c0e,0x201008040c81008,0x201008040201008,0x201004040201008,0xc86420040201008,0x201008ad0201020,0x201408190201008,0x201032070386408,0x200808040201032,0x384008040101009,0x20100804020640e,0x201c08040201008,0x206030040301008,0x5c38200e3cc381d,0x56c1e080c0701020,0xc280080783c1c0e,0xc01030045546008,0x201c08040201008,0x6010200e85c400e,0x201e0e0703c101d,0x384017040802e17,0x141e08070201e0e,0xc0a05028e03c1e,0x200a05048140a03,0x140a18040140b5a,0x2006051900c0a08,0x618e05028c80a05,0xe07008088280a05,0x140a1d1c0100a05,0x480a05028140a08,0x140a08028140a05,0x140a08028c80a05,0x140a04042040a05,0x141c05110141081]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_7 : List (List Nat) := [[w96,w125,w146,w167,w189,w191,w202],[w37,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w151,w167,w184,w202],[w96,w125,w146,w167,w170,w184,w202],[w15,w96,w125,w146,w167,w182,w184,w202],[w15,w96,w125,w146,w167,w191,w202],[w94,w96,w125,w146,w167,w184,w202],[w92,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w148,w167,w184,w202],[w81,w96,w125,w146,w167,w184,w202],[w20,w96,w125,w146,w167,w182,w184,w202],[w96,w118,w125,w146,w167,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_7 : LevelN true n114_T 8 n114_d8_7 :=
  levelStep_fast (nl := 163) (nx := n114_x7) (hintWords 512 7 [0x542a15040241208,0x802a32190c84015,0x206409020242a08,0xc876120a8542404,0x2474081d8546231,0x241009040c81208,0x242408040482408,0x201208090241008,0x401020190c84009,0x487408190246409,0xc4763a090e8743a,0xc81208020207631,0x22b808190200809,0xc46231188ec1008,0xc8121709020103b,0xc81004048801008,0xec64091b0206c09,0x101008040ec6231,0x201008190200808,0x201004040201008,0x201408040206408,0x202808040201208,0x200808040201008,0x20100f070201008,0x201008068301008,0xc840381c0e07008,0x301008040204032,0x20100c1c0c06032,0x201008190201008,0x201008040201008,0x801008040201008,0x203208040806432,0x201830180301008,0x201008ae0206408,0x20100c180c01808,0x783c090f0141008,0x10061d0f0780603,0x843c20020781203,0x843a1e04878101e,0x7410050f0741c1e,0x200a09028200603,0x1410030480c3009,0x141205048141209,0x240a09040141208,0xc40080400c1205,0x24120901820061d,0x1012030700c3a03,0x2008030e8241203,0x200609048240608,0xc1c090480c1809,0x241009ae8241009,0x2012080e8381c20,0x703a08048241009,0x244020100803829,0x101209048101220,0x385232040241208,0x20122004070520e,0x201009040201209,0x201009048201009,0x201009040200809,0x804009040241009,0x24140910080415e,0x241020048241209,0x20640e070c81009,0x57c1220048201008,0x381c20048201209,0x241209048101020,0x301214040241009,0x201209070241209,0xcc3c1e028241009,0x140a03018140a05,0x40080502d784005,0x141203028200a05,0xc80a09028141003,0xcc6620050146805,0x140a1d198700a05,0x140a05028140a20,0x141205028140a08,0x140a20028480a05,0x204020028800a05,0x141c05110146605,0x240808020244008,0x244008100801015,0x10101004880115d,0x244008af8801209,0xc81209020200809,0x203412048244008,0xc81220040d81220,0x547224040241208,0x802a20100804039,0xa02a32090547212,0x201220040e42a28,0x201208048207809,0x481209040241220,0x804020048201208,0xa06412125802420,0xa04008040206428,0xa05012100a05028,0x81000048240032,0x280004010240009,0x14020f8003202,0x1004170005c0404,0x830000c0081000,0x38000d060b00008,0x80004000201e00,0x400010240009,0x82e000b8080002,0x1202000081200,0x3c1c0f00038002c,0x580422010644400,0x880422010880422,0x1e06010700002,0x743007008742e01,0xb00006078180007,0x2e070085c2e01,0x180000078180c2c,0x200008040000006,0x100804800080c,0x28180c00070180c,0x418000e0040800,0x30001c038200004,0x1a0c060001007,0x80004830000c,0x24c0008040001808,0x70020049bd0001c,0x1c0007000046400,0x301e00060001800,0x30100c0e020000f,0x200e0104030020c,0xc0c030000e08,0x600e01190c8020c,0x40006030000e1d,0x180032038046432,0x140006030000006,0x7806030f078181e,0x7818030200c3a1e,0x78101e190784004,0x3c181e060303c18,0x200603050200a1e,0xc1a0c040141805,0x141809028200609,0x200a08028300a0c,0xc180c028301805,0x20060a018281008,0x3018030600c1403,0x30180302030060c,0x300608040100632,0xc180c0400c3a0c,0xc8100c018301809,0x30180c190204032,0x40000c04030100c,0x2400090f020001f,0x201e05000101e,0x403c04000103c04,0x781000020781400,0x3000080f0400033,0x1800070001c00,0x201e00078001e,0x4000100f0003c10,0xcc001e00078001e,0x783c0b000cc0000,0xcc0e0108040020b,0x40006030000e33,0x78161e03878161e,0x402001000183c00,0xc06000400e01,0xc3c03000180c00,0xc0803018140605,0xcc06040180c160b,0x7814031a00c2403,0xc3c030800c001e,0x140a03028783c10,0xc02030280c0605,0x4020030580c0603,0x180600018400607,0x701004040200a03,0x701008040140805,0x80401c028143805,0x881008040204020,0x200a22070381c1c,0x100a10028200a08,0x801008020141205,0x140808040200a1a,0x200b61040201008,0x8810050c0201008,0x140a0c110200a0e,0x201005028200a10,0x200a08040200a20,0x384405040200a08,0x144005100881005,0x380a22028200a08,0x201008100201005,0x201022110381c22,34]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_8 : List (List Nat) := [[w21,w96,w125,w146,w167,w182,w184,w202],[w96,w125,w146,w167,w182,w184,w200,w202],[w96,w125,w146,w167,w184,w200,w202],[w19,w96,w125,w146,w167,w184,w202],[w78,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w167,w184,w204],[w96,w125,w146,w167,w190,w191,w202],[w96,w125,w146,w167,w171,w184,w202],[w16,w96,w125,w146,w167,w191,w202],[w95,w96,w125,w146,w167,w184,w202],[w96,w123,w125,w146,w167,w184,w202],[w91,w96,w125,w146,w167,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_8 : LevelN true n114_T 8 n114_d8_8 :=
  levelStep_fast (nl := 163) (nx := n114_x7) (hintWords 512 7 [0xc0a030f00c3c03,0xc06191000c6403,0xc061201d880609,0x79500a0180c2e34,0x783c1e0180c3c1e,0x140a03018800605,0xb80605018200605,0x8006030180c4003,0xc2003040804003,0x783c1e018380622,0xc3c1e0f0780603,0x1406050f0783c03,0x140a050180c0a05,0xc24030280c0605,0xc06030180c0603,0xc20100800c2012,0x40200308048063c,0x4006100400c0603,0xc68030500c2003,0xc061e0f0cc3c05,0x7866330f0cc241e,0x783c33198786612,0x103c1f018100633,0x143c335687866ac,0x2040a05a680c063c,0x480a3a198142405,0x200609018200a33,0x495805568141205,0x4006100900c2003,0xc20120900c0610,0x482481090480610,0x495a121e0dd0233,0x495a120804020ac,0x395a0e0183158ac,0x400810080401803,0x242008080cc2004,0x401410040401210,0x102408090102410,0x400812050402010,0x401c10060406610,0xcc663319830200e,0x402012080402010,0x486633090486610,0x41943365b2c66ca,0x402410a70402010,0x3282433198482410,0x4820100932996cb,0x402012080402012,0x482012090402010,0x482012080482012,0x140a0032824cb,0x201609000241608,0x281600020100800,0x7c000b00810000a,0x1607040000801,0x34180b000200e37,0x1e0e058001c00,0x10320005810000c,0x1404000101400,0xdc00011e8001601,0x16000581c0007,0x28160b050001600,0x746e07008747a01,0x2c0200030180007,0x28160705804140b,0xdc0200030180007,0x180c001b81c023d,0xc01c00030180000,0x40140b058281c30,0x2c300b0c02c2e0b,0x38140f0703ac60a,0xc01c30070c01c30,0x381c0e18038600e,0x60141005040140e,0x40140e07028300a,0x3814170b8402e17,0x54140e07028140e,0x402a15080542a15,0x5424150a8542a12,0x102a150a8102a15,0x33424150a8542a12,0xf020cd0aab55a15,0x20502120853c743a,0x8078321d0807812,0x4ac8ce1d048643a,0x4024cd56ab59ace,0x282412090482410,0x402412050410212,0x20502040933420ad,0xf07881408102481,0x4830ad090603012,0x2042e12408499a18,0x3400812080282081,0xc9a036568d95a32,0xcc161d668495a12,0x40240a0582c140b,0x2c2010090cc200b,0x2c2404058cc2004,0xcc3a0b198282433,0x28321008040140a,0x402012080642012,0x242008080242008,0x743a0a090746612,0x48140a08028140a,0x48100a08040140a,0x40240a080401404,0x28140a05028140a,0x402565198402412,0x282410050282012,0x40661008010240a,0x301414040402410,0x28180a070401c10,0x104a101a828241d,0x4040350a8940835,0x486a20080c86a32,0x5942010080106a12,0x106a04080482035,0x4024101aa042010,0xd46c35190d42e12,0x942a25120c86a36,0x9420121a8944a35,0x482a25090482a10,0xd46a15120942a35,0x4024351d0402010,0xd424241d0482410,0x486a101a8d44824,0x402435080402435,0x4024351a8d46a12,0xd42012120406a18,0x381c001a8484835,0x781200048781000,0x30000a0f0280008,0x2e1e02000081e,0x603c08000103c0a,0x301400040781400,0x1c0a00038000d,0x78001e000780004,0x5c3c000f028000a,0x78001e000782e00,0x381e00070001400,0x4601e0f038000f,0x1c1c30038041c30,0x414000303c0c00,0x78141e03878141e,0x4000a030781400,0x280017038042e17,0x180c000003c0c06,0xc01004040200a00,0xc01008040140805,0x80400a028141405,0x881008040204020,0x200a22070381c0a,0x200a30028200a08,0x146008020141205,0x201008028101008,0x881005040201005,0x2044080283c1c08,0x141005180140a09,0x141008028c01005,0x880a08040141008,0x281022040141c08,0x141005040141405,0x801008028380a22,0x881c0e110201008,0x381c00110201022,0x381200048c01000,0x2c0004498300008,0x160102000140a,0x2c0e08000100217,0x3016000401c3000,0x1c0f00038000d,0x386000180c00004,0x140a0024c1400,0x6000010b8001601,0x16000581c0007,0x38000f0703c000e,0x41c30008c01c30,0x180c00038386007,0x2c0e010502c0200,0xc0f030000e0a,0x5c0e010b85c020b,0x180c00000180c00,0]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_9 : List (List Nat) := [[w96,w119,w125,w146,w167,w184,w202],[w96,w125,w146,w167,w184,w191,w199,w202],[w9,w96,w125,w146,w167,w184,w191,w202],[w96,w125,w146,w167,w184,w191,w200,w202],[w44,w96,w125,w146,w167,w184,w202],[w82,w96,w125,w146,w167,w191,w202],[w8,w96,w125,w146,w167,w191,w202],[w96,w119,w125,w146,w167,w191,w202],[w96,w125,w146,w167,w191,w199,w202],[w9,w96,w125,w146,w167,w191,w202],[w59,w96,w125,w146,w167,w191,w202],[w96,w125,w143,w146,w167,w191,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_9 : LevelN true n114_T 8 n114_d8_9 :=
  levelStep_fast (nl := 163) (nx := n114_x7) (hintWords 512 7 [0x143808020201005,0x143805040200a04,0x204020100803805,0x381c1c110201008,0x200a0804014440e,0x141405040143a05,0x101008028801004,0x142e08040201005,0x881005040201004,0x140a0c110200a0e,0x200a20040140a05,0x200a08040200a08,0x804405110141008,0x141005040144005,0x801008028380a22,0x881c0e110201008,0x245212110201022,0x85202090245229,0xe85232020240829,0x481009048241209,0x241209048081012,0x647412048e87409,0x20123a048242012,0x201008048201220,0x244009188c41008,0x207609188244009,0x1101830180301008,0xe00804040246c09,0x202008b30201008,0x241032040201209,0x2010171b0201009,0xe072081c0802644,0xe070121c0702408,0x141008040219e08,0x202412040201008,0x143a05090204964,0x201008040801008,0xa01020040a05008,0x48440e070886408,0x782412198cc2433,0xcc0833020cc3c33,0x4ac03a095407833,0x201208090147405,0x482412082042409,0x4824120900c2012,0x486612090482412,0x4824a91b8f02412,0x495a12080402412,0x495a120504024ac,0x4806441b0d888ac,0xc901e0200c081e,0x240616048480a08,0xcc2403b38202405,0x481003090480803,0x5c2412090200604,0x300608090480803,0x1418120700c1c12,0x7806030f078901e,0x483c48090782412,0x121601e240483c12,0xc06050f121a41e,0x480a12028480a05,0x15a405090480a3a,0xc24120900c24b0,0x4820120900c2412,0x4824030800c2003,0x482412090482412,0x480212090482412,0x480232090800215,0x6d012090044012,0x5c0812008402412,0x43012090042401,0x42401020100804,0x100232008480236,0x3dc0215020040801,0x540212008480204,0x42404020062012,0x40215008100812,0x6af51a55040215,0x482412090042412,0x48240100ad56a01,0x482412b48482401,0x48241200ad56a01,0x4021200b5c0201,0x42412008042412,0x82d632008cad420,0x5b9ec01b6db02001,0x1008150a8540210,0xd80236008c80204,0x40801020046401,0x40215008100204,0x100804090040215,0x5402010a8042404,0x3780358a952e8401,0x42570b784802de,0x5bcde008056eb7,0x6e812b9dcae212,0x42a15090056eb7,0x2dc02016f005bc01,0x800820100200212,0x204020040101175,0x8040201cbe07224,0x482412090822220,0x20732e140a0e232,0x22ec20100204020,0x804004040404020,0x484020020804008,0xa040081b0a04008,0x801020040801032,0x484020100801020,0x205008100804008,0x482420100804028,0x206428140c82412,0xa05028140801008,0x244012140a02420,0x80523a148e84009,0xa42420890c86432,0x240809bb8c8256f,0xc462321d8106432,0x2440091d080772f,0x804009100244032,0x481212048804012,0xc840091d8247612,0x48743a1d0484032,0xc8123204840643a,0x247631188ec7432,0xeeb832190c81209,0x80403b188c46231,0xc8763b188c47620,0x2064091b0ec6c09,0x5e04004040104020,0x5e44020040804008,0x804020080804008,0xa0400819080415f,0x8050200405c6c20,0x901020100202632,0x804020100e5f239,0xc825701c8484113,0x801039980a05076,0x204008ac8801020,0x804020100801020,0x804028040a01012,0xc82424bd0484020,0x801008040c85028,0xa02420140a05028,0x240812090246428,0x24641204dec2404,0x48137c1d0482412,0x480809be8402412,0x804004100481212,0x4812361d8481220,0xe8400904880643b,0x482412101f4747d,0xec2412090484114,0x24403b988c46232,0x484012048801220,0x804012048804009,0x4840091d8247612,0x48243a090484012,0x24123b188c47612,0xec6231188c47609,0xe84a241d8c4623b,0x5f82404090486a25,0x486a25128d40835,0x4824128a8482412,0x4c848253f8d42412,0x802432090806a35,0x486a10080d42435,0x482412090482412,0x4024351a8904835,0x482435090480835,0xd42435090482404,0x486a321a8486a36,0x482012090486a12,0xd46a35090482435,0x902435090482435,0xd424121a8d42412]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_10 : List (List Nat) := [[w96,w125,w146,w167,w191,w200,w202],[w11,w96,w125,w146,w167,w191,w202],[w44,w96,w125,w146,w167,w191,w202],[w96,w124,w125,w146,w167,w184,w202],[w46,w96,w125,w146,w167,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_10 : LevelN true n114_T 8 n114_d8_10 :=
  levelStep_fast (nl := 163) (nx := n114_x7) (hintWords 512 7 [0x3e86610198e866ee,0x4a2c8119a042410,0x5fc2572b88ced212,0x1066f6c08106780,0x41593356ab502ac,0x2042410a98e87545,0x4af43a1d0482481,0x8306321d083043a,0x4958ad56ab0643a,0x402410090482010,0x402412090482410,0x2046633092b020ad,0x4902ad090f07881,0x2b42410080415881,0x2b46cad192b15812,0x404a101a8c95836,0x6102025020d42a04,0xc86a32080806b85,0x402012090d44010,0xc86a8108042ca10,0xd46c350b8d82035,0x9474251204c6410,0x9420121a8944a35,0x4ae6250904a2e10,0xd46b34120950835,0x4024351d0402010,0xd424241d0482410,0x486a101a8d44824,0x482012080402435,0xdc20121a8d46a35,0xd46a10090902035,0x102412090d42424,0x484012c30480812,0x4824120961c6412,0x1024810904b1020,0x480812090482412,0x486c12090482412,0x1207448778c82412,0x482412083ec9010,0x4824120904a3012,0x4d5a4d2442c02574,0x4824101d0e820b0,0x48243a090482412,0x4824b0693496012,0x482412090482412,0x41a410090402412,0x22024120904824b0,0x482412090482412,0x1460070201c1005,0x140e05038200a04,0x1c40071001c3805,0x1c0e441101c0e07,0x200a0804014440e,0x146005040146005,0x101008028c01004,0x1c10050401c1005,0x200a0e110200a08,0x140a05028141222,0x141008028200a08,0x200a0e110140e08,0x140e05100144022,0x1c0a0e028880a08,0x384408038204008,0xc440703888440e,0x743c04018103c44,0xc2c09220141003,0x380789041100a09,0x110061d22010060e,0xc88070400c0844,0x380e0c018200e0c,0x1c3c050601c1003,0x780e1e0180c3c1e,0x1c3c070f01c3c07,0xc0a1e0781c3c44,0x146005180140a03,0x1c0a0e0281c0a30,0x110060701828060a,0x381c030380c880a,0x1c88172201c060e,0x1c1e0e071100e44,0x381c0e07]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8 : List (List Nat) := (((n114_d8_0 ++ n114_d8_1) ++ (n114_d8_2 ++ (n114_d8_3 ++ n114_d8_4))) ++ ((n114_d8_5 ++ (n114_d8_6 ++ n114_d8_7)) ++ (n114_d8_8 ++ (n114_d8_9 ++ n114_d8_10))))
theorem n114_l8 : LevelN true n114_T 8 n114_d8 := (LevelN_append (LevelN_append (LevelN_append n114_l8_0 n114_l8_1) (LevelN_append n114_l8_2 (LevelN_append n114_l8_3 n114_l8_4))) (LevelN_append (LevelN_append n114_l8_5 (LevelN_append n114_l8_6 n114_l8_7)) (LevelN_append n114_l8_8 (LevelN_append n114_l8_9 n114_l8_10))))
def n114_x8 := toC16 n114_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len8 : 125 = n114_d8.length := by decide +kernel
def n114_d9_0 : List (List Nat) := [[w68,w96,w125,w146,w167,w184,w202],[w49,w96,w125,w146,w167,w184,w202],[w72,w96,w125,w146,w167,w184,w202],[w39,w96,w125,w146,w167,w184,w202],[w28,w96,w125,w146,w167,w184,w202],[w88,w96,w125,w146,w167,w184],[w2,w96,w125,w146,w167,w184,w202],[w2,w96,w125,w146,w167,w184],[w96,w105,w125,w146,w167,w184,w202],[w96,w125,w146,w165,w167,w184,w202],[w41,w96,w125,w146,w167,w184,w202],[w54,w96,w125,w146,w167,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l9_0 : LevelN true n114_T 9 n114_d9_0 :=
  levelStep_fast (nl := 125) (nx := n114_x8) (hintWords 512 7 [0x202a15040582c1c,0x643ae80439c3a19,0x803408748802e08,0x541015040601017,0x201e0e068203008,0x702c150e0341c0f,0x702a1c0e8541016,0x543808100543820,0x702a0e070545808,0x21d61d04075d408,0x201008040801020,0x75d820070201c08,0x383a080e8541020,0x2040ed0a8203a0e,0x38102c070384015,0x5812150b0705808,0x5812190e0581216,0x25dc1c0d024321c,0x5412180485c3816,0x301a090c0242c09,0x58380d0603c120f,0x702a160a8702c09,0x5438320e0642a15,0x5418090a870121c,0x24321c060546030,0x2438090e058121c,0x30120c048241209,0x5412320c8646409,0x241830180301215,0xc01815048c9de15,0x2c1809180241830,0x282c1d0c8282a19,0x282a15050643a16,0x5c2019053c02017,0x542a0a0a854300a,0x3c140f050341418,0x2c1615058741a0a,0x402a0a0c82c2a15,0x2c2a0b0a82c2a0b,0x2814150e82c2a0a,0x403a19080283a1d,0x743a0a0a8742a1d,0x54141005040140a,0x40140a050282a0a,0x7414150a841e215,0x2c141d0e8281410,0x7c2c0b7407c2a19,0x7c2a1505bc81616,0x5c16f40fbcc1617,0x2c2a1f0a82c301f,0x3c3e0f058347e18,0x642a15058541a0b,0x7c161505864160b,0x2c2a0b0a82c2a1f,0x542a0b0a8fc1615,0x647a0b0c864160b,0xfc2a150a8547af5,0xf416f7058fdec19,0x2df00b0a82c2a0b,0x542a157c8542a3f,0x542a3f1f8f47a3f,0x1034fa0b85c083f,0x65fafc02059f616,0x1032047a3fdfc04,0x542a040c0542a15,0x3c080d268600815,0x540815068101e17,0x5c08040a8102a04,0x102a170a8102a04,0x10364d0a9340815,0x40a0300268102a17,0x542a040d86c0903,0x109a170b9342a15,0x542a1b0206e081b,0x109a170b9342a15,0x542a04828543615,0x5c9a4d0205c0815,0x341a15068349a17,0x341a0d068341a0d,0x341a0d068341a0d,0x542a150a8542a15,0x5436150a8542a15,0x4220f060a8542a15,0x542a1b0d86c3709,0x54361b0d86c2a15,0x5436150a8542a15,0x3c1c0d07a4c2a15,0x3a140e078382c0e,0x65260f0742d260f,0x24c1e0e0ba4c1e0e,0x3c1c184983c1c17,0xc01c0f078383093,0x5d2615498741c30,0x24c30930c24c2e93,0x24c1e0e0683c1a93,0x38600e180381e94,0xc01c30070c01c30,0x381e0e078381a0e,0x603a170e85c3a0d,0x381e0e06a4c301d,0x5c2e170b835260f,0x381e0e06a4c2e17,0x3c1c0d49835260f,0x341a0d06a4c1e0e,0x3e1c0f8683e180f,0x601e170785c1f0f,0x542a150a854300f,0x5c2a150b8542a15,0x44a23100c0542a18,0x5430178ac502f13,0x602f178b05c3015,0x5e30150b8602a15,0x642a1c0c8202a18,0x54111a0cc643815,0x2810190e071d408,0x82001c10028161c,0x3a0c0a041603808,0x2832190402a200e,0x46c32200b8202c16,0x6c2e1910068111c,0x223a3c0c8203008,0x3410150c0641019,0x381e088f03c320e,0x2032160e8341a19,0x203220040581419,0xf0101904020411f,0x3a40080c8381008,0x20401905484200a,0x3814080c8287819,0x2041221e020140e,0x38100a07038143c,0x743a09048741408,0x5813230e8743221,0x40442320a8742c09,0x41c1809108841232,0x642c1d064446030,0x582c090b0242c1d,0x241209048c81232,0x643a09060241809,0x6412320e8646416,0xc8183018030121d,0x681324190581217,0x264a090b0243009,0x3c180f048341818,0x246527930241a09,0xc0120c180c01928,0x202a1c740201809,0x743219040643815,0x2032200b8202c16,0x6410180405c401a,0x381a080c0225208,0x70100d0703c100f,0x8038190e074101c,0x20d41c04082041c,0x2039120703a1091,0x2032160e8583a19,0x201008040801020,0x4a83220070201c08,0x76561904080321d,0x203a0e070741019,0x38412e040825b2c,0x25220807021220e,0x4bc1616048541616,0x243216050582c09,0x5c641604cc0641a,0x242c091e0243009,0x3c120f060341218,0x581209758741a0c,0x2c640a0582c140b,0x30122f058241703,0x58140c898c06109,0x2464190b0742c09,0x58120904cc46416,0x302c09060247809,0x24640a080281332,0x306030060241419,0x307809194cc7809,0x301230048306030]) n114_cfg n114_l8 n114_len8 rfl (by decide +kernel)
def n114_d9_1 : List (List Nat) := [[w96,w125,w146,w167,w181,w184,w202],[w29,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w167,w184,w189,w202],[w15,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w167,w184,w202,w206],[w3,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w167,w182,w184,w202],[w32,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w167,w184,w190,w202],[w16,w96,w125,w146,w167,w184,w202],[w96,w125,w146,w167,w184,w202,w207],[w4,w96,w125,w146,w167,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l9_1 : LevelN true n114_T 9 n114_d9_1 :=
  levelStep_fast (nl := 125) (nx := n114_x8) (hintWords 512 7 [0x645219100241220,0x4d040200d8a44029,0x242a200b0242c09,0xc0601b060245229,0x2440090c8801914,0x2434200b8584016,0x2412090d068121a,0x6c4009060241809,0x2432200d8803619,0x641219100581216,0x801830180301219,0x24401b0d824341a,0x60120c180c0181b,0x3030099a8242c09,0x34120f0603c120d,0x683408060246009,0x6811360d0681015,0x6811370d0681017,0x6810160d080321a,0x2030080d0227008,0x681139078681c1a,0x70380806834340e,0x70401c7a8703a08,0xc810380e020401b,0x47c101c8a8381c1b,0x803408988c81032,0x2010080d068401a,0x6c400e040381008,0xc8101d9d020401d,0x80361b040c81c0e,0x20640e070803608,0x201209040c8100e,0x542a320a8542a15,0x5410080a8541032,0x302a080b0242c09,0x64100c0a8c06015,0x2012080b0241009,0x202c080c0581009,0x2012080c0601018,0x5410320c8646409,0x2432080a8202a19,0xc01819040581216,0x20653b0a8201830,0x6812160485c1015,0x201830180327808,0x201808180202c15,0x34120f0403c120d,0x242a080a8242a08,0x2432080c0601015,0x5c101904ca4113d,0x202e090d0227c09,0x201e09068202c16,0x20120904034120f,0x5438200e054381d,0x5590080a8701020,0x2478080e0541c0e,0x241009040f01208,0x602c080b0203008,0x767e20048201208,0x383a080e8541020,0x2041400a8203a0e,0x3810c8070384015,0x741c09048399008,0xc82e171907432c9,0x381a0c048603009,0x3c1341078301e0e,0x24320e0a83c1e09,0x241c0907058120e,0x3c1a0c048241209,0x3c1a09078241e0c,0x743009190742e32,0x34180e078381809,0x3c1e0907824320f,0x5c12320b85c1219,0x3c180f070381a0c,0x5c1e1a0483c1217,0x243009060241c09,0x3c18180483c120f,0x3c10150603c100f,0x3c100d07822840c,0x20320c07822860c,0x5c181a0405c180f,0x201e080c0201e08,0x3018080783c1818,0x70401c7b0703a08,0x3010180e0204017,0x480100c078381c0d,0x20180899030100c,0x3c100804020100c,0x5c400f068301e0c,0x30101d0c020401d,0x802e17040301c0e,0x20180e070302e08,0xcc323376030100e,0xcc3610083dc6610,0x54674408042081b,0xcc66330a841e945,0x2a22c170b86d5033,0x40212a0c8664210,0x518201b0806c321b,0xcc2c100d51c2c19,0x2a02e17540ce7e19,0x5c20190805c3610,0xcc203c0805c2e10,0x643610540402e10,0x4036330806c3610,0x5269018082a02017,0x5c1a100c0ce9410,0x5d500d5403c200f,0x282a0b0c8295017,0x583a1a0552c1615,0x5c2e0a0c8742c0a,0xf032180506c3210,0x281a0a0c0dc320a,0x6c140f055301e19,0x281619058741a0d,0x2c360b08028160b,0x2c360a058dc1637,0x743a190502a2e1d,0x74201d0d8401419,0x283a1d050dc3a19,0x5c36100c8402e0a,0x28140a1b828320a,0x6c6e100d86c200a,0x743a0a050403a0a,0x542a150a8542a0a,0x602a150a8542a15,0x542a180a8542a15,0x442a150a8542a15,0xf032110a8603015,0x4e832810ccac3219,0x5430150c8543081,0x66523c0b064783c,0xf102110c0602216,0x642a180a8610219,0x6022180c0603018,0x602b4d0a8602218,0x5d03491e05d0215,0x5422180c044783c,0x4422180c0443215,0x34220f0c03c300d,0x2c2a0a0a82c2a0a,0x5814160e8641415,0x5c14180c028321d,0x542e100c82a9c10,0x281e0a068282a19,0x2c2a0b0e834140f,0x5416100502c160a,0x54140b0a82c300b,0x74320a050543a0b,0x403a1908028321d,0x743a0a0c0742a1d,0x60141005040140a,0x2814180a8603215,0x60214f0a840140a,0x74140a080741415,0x281c3018038141d,0x5c2e170b829f0d1,0x381a0a0c0603018,0x3c1d50050281e0e,0x38600e0a8281e0e,0xc01c30070c01c30,0x381c0f07038600e,0x3c1c0f075441c0d,0x282e0a0b8282c0e,0x381e0d050601418,0x5c1e0d0503c140f,0x3414170b85c2e17,0x382e0a0503c1c0e,0x3814170503c1c0f,0x381e0e0c028140e,0x381e0f07060140f,0x5481e0f070541e0f,0x381e0e0b0381e0e,0x3c1e0e0683c1419,0x3c1c170783c1c17,0x38300f07838300f,0x281c30180381e0f,0x2c2e0b08028160b,0x381a0a058601618,0xc01c30070281e0e,0x38600e18038600e,0x40140e070381c30,0x28300a0c028200a,0x401e0d0503c1c0f,0x3814170b8402e17,0x140e07028140e]) n114_cfg n114_l8 n114_len8 rfl (by decide +kernel)
def n114_d9_2 : List (List Nat) := [[w96,w125,w146,w167,w184,w191,w202],[w96,w125,w146,w167,w191,w202],[w36,w96,w125,w146,w167,w202],[w96,w125,w146,w167,w184,w202,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l9_2 : LevelN true n114_T 9 n114_d9_2 :=
  levelStep_fast (nl := 125) (nx := n114_x8) (hintWords 512 7 [0x542a150a8542a15,0x482a150a8542415,0x482a150a8542a12,0x542a150a8542415,0x542e170a84c2a12,0x6c243c964987813,0x5676150a848241b,0x5aa953090542540,0x5c2e130b0483555,0x5424120d86c2413,0x482a12a78569a15,0x55c24191e526ac19,0x602e120985c2e13,0x482a180a8482e12,0x6024180b8483018,0x5c26120b85c2413,0x3424130985c2417,0x3b41a13078481e17,0x55f21578855de15,0x5602f050d8543617,0x5c2e1b09856b215,0x5e672d93c882718,0x576b95bad05c361b,0x6c36170985c2e13,0x5c2761b057ebc17,0x5c26150a8542617,0x5c2e130986c2e1b,0x5430150c0543013,0x542a180a8602a18,0x502e150b8503615,0x542a150a8542a15,0x502e150a85c2a15,0x4a078140a85c2e15,0x502e1b0d85c792e,0x5c361b0b8502e17,0x5c2e140a05c2e14,0x543a0e180c01c14,0x1102e170b85c3a15,0x381c0d221103018,0x381e0e0a910880f,0xc01c3007054880f,0x38600e18038600e,0x5881c0e070381c30,0x742c0e078381e0e,0x1103a182205c3a17,0x383244220381c44,0x5c89632203c1c0f,0x381a440b9102e17,0x3c1c17221101e0e,0x3c1a440b9101e0e,0x3c1a44079101e0e,0x3c1e0e]) n114_cfg n114_l8 n114_len8 rfl (by decide +kernel)
def n114_d9 : List (List Nat) := (n114_d9_0 ++ (n114_d9_1 ++ n114_d9_2))
theorem n114_l9 : LevelN true n114_T 9 n114_d9 := (LevelN_append n114_l9_0 (LevelN_append n114_l9_1 n114_l9_2))
def n114_x9 := toC16 n114_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len9 : 28 = n114_d9.length := by decide +kernel
def n114_d10_0 : List (List Nat) := [[w96,w125,w146,w167,w184,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l10_0 : LevelN true n114_T 10 n114_d10_0 :=
  levelStep_fast (nl := 28) (nx := n114_x9) (hintWords 512 7 [0x3a82ae90aba02ae7,0x542a15758543615,0x3b9da15760342a15,0x3cc36f278bc1de0d,0x342af67a85436f4,0x6df4f90d835f0f7,0x3f9fa0d0abf1f615,0x4042a1b803fc2a0d,0x56040d0686c360d,13]) n114_cfg n114_l9 n114_len9 rfl (by decide +kernel)
def n114_d10 : List (List Nat) := n114_d10_0
theorem n114_l10 : LevelN true n114_T 10 n114_d10 := n114_l10_0
def n114_x10 := toC16 n114_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len10 : 1 = n114_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_L : LowN true n114_R n114_T 11 :=
  lowSearch n114_B n114_l10 (by decide +kernel)


def raw : Nat := 16927600284491497671
def wit : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n114_T) (V := 13) (p0 := 0) (p1 := 3) (p2 := 19) (p3 := 27)
    (by decide +kernel) (by decide +kernel) n114_B n114_L h hlt

end PEqualNP.Outside.V_meta_127781__k13

theorem PEqualNP.Outside.V_meta_127781__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600284491497671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600284491497671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127781__k13.upper, PEqualNP.Outside.V_meta_127781__k13.lower⟩
