import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127901__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17361641481138401520
def w2 : Nat := 12297829382473034410
def w3 : Nat := 2459565876494606882
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17940362863843014904
def w6 : Nat := 14178673876263027908
def w7 : Nat := 4919131752989213764
def w8 : Nat := 18085043209519168250
def w9 : Nat := 723401728380766730
def w10 : Nat := 18229723555195321596
def w11 : Nat := 868082074056920076
def w12 : Nat := 17205139006049021636
def w13 : Nat := 12249977906276641280
def w14 : Nat := 14902075604643794638
def w15 : Nat := 12153149036796881064
def w16 : Nat := 9982943851654580874
def w17 : Nat := 17506321826814554866
def w18 : Nat := 18374966859414961920
def w19 : Nat := 144680345676153346
def w20 : Nat := 47851476196393130
def w21 : Nat := 17072280789786094828
def w22 : Nat := 3472328296227680304
def w23 : Nat := 11574427654092267680
def w24 : Nat := 18446462603027742720
def w25 : Nat := 15914838024376868060
def w26 : Nat := 1012762419733073422
def w27 : Nat := 17216961135462248174
def w28 : Nat := 5787213827046133840
def w29 : Nat := 18432388630850633676
def w30 : Nat := 18378344610675883788
def w31 : Nat := 10127624197330734220
def w32 : Nat := 17721934948970067440
def w33 : Nat := 18422818335611355050
def w34 : Nat := 6124988953138320640
def w35 : Nat := 14472538235963230424
def w36 : Nat := 14738254668489084040
def w37 : Nat := 3684563667122271010
def w38 : Nat := 17197820544983690922
def w39 : Nat := 12316969972951591662
def w40 : Nat := 18394107449893519172
def w41 : Nat := 19140590478557252
def w42 : Nat := 14699973487531969536
def w43 : Nat := 57421771435671756
def w44 : Nat := 9857404096456984780
def w45 : Nat := 4222176191250444
def w46 : Nat := 71776995251257548
def w47 : Nat := 16927600444109941482
def w48 : Nat := 18446742978492890880
def w49 : Nat := 16348879061405328098
def w50 : Nat := 17361640450346250240
def w51 : Nat := 16204198715729174752
def w52 : Nat := 18446743030032498444
def w53 : Nat := 1085102528146640640
def w54 : Nat := 18438018216285503456
def w55 : Nat := 2242545224836390656
def w56 : Nat := 17213020425657839328
def w57 : Nat := 1012763381805747950
def w58 : Nat := 18442521884633399280
def w59 : Nat := 17149970030859972320
def w60 : Nat := 13889313184910721216
def w61 : Nat := 18446743124521778978
def w62 : Nat := 15408456724316018112
def w63 : Nat := 18446743803126611904
def w64 : Nat := 71776849222369450
def w65 : Nat := 13889313236450328780
def w66 : Nat := 18429011059978338282
def w67 : Nat := 18446687779573189836
def w68 : Nat := 18446743854666219468
def w69 : Nat := 4557430798604517162
def w70 : Nat := 12295014933352983280
def w71 : Nat := 1085155304704786176
def w72 : Nat := 18442521678474969024
def w73 : Nat := 17298308838269644860
def w74 : Nat := 17216960989433360076
def w75 : Nat := 18374967890207113200
def w76 : Nat := 6148915056308737450
def w77 : Nat := 18398892962585378730
def w78 : Nat := 13310591802206107832
def w79 : Nat := 71776119077928960
def w80 : Nat := 17723341293061797120
def w81 : Nat := 18438581174828990434
def w82 : Nat := 18446712063318287074
def w83 : Nat := 67555025218437360
def w84 : Nat := 18446475848706886668
def w85 : Nat := 12259548201515919906
def w86 : Nat := 18446463479201071308
def w87 : Nat := 225176545447116
def w88 : Nat := 12297828652328593920
def w89 : Nat := 18446744009285042160
def w90 : Nat := 876173328588
def w91 : Nat := 18446743940565565408
def w92 : Nat := 66992066674950382
def w93 : Nat := 18446727516610621680
def w94 : Nat := 264913582878960
def w95 : Nat := 1030792151280
def w96 : Nat := 262705969688302
def w97 : Nat := 17216960113260031488
def w98 : Nat := 1022202216686
def w99 : Nat := 71777149870080240
def w100 : Nat := 17216961075332706016
def w101 : Nat := 17216960173389573646
def w102 : Nat := 16204198775858716910
def w103 : Nat := 18446500132451983906
def w104 : Nat := 18085042135777344000
def w105 : Nat := 6148914326164296960
def w106 : Nat := 15924972171512831440
def w107 : Nat := 15987177248027172096
def w108 : Nat := 17506320933461357090
def w109 : Nat := 2459566769847804658
def w110 : Nat := 71776411135705156
def w111 : Nat := 1085099281151364108
def w112 : Nat := 1085102579686248204
def w113 : Nat := 18420003542893920160
def w114 : Nat := 6872316011595390720
def w115 : Nat := 14468034567615334600
def w116 : Nat := 13889382634531913706
def w117 : Nat := 18446674533894045888
def w118 : Nat := 4557430618215890688
def w119 : Nat := 17361429550272098352
def w120 : Nat := 3472329120861401328
def w121 : Nat := 17361640656504680496
def w122 : Nat := 17364455930258452650
def w123 : Nat := 47851819793776890
def w124 : Nat := 12297829726070418170
def w125 : Nat := 18429010879589711808
def w126 : Nat := 18446650250148948650
def w127 : Nat := 18442521541036015520
def w128 : Nat := 14757394382794312704
def w129 : Nat := 18374967589559402410
def w130 : Nat := 54044200563376362
def w131 : Nat := 13889359544787725034
def w132 : Nat := 187647121205930
def w133 : Nat := 17361652175606971050
def w134 : Nat := 18446743708637331370
def w135 : Nat := 730144440490
def w136 : Nat := 16927600263721315008
def w137 : Nat := 13889313365299347690
def w138 : Nat := 17578660955975578368
def w139 : Nat := 17578661651760280482
def w140 : Nat := 6727635726048779532
def w141 : Nat := 12297828798357482018
def w142 : Nat := 17361588498421825728
def w143 : Nat := 67554819060007104
def w144 : Nat := 17365863657329651964
def w145 : Nat := 17294086662078394416
def w146 : Nat := 18374967735588290508
def w147 : Nat := 12295014589755599520
def w148 : Nat := 17361641137541017760
def w149 : Nat := 17361641274979971264
def w150 : Nat := 13889313391069151472
def w151 : Nat := 18085042865921784490
def w152 : Nat := 1080881434287149040
def w153 : Nat := 3689348595698578176
def w154 : Nat := 12297829683120745200
def w155 : Nat := 17361641180490690730
def w156 : Nat := 3689349471871906764
def w157 : Nat := 1085103558938791920
def w158 : Nat := 18442520853841248000
def w159 : Nat := 70369474338488490
def w160 : Nat := 12297828695278266890
def w161 : Nat := 8102099357864587376
def w162 : Nat := 18446612720724707464
def w163 : Nat := 7378697629483820646
def w164 : Nat := 18446743562608443272
def w165 : Nat := 8608480056630015744
def w166 : Nat := 281406257299440
def w167 : Nat := 18446463633819894000
def w168 : Nat := 15046755950319947984
def w169 : Nat := 18384537154654240546
def w170 : Nat := 12731870419501494448
def w171 : Nat := 18446537661876225092
def w172 : Nat := 18446743270550667076
def w173 : Nat := 13527611517561453312
def w174 : Nat := 5497853135693827148
def w175 : Nat := 18446743665687658400
def w176 : Nat := 18446639212082995360
def w177 : Nat := 6510615555426900570
def w178 : Nat := 3617008641903833650
def w179 : Nat := 1073741824250
def w180 : Nat := 70369817935872250
def w181 : Nat := 275951648832250
def w182 : Nat := 18377781652132396810
def w183 : Nat := 18446743021442563850
def w184 : Nat := 2814792717434890
def w185 : Nat := 18446473641093696010
def w186 : Nat := 18397485201154441040
def w187 : Nat := 18446550907555369040
def w188 : Nat := 18446743322090274640
def w189 : Nat := 12659529495044140800
def w190 : Nat := 281105609588650
def w191 : Nat := 17364456273855836410
def w192 : Nat := 18446463333172183210
def w193 : Nat := 17361553176610775200
def w194 : Nat := 17361464872083148880
def w195 : Nat := 57608834441325294
def w196 : Nat := 258290743306986
def w197 : Nat := 3038287259199220266
def w198 : Nat := 4340410370284600380
def w199 : Nat := 278159262022908
def w200 : Nat := 18229722472863562752
def w201 : Nat := 1082331758844
def w202 : Nat := 18388477864458649392
def w203 : Nat := 280581623578416
def w204 : Nat := 18446515585744318512
def w205 : Nat := 18446743184651321136
def w206 : Nat := 14974414888423640832
def w207 : Nat := 6144129543616877892
def w208 : Nat := 187939178982126
def w209 : Nat := 12297642319467380872
def w210 : Nat := 6148821159733690436
def w211 : Nat := 18442465603381939392
def w212 : Nat := 187990718589690
def w213 : Nat := 4919132337104766156
def w214 : Nat := 12297829674530810606
def w215 : Nat := 14974415764596969420
def w216 : Nat := 5787214514240901360
def w217 : Nat := 17361640793943634000
def w218 : Nat := 11574427997689651440
def w219 : Nat := 723402415575534250
def w220 : Nat := 18413248040372076424
def w221 : Nat := 17651002172490708212
def w222 : Nat := 45036683478958240
def w223 : Nat := 176609055252640
def w224 : Nat := 18445336677350834170
def w225 : Nat := 18446738554676574970
def w226 : Nat := 11038065953290
def w227 : Nat := 22518341739479120
def w228 : Nat := 88304527626320
def w229 : Nat := 17339123139398922400
def w230 : Nat := 1083695196212432650
def w231 : Nat := 17316604797659443280
def w232 : Nat := 1085097073538173450
def w233 : Nat := 17361652519204354810
def w234 : Nat := 6076574518398440532
def w235 : Nat := 70932776479359228
def w236 : Nat := 12587190073825341102
def w237 : Nat := 11719107999768421026
def w238 : Nat := 13455272147882261178
def w239 : Nat := 12288259087233755784
def w240 : Nat := 17348130476094714048
def w241 : Nat := 1084258154755919628
def w242 : Nat := 281251638476748
def w243 : Nat := 17365019232399323388
def w244 : Nat := 17307597460963651632
def w245 : Nat := 12297791853048793224
def w246 : Nat := 6148895926524396612
def w247 : Nat := 12297904441321516782
def w248 : Nat := 12297679264776069666
def w249 : Nat := 17361654726817545468
def w250 : Nat := 6147507294877799760
def w251 : Nat := 12320347724212513530
def w252 : Nat := 12252792698994076170
def w253 : Nat := 12297818344407081120
def w254 : Nat := 6148909172203540560
def w255 : Nat := 12297917687000660730
def w256 : Nat := 12297652773417781770
def w257 : Nat := 18446744069414584320

def s0_T : Nat := 8680820740569200760
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64]
def s0_QM : List Nat := [2,4,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 3761688987579986996
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,16,32]
def s1_QM : List Nat := [1,2,8,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w4,w5],[w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w4,w1],[w7,w4,w1],[w4,w1,w8],[w9,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 6221254864074593878
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,16]
def s2_QM : List Nat := [1,8,32]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 3 3 8 73 511 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,1,2,5]]
def s2_d_1 : List (List Nat) := [[w2,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w4,w10],[w2,w10],[w11,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 3 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 3) (nx := s2_x_2) (decHints s2_P 5 [274960]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 15625477333024561368
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,16,128]
def s3_QM : List Nat := [2,4,32]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 2176397729120656948
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (18374966859414961920,4,[2,0,1],false) := mkSlice (w := 8) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_4 : SliceProp true s4_R s4_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(12297829382473034410,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[2,0,1],false),(1085102592571150095,3,[0,3,1],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_4
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(3,0,1)]),(0,[]),(2,[]),(3,[(2,1,2)]),(0,[(2,0,1)]),(1,[]),(3,[]),(2,[(2,0,2)]),(4,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,5,9,10,11,12],[0,1,3,6,7,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,32,512,1024,2048,4096]
def s4_QM : List Nat := [1,2,8,64,128,256,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 10 10 511 6 9 512 35253226045953 18014398509481983 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[6,2,3,7,9,0,1,11,10,8,12,13,5,4,14,15],[16,19,20,21,22,23,17,18,24,25]]
def s4_d_2 : List (List Nat) := [[w9,w12,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 1 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w9,w13,w14,w1],[w9,w13,w6,w1],[w15,w13,w4,w1],[w16,w13,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 1) (nx := s4_x_2) (decHints s4_P 2 [133]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 4 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w2,w4,w1,w17,w18],[w19,w2,w4,w1,w18],[w9,w3,w4,w1,w18],[w20,w3,w4,w1],[w2,w4,w21,w1,w18],[w9,w2,w14,w1,w18],[w2,w4,w14,w1,w18],[w2,w14,w1,w18],[w9,w2,w6,w1,w18],[w9,w13,w4,w1],[w13,w2,w4,w1,w10],[w22,w13,w2,w4,w1],[w20,w2,w4,w1,w10],[w20,w22,w2,w4,w1],[w15,w2,w4,w1,w18],[w16,w2,w4,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 4) (nx := s4_x_3) (decHints s4_P 34 [8531648381555778070,12684984904356169011,11970128]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 16 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w3,w2,w4,w1,w18],[w23,w2,w4,w1,w18],[w9,w2,w4,w1,w18],[w13,w2,w4,w1],[w20,w2,w4,w1],[w2,w4,w1,w10,w18],[w22,w2,w4,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 16) (nx := s4_x_4) (decHints s4_P 133 [1225299272476659729,1457776774446317728,12755320061802263040,2536089616591336884,16285579231400690848,627543308416976135,12804543028920705794,1268742990260253113,5670036480069812545,1448673302149275921,1]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 7 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w2,w4,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 7) (nx := s4_x_5) (decHints s4_P 26 [266557567617406977,9906742328235185]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 6220625642775648784
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (18374966859414961920,7,[1,2,0,4],false) := mkSlice (w := 8) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(18374966859414961920,7,[1,2,0,4],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[4,9,11,12,18,20,22,25,30],[0,1,2,3,5,6,8,13,14,15,16,17,23,27])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [16,512,2048,4096,262144,1048576,4194304,33554432,1073741824]
def s5_QM : List Nat := [1,2,4,8,32,64,256,8192,16384,32768,65536,131072,8388608,134217728]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 16383 9 14 16384 (ofL [72061992352890881,4503874522055680]) (ofL [1152921504606846975,1152921504606846975,63]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_7 : List (List Nat) := [[w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [118752]) s5_cfg (LevelN_nil true s5_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 8 := lowSearch s5_B s5_l_7 (by decide +kernel)

def s6_T : Nat := 8536140394893047414
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,16,32,64]
def s6_QM : List Nat := [1,8,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,1,3]]
def s6_d_1 : List (List Nat) := [[w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w2,w4,w8],[w22,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 14033993530586874562
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,64,128]
def s7_QM : List Nat := [1,4,8,16,32]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,3,2,1]]
def s7_d_1 : List (List Nat) := [[w26,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w4,w27,w1],[w9,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12816]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 1446803456761533460
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,16]
def s8_QM : List Nat := [1,8,32,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 2 4 16 17 255 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w27,w8],[w7,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w2,w4,w8],[w7,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12306]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 8391460049216894068
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,16,32,64]
def s9_QM : List Nat := [1,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 3 4 2 4 85 255 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 519047777094993716
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[2,1,3],false),(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(1,0,2)]),(1,[(1,1,2)]),(0,[(1,0,1)]),(1,[]),(0,[]),(2,[]),(0,[(1,0,2)]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,4,8,9,10],[0,1,3,6,7,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,16,256,512,1024]
def s10_QM : List Nat := [1,2,8,64,128,2048,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 8 8 511 5 9 512 68853957121 35184372088831 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[3,5,1,4,7,8,10,6,9,0,2]]
def s10_d_3 : List (List Nat) := [[w2,w1,w10,w29],[w2,w4,w1,w30],[w11,w2,w1,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 3 [553]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 3 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w2,w4,w1,w10,w18],[w11,w2,w4,w1,w18],[w2,w4,w1,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 3) (nx := s10_x_3) (decHints s10_P 20 [2483486868481528586,71255]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w2,w4,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 22 [1245337991002469088,336859414]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 8970181431921507452
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,64]
def s11_QM : List Nat := [1,2,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,3,1]]
def s11_d_1 : List (List Nat) := [[w31,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w0,w4,w1],[w7,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 1 [0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 4 [12321]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 6294439474727901018
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[1,0,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,3,1)]),(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(0,[(3,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,8,9,10,12],[0,5,7,11,13])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,256,512,1024,4096]
def s12_QM : List Nat := [1,32,128,2048,8192]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 6 6 31 7 5 32 1108378657 34359738367 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s12_d_3 : List (List Nat) := [[w2,w4,w32,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [4]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w13,w2,w4,w1,w18],[w2,w4,w1,w18,w33],[w20,w2,w4,w1,w18],[w34,w2,w4,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 12 [106859325424928]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 4 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w2,w4,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 4) (nx := s12_x_4) (decHints s12_P 18 [144282808268890592,4067934]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 4024027668844918744
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14757395258967641292,4,[3,0,2],false) := mkSlice (w := 2) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],true) := mkSlice (w := 4) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(14757395258967641292,4,[3,0,2],false),(6148914691236517205,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],true),(1085102592571150095,4,[0,1,3],false),(71777214294589695,3,[0,1,2],false)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(0,0,2)]),(2,[]),(1,[]),(0,[(3,1,2)]),(3,[(3,0,1)]),(0,[]),(2,[(1,0,2)]),(3,[]),(4,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,6,7,8,9,10,12,13],[0,1,2,5,11,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,64,128,256,512,1024,4096,8192]
def s13_QM : List Nat := [1,2,4,32,2048,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 10 10 127 9 7 128 72624976668147841 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,2,6,8,9,0,1,11,10,7,12,13,4,14,15,16],[5,17,18,19,20,21,22,23,24,25]]
def s13_d_2 : List (List Nat) := [[w35,w18,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 1 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w36,w8,w18,w33],[w37,w8,w18,w33],[w4,w38,w8,w18],[w39,w4,w8,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 1) (nx := s13_x_2) (decHints s13_P 2 [133]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 4 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w2,w4,w1,w18,w40],[w41,w2,w4,w1,w18],[w7,w28,w4,w18],[w7,w4,w1,w18,w33],[w4,w8,w18,w33],[w2,w42,w4,w8,w18],[w43,w2,w4,w8,w18],[w28,w2,w42,w4,w18],[w43,w28,w2,w4,w18],[w2,w36,w4,w1,w18],[w2,w36,w1,w18,w33],[w2,w36,w1,w18],[w37,w2,w1,w18,w33],[w44,w2,w4,w1,w18],[w2,w4,w38,w1,w18],[w2,w39,w4,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 4) (nx := s13_x_3) (decHints s13_P 36 [8455676687562047766,2909337800191195541,191526502]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 16 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w7,w2,w4,w1,w18],[w2,w4,w8,w18],[w28,w2,w4,w18],[w2,w4,w1,w18,w33],[w34,w2,w4,w1,w18],[w2,w42,w4,w1,w18],[w43,w2,w4,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 16) (nx := s13_x_4) (decHints s13_P 129 [16149986896835182594,5313183783560626,16236801822626414635,7718618004143145217,3315415688303835931,3655558586999288836,3536393480383234353,12948521888593756896,9128836156535943750,2470141597821514304,2]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 7 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w2,w4,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 7) (nx := s13_x_5) (decHints s13_P 26 [3098670757875580960,5369072887472419]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 18068717411758045888
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [64,128,2048,4096]
def s14_QM : List Nat := [4,8,16,32,256]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 4 5 32 33825 1048575 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w2,w4,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 1521959259835667938
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (225176545447116,4,[0,3,2],false) := mkSlice (w := 2) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (264913582878960,4,[3,0,1],false) := mkSlice (w := 4) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (47851476196393130,4,[1,2,4],true) := mkSlice (w := 1) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (9838263505978427528,4,[3,2,4],false) := mkSlice (w := 3) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (16557098929935,4,[1,0,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (14757395258967641292,6,[0,3,2,4],false) := mkSlice (w := 2) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (14355442858917939,4,[2,0,4],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SliceProp true s15_R s15_T (67555025218437360,4,[4,0,1],false) := mkSlice (w := 4) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SliceProp true s15_R s15_T (71777214294589695,7,[1,2,0,4],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SliceProp true s15_R s15_T (281470681808895,7,[1,0,3,2],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_17 : SliceProp true s15_R s15_T (1095216660735,3,[1,2,0],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_18 : SliceProp true s15_R s15_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_19 : SliceProp true s15_R s15_T (18446462603027742720,4,[1,3,0,2],true) := mkSlice (w := 16) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(4919131752989213764,4,[2,3,4],false),(93823560602965,4,[1,2,3],false),(5787213827046133840,4,[1,3,4],false),(225176545447116,4,[0,3,2],false),(264913582878960,4,[3,0,1],false),(217020518514230019,4,[0,3,4],false),(47851476196393130,4,[1,2,4],true),(3472328296227680304,4,[0,3,4],false),(9838263505978427528,4,[3,2,4],false),(16557098929935,4,[1,0,3],false),(14757395258967641292,6,[0,3,2,4],false),(868082074056920076,3,[0,3,4],false),(14355442858917939,4,[2,0,4],false),(3689348814741910323,6,[0,2,3,4],false),(67555025218437360,4,[4,0,1],false),(71777214294589695,7,[1,2,0,4],false),(281470681808895,7,[1,0,3,2],false),(1095216660735,3,[1,2,0],false),(23925738098196565,4,[1,2,4],false),(18446462603027742720,4,[1,3,0,2],true)]
set_option maxRecDepth 16384 in
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_19
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(0,0,1)]),(2,[(1,1,2)]),(3,[]),(4,[(1,1,2)]),(5,[(1,1,2)]),(6,[]),(7,[(1,1,2)]),(8,[(1,0,2),(1,0,1)]),(6,[(1,0,2)]),(9,[(2,0,2)]),(10,[(1,1,3),(1,0,2)]),(0,[]),(11,[]),(2,[(3,1,2)]),(12,[]),(4,[(3,1,2)]),(13,[(3,2,3)]),(13,[(1,2,3)]),(6,[(2,0,1)]),(14,[(1,1,2)]),(9,[]),(5,[]),(0,[(3,1,2)]),(3,[(0,0,1)]),(1,[]),(4,[]),(15,[]),(16,[]),(10,[(1,1,2),(1,1,3)]),(17,[]),(18,[(0,0,1)]),(13,[(1,2,3),(2,0,2)]),(14,[]),(6,[(2,0,2)]),(2,[]),(15,[(0,0,1),(3,0,2)]),(15,[(2,0,1),(0,1,2)]),(8,[(1,0,2)]),(18,[]),(8,[(1,0,1)]),(8,[]),(3,[(1,0,2)]),(12,[(0,0,2)]),(1,[(3,0,1)]),(15,[(1,0,3),(0,4,1)]),(19,[]),(16,[(0,0,1)]),(16,[(3,0,1)]),(16,[(3,0,3),(0,0,1)]),(15,[(3,0,1),(0,0,2)]),(16,[(1,0,1),(2,1,3)]),(13,[]),(10,[]),(15,[(1,0,2),(2,0,1)]),(7,[]),(16,[(1,0,1)]),(15,[(0,1,2),(1,4,0)]),(10,[(1,1,3)]),(10,[(1,1,2)]),(15,[(3,0,2)]),(15,[(2,1,3),(1,0,2)]),(15,[(2,1,3)]),(15,[(1,0,2),(0,1,3)]),(15,[(0,1,3)]),(9,[(3,0,1)]),(15,[(2,0,2),(1,0,1)]),(16,[(2,0,3),(2,0,1)]),(16,[(2,0,1),(2,0,2)]),(15,[(0,1,2)]),(15,[(3,1,2),(0,0,1)]),(15,[(2,0,1)]),(15,[(3,0,1)]),(15,[(1,0,3)]),(16,[(2,0,2)]),(13,[(2,0,3)]),(16,[(2,0,2),(1,4,1)]),(16,[(1,1,2)]),(15,[(0,0,1)]),(16,[(0,0,3)]),(16,[(2,0,3)]),(15,[(3,0,1),(3,0,2)]),(15,[(3,0,1),(1,0,3)]),(0,[(2,1,2)]),(5,[(3,1,2)]),(7,[(3,1,2)]),(16,[(3,1,2)]),(15,[(3,0,3),(3,4,1)]),(15,[(0,0,2)]),(15,[(1,0,2)]),(16,[(2,0,1)]),(15,[(2,1,3),(3,0,2)]),(15,[(3,1,2)]),(8,[(3,0,1)]),(16,[(0,0,3),(1,1,2)]),(15,[(1,0,1)]),(16,[(2,0,3),(1,1,2)]),(13,[(1,0,3)]),(16,[(0,0,2)]),(15,[(3,0,3)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,5,6,7,8,10,12,16,17,18,19,20,24,26,28],[0,2,3,4,9,11,13,14,15,21,22,23,25,27,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,32,64,128,256,1024,4096,65536,131072,262144,524288,1048576,16777216,67108864,268435456]
def s15_QM : List Nat := [1,4,8,16,512,2048,8192,16384,32768,2097152,4194304,8388608,33554432,134217728,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 100 100 65535 15 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[26,6,21,3,17,25,27,18,28,14,7,2,23,39,33,5],[30,52,15,0,53,46,4,22,35,41,48,1,38,47,88,12],[56,58,19,78,60,36,55,62,9,54,20,71,72,77,74,64],[69,50,92,16,45,95,73,29,32,90,31,34,13,10,66,11],[70,37,57,80,111,79,76,100,112,8,110,113,123,104,115,117],[120,121,49,51,105,106,107,109,114,118,122,59,170,202,206,86],[89,101,102,103,116,119,156,177,187,124,139,145,148,149,164,175],[176,179,181,198,200,210,214,219,222,225,228,229,239,241,253,255],[277,280,295,314,108,43,125,126,131,144,147,150,154,159,161,169],[172,182,183,184,189,192,193,194,195,196,204,205,207,208,209,212],[216,75,224,226,227,230,240,243,244,254,262,263,269,278,281,294],[298,299,315,40,127,132,133,134,135,136,137,138,65,155,157,162],[165,166,167,171,178,180,186,190,191,197,201,203,211,213,215,217],[218,221,234,238,245,247,248,252,256,261,265,267,268,270,271,272],[276,283,286,290,291,292,293,301,304,308,310,311,97,42,44,140],[141,142,143,146,151,152,160,163,168,173,174,185,220,223,233,235],[236,237,242,246,251,257,258,260,264,266,273]]
def s15_d_3 : List (List Nat) := [[w45,w46,w47,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [139]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4_0 : List (List Nat) := [[w2,w49,w50,w18,w48],[w2,w51,w18,w48,w52],[w53,w2,w4,w54,w48],[w55,w2,w4,w54,w48],[w2,w4,w56,w50,w48],[w57,w2,w4,w58,w48],[w2,w4,w59,w1,w48],[w2,w60,w50,w18,w61]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 9 [16348315124960012]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 : List (List Nat) := [[w20,w4,w62,w1,w48],[w20,w2,w4,w50,w63],[w64,w2,w65,w1,w48],[w2,w4,w1,w66,w48],[w47,w58,w67,w48],[w46,w47,w1,w48],[w45,w46,w47,w18,w24],[w47,w58,w24,w48,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 24 [11667628231464041355,13527704677100932554,13551209298675843323,1979]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_2 : List (List Nat) := [[w47,w58,w48,w68],[w46,w53,w2,w60,w48],[w45,w46,w2,w60,w48],[w69,w2,w4,w58,w48],[w70,w2,w60,w4,w48],[w71,w2,w4,w72,w48],[w2,w4,w73,w18,w24],[w2,w74,w1,w75,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_2 : LevelN true s15_T 4 s15_d_4_2 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 16 [13455554886484671115,176685307181739]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_3 : List (List Nat) := [[w76,w4,w1,w77,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_3 : LevelN true s15_T 4 s15_d_4_3 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 0 []) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4 : List (List Nat) := ((s15_d_4_0 ++ s15_d_4_1) ++ (s15_d_4_2 ++ s15_d_4_3))
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append (LevelN_append s15_l_4_0 s15_l_4_1) (LevelN_append s15_l_4_2 s15_l_4_3))
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 25 = s15_d_4.length := rfl
def s15_d_5_0 : List (List Nat) := [[w2,w78,w1,w18,w24,w48],[w2,w78,w1,w18,w48],[w79,w2,w78,w1,w18],[w9,w49,w18,w24],[w9,w4,w51,w18,w48],[w4,w27,w1,w80,w18,w24],[w4,w27,w1,w80,w18,w48],[w2,w49,w1,w18,w81,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 54 [8707943583942642573,11221206224080706489,18176171291608644795,12155516848114314939,14194356580915065314,604103]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := [[w2,w49,w1,w18,w24,w82],[w83,w2,w49,w18,w24],[w2,w49,w1,w18,w24,w48],[w2,w49,w1,w18,w48],[w79,w2,w49,w1,w18],[w2,w51,w18,w30,w24],[w2,w27,w1,w18,w84,w48],[w11,w2,w51,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 106 [909665318324124603,2196836860366027900,8330730479796423867,13242781703175124935,8987838812419246016,4121709260436110347,11040514817031161657,10600203361846000764,13344741823096539081,820490519463839691,8094776354]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 : List (List Nat) := [[w2,w27,w1,w18,w48,w52],[w11,w2,w27,w50,w18,w48],[w85,w51,w18,w24],[w2,w51,w18,w24,w86],[w87,w2,w51,w18,w48],[w87,w88,w27,w1,w18,w48],[w2,w4,w1,w54,w48],[w2,w4,w51,w58,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelN true s15_T 5 s15_d_5_2 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 97 [12735071142947467019,10511697005186697520,14114595744548702476,1962948978229715197,12919476246471789363,16077323732022151985,2406651397801072656,2310665544809350959,2475608887894194976]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_3 : List (List Nat) := [[w2,w4,w51,w18,w48,w89],[w53,w2,w4,w51,w18,w48],[w2,w4,w51,w54,w48],[w90,w2,w51,w18,w24,w48],[w90,w2,w51,w18,w48],[w2,w4,w51,w18,w48,w91],[w55,w2,w4,w51,w18,w48],[w92,w2,w4,w1,w93,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelN true s15_T 5 s15_d_5_3 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 63 [2382812062179074227,14793142958519554593,13673786235992281675,814022386915150897,3696130981902988003,11310823405396147]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_4 : List (List Nat) := [[w94,w92,w2,w4,w1,w48],[w92,w88,w4,w1,w24,w48],[w92,w88,w4,w1,w48],[w92,w2,w4,w50,w1,w48],[w92,w2,w4,w1,w48,w89],[w95,w92,w2,w4,w1,w48],[w92,w53,w2,w4,w1,w48],[w96,w2,w4,w1,w58,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_4 : LevelN true s15_T 5 s15_d_5_4 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 29 [2450821420095181056,15204308281713492363,1293]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_5 : List (List Nat) := [[w2,w4,w56,w1,w24,w48],[w2,w4,w56,w1,w48],[w2,w4,w97,w1,w58,w48],[w98,w2,w4,w1,w58,w48],[w2,w4,w27,w50,w58,w48],[w99,w2,w4,w27,w1,w48],[w2,w4,w59,w1,w18,w24],[w2,w4,w27,w1,w75,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_5 : LevelN true s15_T 5 s15_d_5_5 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 59 [12806848657350118843,1931212713195449264,9440119911364113942,2448022138115981825,17304415223593284176,161]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_6 : List (List Nat) := [[w90,w88,w27,w1,w18,w24],[w90,w88,w27,w1,w18,w48],[w57,w2,w4,w1,w18,w48],[w2,w4,w100,w1,w18,w48],[w2,w4,w101,w1,w18,w48],[w2,w4,w102,w1,w18,w48],[w2,w60,w1,w18,w24,w61],[w47,w1,w18,w24,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_6 : LevelN true s15_T 5 s15_d_5_6 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 43 [2248994650568252636,3605976686950244921,4615923588652921014,70260651662967028,41083211532]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_7 : List (List Nat) := [[w2,w60,w1,w18,w103,w48],[w2,w4,w1,w18,w75,w103],[w3,w4,w1,w104,w18,w24],[w3,w4,w1,w104,w18,w48],[w2,w60,w1,w18,w48,w61],[w3,w105,w60,w1,w18,w48],[w3,w2,w60,w50,w18,w48],[w2,w4,w106,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_7 : LevelN true s15_T 5 s15_d_5_7 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 24 [1085561234948591631,12397138992633180336,27878171847954187]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_8 : List (List Nat) := [[w3,w2,w4,w1,w75,w48],[w94,w2,w4,w107,w1,w18],[w2,w4,w50,w1,w18,w61],[w95,w2,w4,w107,w1,w18],[w2,w4,w1,w108,w18,w48],[w109,w2,w4,w1,w18,w48],[w110,w2,w4,w1,w48],[w111,w7,w2,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_8 : LevelN true s15_T 5 s15_d_5_8 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 22 [2357177044610298357,637552966977686925]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_9 : List (List Nat) := [[w46,w7,w2,w1,w48],[w112,w7,w2,w18,w24,w48],[w112,w7,w2,w18,w48],[w2,w60,w4,w113,w48],[w11,w2,w4,w113,w24,w48],[w11,w2,w4,w113,w48],[w114,w2,w60,w4,w18,w48],[w11,w114,w2,w4,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_9 : LevelN true s15_T 5 s15_d_5_9 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 52 [13094424562749723109,13448655416123766997,2309796999618990256,10336185493890575,877443695124752]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_10 : List (List Nat) := [[w11,w114,w2,w4,w18,w48],[w2,w115,w58,w48],[w2,w4,w104,w58,w48],[w2,w60,w4,w80,w18,w24],[w2,w60,w4,w80,w18,w48],[w2,w116,w4,w1,w18,w24],[w20,w2,w4,w1,w117,w48],[w20,w105,w60,w4,w1,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_10 : LevelN true s15_T 5 s15_d_5_10 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 40 [135422453459131920,11606357542585887262,874871493900377610,1658705]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_11 : List (List Nat) := [[w20,w2,w4,w1,w48,w63],[w20,w118,w2,w4,w1,w48],[w20,w2,w60,w4,w50,w48],[w20,w2,w4,w119,w1,w48],[w87,w20,w105,w4,w1,w48],[w94,w20,w105,w4,w1,w48],[w94,w20,w2,w4,w50,w48],[w90,w20,w105,w4,w1,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_11 : LevelN true s15_T 5 s15_d_5_11 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 19 [13884969873385133346,1534674991280]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_12 : List (List Nat) := [[w95,w20,w105,w4,w1,w24],[w90,w20,w105,w4,w1,w48],[w95,w20,w105,w4,w1,w48],[w20,w120,w2,w4,w1,w48],[w20,w2,w4,w121,w1,w48],[w2,w4,w50,w1,w122,w48],[w95,w20,w2,w4,w50,w48],[w95,w123,w2,w4,w1,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_12 : LevelN true s15_T 5 s15_d_5_12 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 11 [111398584290129]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_13 : List (List Nat) := [[w95,w20,w124,w4,w1,w48],[w2,w4,w1,w125,w126,w48],[w2,w60,w4,w58,w126,w48],[w64,w2,w60,w4,w1,w48],[w64,w11,w2,w4,w1,w48],[w2,w4,w50,w58,w126,w48],[w2,w4,w1,w127,w48],[w64,w2,w128,w4,w1,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_13 : LevelN true s15_T 5 s15_d_5_13 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 25 [1175721857551963477,2399549675020549]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_14 : List (List Nat) := [[w64,w2,w4,w50,w1,w48],[w2,w65,w1,w18,w126,w48],[w64,w53,w2,w4,w1,w48],[w2,w4,w1,w18,w66,w24],[w2,w60,w4,w1,w129,w48],[w105,w4,w1,w129,w48],[w2,w128,w4,w1,w129,w48],[w2,w4,w50,w1,w129,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_14 : LevelN true s15_T 5 s15_d_5_14 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 23 [17361876334245425233,5841453185525453044,21]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_15 : List (List Nat) := [[w130,w2,w4,w1,w18,w24],[w2,w131,w4,w1,w18,w48],[w132,w2,w4,w1,w125,w48],[w2,w4,w1,w133,w18,w48],[w47,w18,w58,w24,w67],[w111,w47,w18,w24],[w47,w1,w18,w67,w48],[w46,w47,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_15 : LevelN true s15_T 5 s15_d_5_15 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 90 [5816697066982797348,3246864168304450524,11726172322875166146,11514501294418803641,18176002459747662779,1142824349720949218,18286656279211355693,18288492770689556288,2181783994382809376,1367800821001948]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_16 : List (List Nat) := [[w4,w47,w58,w24,w48],[w4,w47,w58,w48],[w47,w1,w18,w24,w48,w68],[w47,w1,w18,w48,w68],[w53,w2,w4,w125,w24,w48],[w88,w2,w4,w1,w125,w48],[w2,w4,w1,w125,w48,w134],[w135,w2,w4,w1,w125,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_16 : LevelN true s15_T 5 s15_d_5_16 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 86 [3038470639145696017,3151308219382604575,10590964522689028382,13488828628577688234,15891867128888881855,4682297286486264590,15865053181132127163,15517249056081572879,2821569456684]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_17 : List (List Nat) := [[w105,w2,w4,w1,w125,w48],[w2,w4,w50,w125,w48],[w53,w2,w4,w125,w48],[w2,w60,w58,w67,w48],[w53,w2,w60,w18,w67,w48],[w46,w2,w60,w1,w48],[w45,w46,w2,w60,w18,w24],[w2,w60,w58,w24,w48,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_17 : LevelN true s15_T 5 s15_d_5_17 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 68 [3318909566655289266,575091838692623,17631779467226305970,1017534304257576001,10077966281834823104,5494939168139850635,230563061400797455,123]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_18 : List (List Nat) := [[w2,w60,w4,w58,w48,w134],[w105,w2,w60,w4,w58,w48],[w118,w2,w4,w58,w48],[w2,w60,w58,w48,w68],[w53,w2,w60,w18,w24,w68],[w2,w4,w136,w1,w18,w48],[w69,w2,w4,w1,w18,w48],[w2,w137,w4,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_18 : LevelN true s15_T 5 s15_d_5_18 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 75 [14776876409702787249,46636958404124426,18077715719003972138,6605268484396657298,13022897881765592282,11742399403462429472,191434498]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_19 : List (List Nat) := [[w2,w4,w62,w1,w18,w48],[w2,w4,w50,w18,w63],[w2,w60,w50,w18,w48,w68],[w53,w2,w60,w18,w48,w68],[w2,w4,w138,w58,w48],[w2,w4,w1,w139,w18,w48],[w140,w2,w4,w1,w18,w48],[w22,w141,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_19 : LevelN true s15_T 5 s15_d_5_19 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 28 [11683113664170333426,2383564510608728866,4119060155050]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_20 : List (List Nat) := [[w22,w141,w1,w18,w48],[w2,w4,w142,w58,w48],[w2,w4,w50,w58,w67,w48],[w2,w4,w1,w72,w48],[w53,w2,w4,w142,w18,w48],[w2,w4,w142,w72,w48],[w71,w2,w4,w142,w18,w48],[w46,w2,w128,w1,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_20 : LevelN true s15_T 5 s15_d_5_20 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 67 [4320110978008550155,2450621340776926241,9845614677945821706,3035638092078384307,7057180967347286685,3513540893660]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_21 : List (List Nat) := [[w46,w2,w4,w50,w1,w48],[w46,w53,w2,w4,w1,w48],[w143,w46,w2,w4,w1,w48],[w46,w2,w4,w1,w144,w48],[w45,w46,w2,w4,w1,w48],[w46,w2,w4,w145,w1,w48],[w143,w2,w4,w144,w18,w24],[w45,w2,w4,w145,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_21 : LevelN true s15_T 5 s15_d_5_21 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 27 [17848616903870099514,12937465380055609409,68104571084218119]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_22 : List (List Nat) := [[w88,w2,w4,w1,w146,w48],[w105,w2,w4,w1,w146,w48],[w147,w4,w1,w48,w134],[w70,w2,w4,w1,w24,w48],[w2,w4,w50,w58,w48,w134],[w2,w4,w148,w58,w48],[w70,w2,w4,w1,w48],[w2,w4,w50,w58,w48,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_22 : LevelN true s15_T 5 s15_d_5_22 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 62 [17920728193617069683,831782038126548224,2381009027335194801,12778144145376023202,11580356308809486608,42]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_23 : List (List Nat) := [[w2,w4,w149,w58,w48],[w2,w150,w4,w58,w48],[w2,w4,w50,w151,w58,w48],[w152,w2,w4,w50,w58,w48],[w152,w2,w4,w50,w48],[w2,w65,w58,w48],[w99,w105,w2,w4,w1,w48],[w99,w153,w2,w4,w1,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_23 : LevelN true s15_T 5 s15_d_5_23 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 46 [12831353516191288097,16150518276389208232,16190968486302888114,12223509044737]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_24 : List (List Nat) := [[w88,w2,w4,w1,w75,w48],[w105,w2,w4,w1,w75,w48],[w153,w2,w4,w1,w75,w48],[w2,w4,w50,w75,w48],[w94,w2,w74,w1,w18,w48],[w76,w4,w1,w18,w24],[w2,w154,w4,w1,w18,w24],[w2,w65,w1,w18,w24,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_24 : LevelN true s15_T 5 s15_d_5_24 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 15 [2233820646933311775,1152433]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_25 : List (List Nat) := [[w2,w4,w155,w1,w18,w24],[w156,w2,w1,w18,w24],[w157,w2,w4,w18,w24],[w95,w2,w74,w1,w18,w48],[w76,w4,w1,w18,w48],[w2,w154,w4,w1,w18,w48],[w2,w65,w1,w18,w48,w134],[w2,w4,w155,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_25 : LevelN true s15_T 5 s15_d_5_25 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 21 [12818072604991597367,13141238777710858512,0]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_26 : List (List Nat) := [[w120,w2,w1,w18,w48,w68],[w156,w2,w1,w18,w48],[w53,w2,w4,w149,w18,w48],[w2,w4,w149,w72,w48],[w2,w4,w1,w151,w158,w48],[w159,w2,w4,w50,w1,w48],[w157,w2,w4,w18,w48],[w2,w124,w4,w1,w75,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_26 : LevelN true s15_T 5 s15_d_5_26 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 41 [2471125147574448655,3038287253000610042,12324957038660554930,185270363]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_27 : List (List Nat) := [[w160,w2,w4,w1,w75,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_27 : LevelN true s15_T 5 s15_d_5_27 := levelStep_fast (nl := 25) (nx := s15_x_4) (decHints s15_P 3 [1286]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_d_5 : List (List Nat) := ((((s15_d_5_0 ++ (s15_d_5_1 ++ s15_d_5_2)) ++ ((s15_d_5_3 ++ s15_d_5_4) ++ (s15_d_5_5 ++ s15_d_5_6))) ++ ((s15_d_5_7 ++ (s15_d_5_8 ++ s15_d_5_9)) ++ ((s15_d_5_10 ++ s15_d_5_11) ++ (s15_d_5_12 ++ s15_d_5_13)))) ++ (((s15_d_5_14 ++ (s15_d_5_15 ++ s15_d_5_16)) ++ ((s15_d_5_17 ++ s15_d_5_18) ++ (s15_d_5_19 ++ s15_d_5_20))) ++ ((s15_d_5_21 ++ (s15_d_5_22 ++ s15_d_5_23)) ++ ((s15_d_5_24 ++ s15_d_5_25) ++ (s15_d_5_26 ++ s15_d_5_27)))))
set_option maxRecDepth 16384 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_5_0 (LevelN_append s15_l_5_1 s15_l_5_2)) (LevelN_append (LevelN_append s15_l_5_3 s15_l_5_4) (LevelN_append s15_l_5_5 s15_l_5_6))) (LevelN_append (LevelN_append s15_l_5_7 (LevelN_append s15_l_5_8 s15_l_5_9)) (LevelN_append (LevelN_append s15_l_5_10 s15_l_5_11) (LevelN_append s15_l_5_12 s15_l_5_13)))) (LevelN_append (LevelN_append (LevelN_append s15_l_5_14 (LevelN_append s15_l_5_15 s15_l_5_16)) (LevelN_append (LevelN_append s15_l_5_17 s15_l_5_18) (LevelN_append s15_l_5_19 s15_l_5_20))) (LevelN_append (LevelN_append s15_l_5_21 (LevelN_append s15_l_5_22 s15_l_5_23)) (LevelN_append (LevelN_append s15_l_5_24 s15_l_5_25) (LevelN_append s15_l_5_26 s15_l_5_27)))))
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 217 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := [[w161,w2,w4,w1,w18,w48],[w2,w4,w1,w18,w162,w48],[w163,w2,w1,w18,w24],[w0,w2,w51,w18,w24],[w2,w78,w1,w18,w24],[w22,w0,w2,w1,w18,w24,w48],[w22,w0,w2,w1,w18,w48],[w79,w22,w0,w2,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelN true s15_T 6 s15_d_6_0 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 209 [795771686933910018,8238581301090870818,9423033806151004338,12990659702885554427,3194554572813115568,10503591795633841196,4458875143784894905,908795602480798041,16226690511003705612,10655851797810122945,2060318885236816155,1991077136551753945,10203143874448773562,8284608692033222873,3421172160204491791,7884958760658497814,17807029313778145052,1257335644627268721,19012817988]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := [[w2,w4,w1,w18,w48,w164],[w165,w2,w4,w1,w18,w48],[w9,w11,w27,w18,w24],[w9,w4,w51,w18,w24],[w9,w4,w27,w1,w18,w24,w48],[w9,w4,w27,w1,w18,w48],[w79,w9,w4,w27,w1,w18],[w2,w49,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelN true s15_T 6 s15_d_6_1 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 242 [8176034920996427563,3995507616218024817,8541184446009120017,2203756312589886750,11221206224081763099,11221206208873238203,13524793198610463163,12748494051950574513,13916441413575359409,2070050657978683839,13339410385990712802,13509593951217887419,13408801561144189351,2446046732220152747,1982138123344875809,1275807947124383515,2382891912405915950,13334195618319208978,10939183675379223707,4150552712595504252,17964638740935735235,3718882563177562896,17545057673474710457,208]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := [[w2,w27,w1,w18,w30,w24],[w2,w27,w1,w18,w24,w84],[w11,w2,w51,w18,w24],[w83,w11,w2,w27,w18,w24],[w11,w2,w27,w1,w18,w24,w48],[w11,w2,w27,w1,w18,w48],[w79,w11,w2,w27,w1,w18],[w85,w27,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelN true s15_T 6 s15_d_6_2 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 225 [8980118201421249348,14397664719485795452,13911598273470044110,13383466432486683727,4148722984777097787,10432945582014452211,14668259155990678681,2287309407083160188,18203487889201570339,9006279767533124732,2301605417442593823,13485969627775307645,1115898506263513907,13509804344576230265,859198032468294524,13244737392812915836,3750163664208969419,1095663631075611459,17049416429772654925,11221162970318017059,2290943910892935611,4267412155934]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := [[w2,w27,w1,w18,w24,w86],[w43,w2,w51,w18,w24],[w87,w2,w51,w18,w24],[w87,w2,w27,w1,w18,w48],[w2,w4,w1,w18,w54,w24],[w2,w4,w51,w18,w58,w24],[w2,w4,w51,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelN true s15_T 6 s15_d_6_3 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 248 [2374410602429602884,4913906428483090991,13597691903597130721,5450196345121193140,12830538604851631051,16374562554211721524,864955856854334641,18101974770080686095,12258361797550241587,2522286406401243061,1568565717848175903,2457630266418594050,17434017042098430482,2166830796630009890,13351828309656281120,1293115976595939772,1302140630509622242,2451945165679632882,7787043847367213618,12855000608903930443,17442760292237990698,582284002]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := [[w4,w51,w47,w18,w24],[w2,w4,w51,w18,w54,w24],[w2,w4,w51,w18,w24,w48],[w2,w4,w51,w18,w48],[w79,w2,w4,w51,w18],[w26,w2,w4,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelN true s15_T 6 s15_d_6_4 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 164 [5629818486581498850,2387208115767353825,17416740353224089106,2390885546683839234,1306347231601889825,13993265830424613153,10949151310969172534,1319013602683919307,17633495967064006417,1005629566707700273,9286177321158517512,2657409645160750881,16149384764114198846,12899206663395934487,1365816384305]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := [[w26,w2,w4,w18,w48],[w79,w26,w2,w4,w18],[w98,w2,w4,w1,w18,w24],[w92,w2,w4,w1,w18,w24,w93],[w94,w92,w2,w4,w1,w18,w24],[w92,w2,w4,w1,w24,w48],[w92,w2,w4,w1,w48],[w96,w2,w4,w1,w18,w58,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelN true s15_T 6 s15_d_6_5 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 137 [12686641252501819408,17150731713813494531,1964039222329449985,3031260297179431497,7673934762072142336,9302326942630938129,12804264934040870424,3320860551352766257,16249288176547413526,4455147713983530998,12722660144783553501,65214427146]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_6 : List (List Nat) := [[w96,w83,w2,w4,w1,w18,w24],[w96,w2,w4,w1,w18,w48],[w2,w4,w56,w1,w18,w24],[w2,w4,w27,w1,w58,w24,w48],[w2,w4,w27,w1,w58,w48],[w166,w2,w4,w27,w1,w18,w24],[w2,w4,w27,w1,w18,w24,w167],[w2,w4,w27,w1,w18,w93,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_6 : LevelN true s15_T 6 s15_d_6_6 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 182 [2953055720150547250,7358343447357645312,1293361788490984209,1964056595277025628,1286795539603080155,7072382141335322671,1567054694101727928,1154257422724609297,13496743487220748079,13409961618755488529,2426555898416312507,1178800371024331039,16496986134063870208,144408431721995275,176497058321015835,285812896649019]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_7 : List (List Nat) := [[w99,w2,w4,w27,w1,w18,w24],[w2,w4,w27,w1,w18,w75,w24],[w94,w2,w4,w27,w1,w18,w48],[w88,w4,w27,w1,w18,w24,w48],[w90,w2,w27,w1,w18,w24,w48],[w2,w4,w97,w1,w18,w24],[w88,w4,w27,w1,w18,w48],[w90,w2,w27,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_7 : LevelN true s15_T 6 s15_d_6_7 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 169 [4540265806432416177,17366034026654798256,2256024147887592692,1259459560000916977,12329588128493215627,17383748446262221489,4689395184737812224,9538338897015579,13191467060267747426,1247797994015127736,16223083722091573585,6302595335821838323,8590391400611247915,17455806519713696682,12686367531358752512,14824008134490036]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_8 : List (List Nat) := [[w2,w4,w97,w1,w18,w48],[w98,w2,w4,w1,w18,w48],[w2,w4,w27,w50,w1,w18,w48],[w2,w4,w27,w1,w18,w48,w89],[w95,w2,w4,w27,w1,w18,w48],[w53,w2,w4,w27,w1,w18,w48],[w2,w4,w168,w1,w18,w48],[w2,w60,w1,w18,w169,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_8 : LevelN true s15_T 6 s15_d_6_8 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 199 [3536270680648807905,9815707615351757659,8190691006734922006,1923566117272430387,1006749341127226129,4260974730697208819,1779131099688828749,43908443795238771,18068196682372285425,12646050833212956660,818557342281959217,2315044338222714635,2531043147486734119,2356057851468391970,12763776535126651403,5389028166834682647,12428717241806898348,12442488319084920078,1036639]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_9 : List (List Nat) := [[w94,w2,w4,w1,w18,w169,w24],[w2,w4,w1,w18,w24,w61],[w2,w60,w1,w18,w24,w103],[w83,w2,w4,w1,w18,w24,w103],[w94,w2,w4,w1,w18,w103],[w2,w4,w1,w18,w103,w48],[w83,w3,w4,w8,w18,w24],[w3,w4,w1,w8,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_9 : LevelN true s15_T 6 s15_d_6_9 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 166 [6076294139550695938,1446837667444233236,876827755505789619,3694245948682727823,3688887741385224591,10598645247992935387,12362819898012516281,11147411815084530581,4229724697754010368,12363886770268099923,12732153058538568495,3903273610398146592,3126503878384417587,4474239690843689361,90061403701431]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_10 : List (List Nat) := [[w3,w4,w1,w8,w18,w48],[w79,w3,w4,w1,w8,w18],[w9,w3,w60,w18,w24],[w3,w47,w1,w18,w24],[w83,w3,w2,w60,w18,w24],[w3,w2,w60,w1,w18,w24,w48],[w3,w2,w60,w1,w18,w48],[w79,w3,w2,w60,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_10 : LevelN true s15_T 6 s15_d_6_10 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 230 [1256909675199930897,6850428161150225173,11031886218988179730,868102444374115348,1012343209425160683,14487113294518169532,16199399347188333984,10655969415353943104,13848534824795672332,13372229326785334160,13020814245595226076,15100477933585154004,12428717451790875423,13948034024795475726,8591121184289692352,13811603286183180043,796023380692635835,8313376270713793789,5258738444024199027,5279471740858348555,10682891924010999055,189774384663582]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_11 : List (List Nat) := [[w3,w2,w4,w1,w18,w24,w167],[w3,w2,w4,w1,w18,w75,w24],[w94,w3,w2,w4,w1,w18,w48],[w2,w4,w107,w1,w18,w24],[w3,w105,w4,w1,w18,w24,w48],[w2,w4,w1,w18,w48,w61],[w2,w4,w107,w1,w18,w48],[w3,w105,w4,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_11 : LevelN true s15_T 6 s15_d_6_11 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 147 [10392334037435978674,1239603772064543729,1464607848554401707,7329723318817403668,12878803289335104358,12877292353435049050,13545333930084248402,13154745178832450412,8206991284816060458,12913658936021954929,12889631108583764144,6868442628379579066,1360048579]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_12 : List (List Nat) := [[w3,w2,w4,w50,w1,w18,w48],[w95,w3,w2,w4,w1,w18,w48],[w2,w170,w4,w1,w18,w48],[w2,w4,w1,w40,w24,w48],[w2,w4,w1,w40,w48],[w2,w4,w1,w18,w171,w48],[w110,w2,w4,w1,w18,w24],[w7,w2,w1,w10,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_12 : LevelN true s15_T 6 s15_d_6_12 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 196 [5862394729536412658,3622567604879920907,2310922173024517969,7072747222144721169,1329171200548678162,2194345272268716209,9300357249996881988,3320860917390149704,12686922801682977255,9331766364586265508,144707019583549713,1613471822591910166,12826291906494432788,12327549643910439953,15328365320586137903,8]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_13 : List (List Nat) := [[w7,w2,w1,w10,w18,w48],[w79,w7,w2,w1,w10,w18],[w111,w7,w2,w18,w24],[w7,w2,w1,w18,w67,w48],[w46,w7,w2,w1,w18,w24],[w7,w2,w1,w18,w24,w48,w68],[w2,w4,w1,w18,w48,w172],[w2,w173,w4,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_13 : LevelN true s15_T 6 s15_d_6_13 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 181 [1104920550418358839,12902585302787780787,2635864554676765872,1986948990164742036,10204516681721752027,13317630200976095449,10201155755513027489,15222412519801937805,3204155166478831096,10019114490498274743,4847385628238198927,3667085799877527367,6193646717758611700,12988626785923724508,12754759406406984007,13195009582305348378,9825594763745832565,25633633812815382]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_14 : List (List Nat) := [[w7,w2,w1,w18,w48,w68],[w9,w21,w1,w18,w24],[w21,w1,w8,w18,w24],[w2,w21,w1,w18,w24,w48],[w2,w21,w1,w18,w48],[w79,w2,w21,w1,w18],[w174,w2,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_14 : LevelN true s15_T 6 s15_d_6_14 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 195 [5830111321105413943,2016478695941257893,1986572832841711043,3149672809814895538,5630269063961451339,5475334516654062523,11221205959704830507,6423630969314460642,16292670722402300505,2644516165440925945,17678615720595160075,7785376588418430320,2543184359879569650,2356069761481225999,1986572805363196427,3581244741076227042,6132567559606821403,8979658453355222978,2082619938]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_15 : List (List Nat) := [[w174,w2,w1,w18,w48],[w79,w174,w2,w1,w18],[w2,w60,w4,w18,w113,w24],[w11,w2,w4,w18,w113,w24],[w2,w4,w1,w113,w24,w48],[w2,w4,w1,w113,w48],[w2,w4,w1,w18,w24,w175],[w2,w4,w1,w18,w176,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_15 : LevelN true s15_T 6 s15_d_6_15 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 244 [14003875277234971111,2865833454308457559,2355957790217997067,10512138510132175908,868106353810852220,13826000441955061275,4896254050762219473,17561240543626854434,2457587711049759840,436674325120284175,2683909611339121168,2500263388934982539,1234357181884170888,4549006507040395557,13022357002409521332,7000385100206093496,6161525414587736242,153715306291794002,10955047130680666882,12853880439269651241,441963431059399266]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_16 : List (List Nat) := [[w177,w2,w4,w18,w24],[w23,w2,w115,w18,w24],[w177,w4,w1,w18,w24],[w23,w2,w60,w4,w18,w48],[w11,w23,w2,w4,w18,w24,w48],[w11,w23,w2,w4,w18,w48],[w79,w11,w23,w2,w4,w18],[w114,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_16 : LevelN true s15_T 6 s15_d_6_16 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 209 [16257627116668658176,135390633607059713,905223594107208987,1193665274054756620,3390901929971806,16185300142010728721,16148284379030075665,2459284602573816763,1841728311705543203,13308741695267979810,4548641392626546868,14054327208454589190,17730604620051057462,819927569650355040,12826286927961453792,12970666651758305841,7329723318817407409,6566921099074175590,2]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_17 : List (List Nat) := [[w2,w4,w1,w18,w48,w175],[w114,w2,w4,w1,w18,w48],[w9,w2,w115,w18,w24],[w2,w115,w18,w58,w24],[w83,w2,w115,w18,w24],[w2,w115,w1,w18,w24,w48],[w2,w115,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_17 : LevelN true s15_T 6 s15_d_6_17 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 191 [2453066753808274149,2824730107248247298,16510874093703508480,8480192717625585,3319366098792562177,2166231506129654240,7926864613008925051,12961744587763810305,8871546231266869732,339933940054819553,76579891554816272,72065596643541473,1231503669430583694,1290032902406004992,337852435717681408,64]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_18 : List (List Nat) := [[w79,w2,w115,w1,w18],[w178,w2,w1,w18,w24,w48],[w178,w2,w1,w18,w48],[w79,w178,w2,w1,w18],[w2,w4,w8,w58,w48],[w179,w2,w4,w1,w18,w24],[w180,w2,w4,w1,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_18 : LevelN true s15_T 6 s15_d_6_18 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 158 [73152792983650784,3674956951286047006,2166250117078397360,16257998151244323296,4514461601380913,2162538165469163579,12817559007893783009,721105071776993296,2163522232342415167,12804879575041859334,459387915543502913,1227371672455186432,1503408161040]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_19 : List (List Nat) := [[w180,w2,w4,w1,w48],[w181,w2,w4,w1,w18,w48],[w2,w4,w1,w104,w18,w24],[w2,w4,w1,w104,w18,w48],[w179,w2,w4,w1,w18,w48],[w2,w60,w4,w18,w182,w24],[w2,w4,w1,w18,w24,w183],[w184,w2,w4,w1,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_19 : LevelN true s15_T 6 s15_d_6_19 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 226 [576775225000137057,12249970073702111249,8656059474759502364,459384755922698288,10439084314566483984,4468050334460285470,1731183361789394945,3978681858749783824,7354378287580185090,8302124302808287240,13552422123458273282,9599952188350417,1962177803466379196,5833585388161874715,4734585107750343936,360335378084126747,5849614414881228894,8446354339266897]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_20 : List (List Nat) := [[w2,w4,w1,w18,w185,w48],[w9,w4,w47,w18,w24],[w9,w2,w60,w4,w18,w24,w48],[w9,w2,w60,w4,w18,w48],[w79,w9,w2,w60,w4,w18],[w2,w4,w1,w80,w18,w24],[w2,w4,w1,w18,w48,w183],[w2,w4,w1,w80,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_20 : LevelN true s15_T 6 s15_d_6_20 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 228 [47858651356102741,7196860738462287880,13482400399895823030,16222453706985185819,1234515351080475433,13940312250433736994,3472462375877847216,1880358029534187760,3391983184383002,364595902029910266,2387194839467491842,5832636509718125458,531231607358642463,9835973601610383796,3337267930913421408,144711138200428833,6854005091821297502,7124729978003092408,2063296137307]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_21 : List (List Nat) := [[w2,w4,w1,w186,w24,w48],[w2,w4,w1,w186,w48],[w2,w4,w1,w18,w187,w48],[w28,w2,w4,w58,w24,w48],[w28,w2,w4,w58,w48],[w2,w4,w1,w18,w48,w188],[w2,w189,w4,w1,w18,w48],[w2,w4,w1,w18,w33,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_21 : LevelN true s15_T 6 s15_d_6_21 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 222 [7360203138099384934,1333778147217343714,12839223851579675182,2433265157042938032,2456731953607873121,2306532545048641816,7061681762629462056,153124634135765526,16189894203403145394,6706153492356005909,12961641469117014290,53497485835939840,2381057537643569410,8205841169882554402,6998596531246252811,2382598864259023494,9312574750]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_22 : List (List Nat) := [[w190,w2,w60,w4,w1,w18,w24],[w2,w4,w1,w18,w33,w24,w84],[w190,w11,w2,w4,w1,w18,w24],[w2,w4,w119,w1,w18,w33,w24],[w2,w4,w1,w191,w48],[w2,w60,w4,w1,w18,w24,w192],[w20,w2,w4,w1,w18,w24,w117],[w20,w2,w60,w4,w1,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_22 : LevelN true s15_T 6 s15_d_6_22 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 78 [267139558136286452,2387475335474315953,16214647933059997210,5845111969155808769,10311880929118016532,13104833854483465499,12635608]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_23 : List (List Nat) := [[w20,w2,w60,w4,w1,w48],[w20,w2,w4,w119,w1,w18,w24],[w87,w20,w2,w4,w1,w48],[w94,w20,w2,w4,w1,w48],[w20,w105,w4,w1,w24,w48],[w20,w2,w128,w4,w1,w24,w48],[w90,w20,w2,w4,w1,w24,w48],[w20,w2,w4,w50,w1,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_23 : LevelN true s15_T 6 s15_d_6_23 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 162 [870614549195500716,13050817445474910222,940076878455161168,10808037332987223435,2358918486526987787,1248432855094719121,13310064277009061205,15735389461648893288,5787143183565445309,821165692458751249,14266101078335772171,17705239997690077451,1289707029101852117,5850700981450660659,7373993500903158717,12972213]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_24 : List (List Nat) := [[w95,w20,w2,w4,w1,w24,w48],[w20,w88,w4,w1,w48],[w20,w105,w4,w1,w48],[w20,w2,w128,w4,w1,w48],[w90,w20,w2,w4,w1,w48],[w20,w2,w4,w50,w1,w48],[w95,w20,w2,w4,w1,w48],[w2,w4,w1,w18,w125,w24,w126]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_24 : LevelN true s15_T 6 s15_d_6_24 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 186 [1540616309656211712,5842595132537393494,13310588474277040510,852012694202605749,13093581015377218315,12255725443072361456,15617874059131442611,15933325896609476797,1287276684732388747,17343570903599241393,17359322485375273875,795745753041198568,5908724157257846549,17923720401849987409,802470730501393352,1294209869780421109,2521409654367801521,2519833308527865355,5571922038283]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_25 : List (List Nat) := [[w2,w60,w4,w18,w58,w24,w126],[w2,w60,w4,w1,w18,w126,w48],[w64,w2,w60,w4,w1,w18,w24],[w2,w4,w1,w18,w30,w24,w126],[w83,w11,w2,w4,w18,w24,w126],[w11,w2,w4,w1,w18,w126,w48],[w64,w11,w2,w4,w1,w18,w24],[w2,w4,w1,w58,w126,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_25 : LevelN true s15_T 6 s15_d_6_25 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 89 [17658627551837266113,14565537762714394886,1441772302016190202,360573509565748981,4621908492217663563,3391406096384066159,1153888241830664707,6644692430341]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_26 : List (List Nat) := [[w2,w4,w1,w18,w127,w24],[w2,w4,w193,w1,w18,w48],[w88,w4,w1,w18,w126,w48],[w2,w128,w4,w1,w18,w126,w48],[w2,w4,w50,w1,w18,w126,w48],[w53,w2,w4,w1,w18,w126,w48],[w64,w2,w4,w1,w48],[w2,w4,w194,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_26 : LevelN true s15_T 6 s15_d_6_26 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 184 [12978051078855594273,2496104778256753185,2824338751902351912,2765819571538633906,2167728221666521643,1230913360749049269,602103518284838325,5568407209440663058,4565248561574485788,1225264840152539547,13938392449125060886,17422943380477585137,6134606977989061446,795771686818575141,147223510435128866,523]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_27 : List (List Nat) := [[w2,w60,w4,w1,w18,w129,w24],[w2,w4,w1,w129,w48],[w2,w131,w4,w1,w18,w24],[w132,w4,w47,w1,w18,w24],[w132,w2,w4,w1,w18,w125,w24],[w132,w2,w60,w4,w1,w18,w48],[w195,w2,w4,w1,w18,w24],[w132,w39,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_27 : LevelN true s15_T 6 s15_d_6_27 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 195 [6265073616652203089,5874128026510381396,12731875636162941227,12361072526933668536,13564561370120924043,9521883212168608432,10499102058772339010,9663866766299768059,17499618602666567714,5671174959352025705,2459266804769231842,13346972902395877505,17483175124771460087,12751954565143833686,2306528768229028932,3148283011913888182,1493687320151081230,1148990]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_28 : List (List Nat) := [[w132,w105,w4,w1,w18,w48],[w132,w2,w128,w4,w1,w18,w48],[w132,w2,w4,w50,w1,w18,w48],[w196,w2,w4,w1,w18,w24],[w47,w1,w10,w18,w24],[w47,w1,w18,w29,w24],[w47,w1,w18,w24,w67],[w196,w4,w47,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_28 : LevelN true s15_T 6 s15_d_6_28 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 179 [7932139746362507565,6582563986092396725,9273057714242661622,2306493583823356994,13487754364237996310,2445397129818848178,13383376667240842270,16222581334699133883,13545773229222113423,17573402330504610495,2598430938903088939,16941449029332691742,2841528080395203599,13988891767282330558,4942417690400342269,16951829046726256372,2454780728888606244,142289801746]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_29 : List (List Nat) := [[w4,w47,w18,w58,w24],[w83,w4,w47,w18,w24],[w4,w47,w1,w18,w24,w48],[w4,w47,w1,w18,w48],[w79,w4,w47,w1,w18],[w197,w4,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_29 : LevelN true s15_T 6 s15_d_6_29 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 193 [12064997347583306209,4544464218572591739,11397409655472850175,2167325014228079137,2819554774958085090,8425011108828575855,17375416369525363316,2657442922560611059,9083188100546920391,17411241482280576887,2612724000099471876,16439336206732239940,1306572899270018066,8585432720377991714,4765419313881684802,11042]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_30 : List (List Nat) := [[w197,w4,w1,w18,w48],[w79,w197,w4,w1,w18],[w2,w4,w1,w125,w24,w48],[w2,w4,w1,w125,w48],[w2,w4,w1,w18,w24,w63],[w2,w4,w1,w18,w117,w48],[w198,w2,w1,w18,w24],[w2,w60,w18,w58,w24,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_30 : LevelN true s15_T 6 s15_d_6_30 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 237 [3122449561345008103,803302265160684213,2603276345482981899,10511997771570078766,17325107325137995157,16090840730695049939,9549962735093557472,13237622102764190402,6698206668495223639,2786644652808677234,10962456902442854095,2318827915577860497,3138863234086501040,11597367193192899153,4765484771489753128,4614302484088186432,4292978683365008564,2483439271248378848,5694713905321447451,11736383858872397825]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_31 : List (List Nat) := [[w111,w2,w60,w18,w24],[w2,w60,w1,w18,w67,w48],[w46,w2,w60,w1,w18,w24],[w2,w60,w4,w58,w24,w48],[w2,w60,w4,w58,w48],[w118,w2,w4,w1,w18,w24],[w2,w60,w1,w18,w24,w48,w68],[w53,w2,w60,w4,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_31 : LevelN true s15_T 6 s15_d_6_31 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 266 [2657188651871552224,4292978409090264754,15852674759438246368,2355577118582277874,2315219073240268830,14391107159963954176,1100172934426928374,17644010731228090114,17848965185768735894,4760063953214321440,17294034434238922529,6566285640638401330,12425160935355752448,11647060702369162208,12734503038528565327,15488073431446653856,3072050511802375947,12294733119978507514,6577808049548431134,9694105950663154459,2716359038622393959,17527006288505939746,2320615089449443088,13182787809001398050,702970]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_32 : List (List Nat) := [[w88,w2,w60,w4,w1,w18,w48],[w2,w60,w4,w1,w18,w48,w134],[w135,w2,w60,w4,w1,w18,w48],[w105,w2,w60,w4,w1,w18,w48],[w2,w4,w1,w18,w48,w63],[w118,w2,w4,w1,w18,w48],[w2,w60,w1,w18,w48,w68],[w2,w60,w4,w50,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_32 : LevelN true s15_T 6 s15_d_6_32 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 203 [777477231115963890,17487771007762238289,8028927410648981881,11580766322813237805,14551705529992959730,3887364781248048161,12745041371591408943,18064688453860282716,3075994407047705140,2306457042171270478,13357495223144580711,11941522404531353461,16769003545243271650,12017674699257458865,7801640210021392251,8236921519880236032,10350671288216105511,14962350092510710572,17447563033628582438,11599600440734337956,2269730]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_33 : List (List Nat) := [[w53,w2,w60,w4,w18,w48],[w199,w2,w4,w1,w18,w48],[w2,w4,w1,w200,w18,w48],[w201,w2,w4,w1,w18,w48],[w2,w4,w1,w18,w24,w52],[w2,w4,w1,w18,w84,w48],[w11,w2,w4,w58,w48],[w2,w4,w1,w138,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_33 : LevelN true s15_T 6 s15_d_6_33 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 251 [724809295357192378,11473940405582209506,5767498114334898856,12682250902168436752,813803944873584132,6043860502711151371,8409546179254202705,470734875811590771,16149910953328186654,13020410857932502722,7064847795487540,3317660751111500912,49741708265522183,9225624130915786833,28998648699817728,3314931214236139584,853980649860653196,11808471256062275646,1964010968233078814,9826854778805092788,32218965894]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_34 : List (List Nat) := [[w11,w2,w4,w50,w18,w24,w48],[w2,w4,w1,w18,w48,w52],[w2,w4,w1,w138,w18,w48],[w11,w2,w4,w1,w18,w48,w134],[w11,w105,w2,w4,w1,w18,w48],[w11,w2,w4,w50,w18,w48],[w2,w4,w1,w202,w24,w48],[w2,w4,w1,w202,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_34 : LevelN true s15_T 6 s15_d_6_34 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 179 [12733808047557397419,12684144152530735440,12947884848100651018,3346749615315963395,6917630019329065474,337975370293577352,337817324265341551,4272591281077320940,3594071188353821515,14003166820719195315,7357504254219790513,15168836202509534434,13428227357016732582,3950406989808972232,2768911252496556829,34941217322]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_35 : List (List Nat) := [[w203,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w204,w48],[w22,w85,w1,w18,w24],[w22,w2,w1,w18,w24,w86],[w87,w22,w2,w1,w18,w48],[w90,w22,w2,w1,w18,w24,w48],[w2,w4,w1,w18,w48,w205],[w2,w4,w206,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_35 : LevelN true s15_T 6 s15_d_6_35 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 210 [7072382468791636249,9260053019166419754,11700958934662754738,1987814383534744102,13410490111042329563,15824727277747968929,5446175484796704697,16074769802585674937,4449926826532778320,12908739231531262788,13218969805324829745,4614140928287471409,11753028394398260720,11777039681229207731,6563175457252975146,4205141638948468619,7530729317278562907,31631906]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_36 : List (List Nat) := [[w90,w22,w2,w1,w18,w48],[w207,w2,w4,w1,w18,w24,w93],[w94,w207,w2,w4,w1,w18,w24],[w208,w2,w4,w1,w18,w24],[w208,w39,w4,w1,w18,w24],[w209,w2,w4,w1,w18,w24,w86],[w210,w2,w4,w1,w18,w24,w86],[w2,w4,w142,w18,w58,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_36 : LevelN true s15_T 6 s15_d_6_36 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 118 [8302105318292682663,12157672096951389091,4918353143563035466,1252563805194111147,1085802414576677142,16234256522005300251,1454963678482903283,12833765333954066859,2765685180361457665,68232518684704]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_37 : List (List Nat) := [[w2,w4,w1,w58,w67,w48],[w2,w4,w1,w18,w211,w24],[w2,w4,w1,w18,w72,w24],[w2,w4,w142,w1,w18,w48],[w2,w4,w142,w18,w72,w24],[w2,w4,w142,w18,w48],[w111,w2,w4,w18,w48],[w2,w128,w1,w18,w67,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_37 : LevelN true s15_T 6 s15_d_6_37 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 295 [11604387214528547533,18217061375931323632,9430763023740625129,11885440975759649384,434080387582937152,9797656305901315622,12978048846530711954,2494257942260163105,2671340637865374365,3639052034762125762,7359453510634709579,11313862473056367218,13957367660268169906,121848678781665713,17482167386928980507,14000340263862543097,11352320794484746417,3797180114426112907,3431634215990768459,12691758167192935837,12683185519382760192,7795928524464041987,12731873718036893603,11791448164504613043,4427646144597458947,18065547084616673847,1953772554]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_38 : List (List Nat) := [[w2,w4,w50,w1,w18,w67,w48],[w53,w2,w4,w1,w18,w67,w48],[w46,w2,w4,w1,w48],[w143,w46,w2,w4,w1,w18,w24],[w46,w2,w4,w1,w144,w18,w24],[w45,w46,w2,w4,w1,w18,w24],[w46,w2,w4,w145,w1,w18,w24],[w2,w4,w119,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_38 : LevelN true s15_T 6 s15_d_6_38 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 146 [12948683433908929058,17633334719264135930,6393448986482372790,3096140304047873052,4410783043425338287,10040204393790879293,8871118934902606620,15207239456105640527,17300572173318974515,17487232102428696322,17604816354603442461,2157242862554493498,3539250984121069617,8873519518426926578,3072125816042196367,275048441442]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_39 : List (List Nat) := [[w2,w4,w1,w146,w48],[w87,w88,w2,w4,w1,w18,w48],[w87,w105,w2,w4,w1,w18,w48],[w87,w153,w2,w1,w18,w48],[w147,w2,w4,w1,w48],[w2,w4,w1,w58,w24,w48,w134],[w105,w2,w4,w1,w58,w24,w48],[w2,w4,w1,w58,w24,w48,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_39 : LevelN true s15_T 6 s15_d_6_39 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 170 [16380519464459268983,8299700148333402865,8812318172557554542,3556424311061755766,3103388520381806679,4009874991938475343,2463486000781292343,5643010554999823223,1532053888912352848,17388697228714005899,11578948193340183847,6125546451364264587,459491535386454786,8863703103639474353]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_40 : List (List Nat) := [[w153,w2,w4,w1,w58,w24,w48],[w2,w4,w50,w58,w24,w48],[w2,w4,w1,w58,w48,w134],[w105,w2,w4,w1,w58,w48],[w2,w4,w1,w58,w48,w68],[w153,w2,w4,w1,w58,w48],[w2,w4,w50,w1,w58,w48],[w2,w4,w50,w58,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_40 : LevelN true s15_T 6 s15_d_6_40 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 253 [7998977031432200224,2306418014882496691,1236221266026659330,14776768587852812465,1161990212637052689,12686676038798496464,2306125728150527504,799971533472661521,12758901837081219249,12159173270210719925,14793949428688400651,1287973600518384858,2308091348140032524,11721973389047013536,16861667297145442304,6565875324335939825,2308974427468014394,4471159774313980586,11582782200306860034,12731676907334105842,11721264140869395696,18379717139007252992,568241366499869]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_41 : List (List Nat) := [[w95,w2,w4,w1,w58,w48],[w53,w2,w4,w58,w48],[w2,w4,w1,w158,w58,w48],[w212,w2,w4,w1,w18,w24],[w105,w2,w4,w1,w18,w93,w48],[w153,w2,w4,w1,w18,w93,w48],[w2,w4,w50,w18,w93,w48],[w99,w2,w4,w1,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_41 : LevelN true s15_T 6 s15_d_6_41 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 197 [9233734015530349074,2440986182944497664,432664283682181856,801079848336360960,1202659975187521566,3459584792629104907,2163082445334041808,12805002751113313794,2459283567824339521,1778740481275090977,12731875955691955714,9572741947270586,2688127474023409074,17345088424071168046,17346371193324309251,155848809922953866,15106]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_42 : List (List Nat) := [[w2,w4,w1,w75,w48],[w94,w88,w2,w4,w1,w18,w48],[w94,w105,w2,w4,w1,w18,w48],[w94,w153,w2,w4,w1,w18,w48],[w94,w2,w4,w50,w18,w48],[w94,w53,w2,w4,w18,w48],[w2,w74,w1,w18,w24,w48],[w213,w2,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_42 : LevelN true s15_T 6 s15_d_6_42 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 164 [16164228626185670475,5430791049782733553,5694239191248882603,12317380603317464583,145901158825844497,9151884771347995567,6559534811766121908,3197374326131140431,16166515311835653344,6004706071880076067,800288020356487477,1123001053528240907,12996954990111830929,5814346772971330369,6175940645177608971,95769685]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_43 : List (List Nat) := [[w88,w4,w1,w18,w24,w134],[w90,w88,w2,w4,w1,w18,w24],[w95,w88,w2,w4,w1,w18,w24],[w2,w128,w4,w1,w18,w24,w134],[w2,w4,w50,w1,w18,w24,w134],[w53,w2,w4,w1,w18,w24,w134],[w135,w105,w4,w1,w18,w24],[w135,w2,w128,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_43 : LevelN true s15_T 6 s15_d_6_43 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 47 [12802424367742259541,4574324137045335569,1953652603117632177,13987601446423148821,2048598321511128853,1]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_44 : List (List Nat) := [[w135,w2,w4,w50,w1,w18,w24],[w90,w105,w2,w4,w1,w18,w24],[w105,w2,w4,w1,w18,w24,w89],[w95,w105,w2,w4,w1,w18,w24],[w2,w128,w1,w18,w24,w68],[w53,w2,w4,w1,w18,w24,w68],[w2,w4,w149,w18,w24,w48],[w112,w2,w4,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_44 : LevelN true s15_T 6 s15_d_6_44 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 96 [8877515232769745375,14702379149798273039,12625690995111874143,5439065989453148988,10064182565984189343,1959685007936762290,11388112393882968499,13330860162279009267,7654469293579418,62119995]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_45 : List (List Nat) := [[w214,w4,w1,w18,w24,w48],[w141,w4,w1,w18,w24,w48],[w90,w153,w2,w1,w18,w24],[w153,w2,w4,w1,w18,w24,w89],[w2,w4,w50,w18,w24,w89],[w95,w53,w2,w4,w18,w24],[w2,w215,w1,w18,w24,w48],[w2,w65,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_45 : LevelN true s15_T 6 s15_d_6_45 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 178 [13423852201774577633,12752700877542411172,17823375124583226036,12732155650715889693,13067558895861042000,8631979309803001170,11779011663365093175,2314850530770332491,17302829907337944560,12730319357828325917,10504928369249553157,1959544139157799771,795860992927316448,8600633388015757808,10233779244269569904,390846218331]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_46 : List (List Nat) := [[w2,w74,w1,w18,w48],[w213,w2,w1,w18,w48],[w216,w2,w4,w1,w18,w48],[w88,w4,w1,w18,w48,w134],[w90,w88,w2,w4,w1,w18,w48],[w95,w88,w2,w4,w1,w18,w48],[w2,w128,w4,w1,w18,w48,w134],[w2,w4,w50,w1,w18,w48,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_46 : LevelN true s15_T 6 s15_d_6_46 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 160 [5959758420404384565,808051735609955765,3869555437631550316,12731872618525078380,18335054634355126453,6581214074733901058,813756301075763893,2316333498157980427,2765808315767661349,12835834030458216736,12616184635264971296,5842594832859182525,17549250964401232917,16116959413006994211,11496382576607936289,19978909286863569]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_47 : List (List Nat) := [[w53,w2,w4,w1,w18,w48,w134],[w2,w4,w148,w1,w18,w48],[w2,w4,w217,w1,w18,w48],[w135,w105,w4,w1,w18,w48],[w135,w2,w128,w4,w1,w18,w48],[w135,w2,w4,w50,w1,w18,w48],[w218,w2,w4,w1,w18,w48],[w90,w105,w2,w4,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_47 : LevelN true s15_T 6 s15_d_6_47 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 145 [807021696638902044,2482364181106469695,12855000273896481355,135859102230323234,7070847296389599781,801677182410731698,14821085454984225291,1203919141494502065,6647087778790054993,171742767609880753,12831073488620380704,6121150054684893732,4097884009256375]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_48 : List (List Nat) := [[w105,w2,w4,w1,w18,w48,w89],[w95,w105,w2,w4,w1,w18,w48],[w120,w2,w4,w1,w18,w48],[w2,w128,w1,w18,w48,w68],[w2,w4,w50,w1,w18,w48,w68],[w53,w2,w4,w1,w18,w48,w68],[w2,w4,w149,w1,w18,w48],[w2,w4,w149,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_48 : LevelN true s15_T 6 s15_d_6_48 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 180 [13307955527026602160,167216494054390512,11674005480315167346,9128646598232956795,12644055755119698466,13455248470347314046,8014004950968677178,3580145283422464574,17364466991208117159,10055175336966296087,18001558559983280178,16113072435706077703,18082703650082401297,10027460018383833890,10064291301056814475,3797461600505115164,12870616074074006347,573550378]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_49 : List (List Nat) := [[w112,w2,w4,w18,w48],[w214,w4,w1,w18,w48],[w141,w4,w1,w18,w48],[w2,w4,w121,w1,w18,w48],[w90,w153,w2,w1,w18,w48],[w2,w150,w4,w1,w18,w48],[w153,w2,w4,w1,w18,w48,w89],[w95,w153,w2,w4,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_49 : LevelN true s15_T 6 s15_d_6_49 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 209 [16783199695470768,14054391949167362107,795794677792766518,4195729894978292539,2166766887190396986,1894789148651360743,13045616914950762740,8265560325337822544,5407428195924102958,2685565169736289035,2482089236660466257,3072020792341604902,8607841098170253986,13219390598186743603,1047969070172514485,172863019735450162,1004948595350971250,5413989904395919221,6272794079067]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_50 : List (List Nat) := [[w2,w4,w50,w1,w151,w18,w48],[w219,w2,w4,w50,w1,w18,w48],[w95,w2,w4,w50,w18,w48],[w2,w4,w50,w1,w158,w48],[w2,w4,w50,w18,w48,w89],[w95,w2,w124,w4,w1,w18,w48],[w95,w160,w2,w4,w1,w18,w48],[w95,w2,w4,w1,w75,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_50 : LevelN true s15_T 6 s15_d_6_50 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 122 [16090652221370135842,12829360410858625329,17705253725485031972,6355105886950793762,9652761345962162,10608098071617030,13021519187295645872,2308181925375772084,2380698582773134670,2846029430005112306,8426275250994164191,144117387110647298,0]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_51 : List (List Nat) := [[w95,w53,w2,w4,w18,w48],[w2,w215,w1,w18,w48],[w2,w65,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_51 : LevelN true s15_T 6 s15_d_6_51 := levelStep_fast (nl := 217) (nx := s15_x_5) (decHints s15_P 99 [6582905903640435627,792734324600021504,12732715050578524723,30581475799774640,410851914351813435,4499624046822949808,6560349630461837323,16645433624525659915,4272528591342798264,274956573440]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_d_6 : List (List Nat) := (((((s15_d_6_0 ++ (s15_d_6_1 ++ s15_d_6_2)) ++ (s15_d_6_3 ++ (s15_d_6_4 ++ s15_d_6_5))) ++ ((s15_d_6_6 ++ (s15_d_6_7 ++ s15_d_6_8)) ++ ((s15_d_6_9 ++ s15_d_6_10) ++ (s15_d_6_11 ++ s15_d_6_12)))) ++ (((s15_d_6_13 ++ (s15_d_6_14 ++ s15_d_6_15)) ++ (s15_d_6_16 ++ (s15_d_6_17 ++ s15_d_6_18))) ++ ((s15_d_6_19 ++ (s15_d_6_20 ++ s15_d_6_21)) ++ ((s15_d_6_22 ++ s15_d_6_23) ++ (s15_d_6_24 ++ s15_d_6_25))))) ++ ((((s15_d_6_26 ++ (s15_d_6_27 ++ s15_d_6_28)) ++ (s15_d_6_29 ++ (s15_d_6_30 ++ s15_d_6_31))) ++ ((s15_d_6_32 ++ (s15_d_6_33 ++ s15_d_6_34)) ++ ((s15_d_6_35 ++ s15_d_6_36) ++ (s15_d_6_37 ++ s15_d_6_38)))) ++ (((s15_d_6_39 ++ (s15_d_6_40 ++ s15_d_6_41)) ++ (s15_d_6_42 ++ (s15_d_6_43 ++ s15_d_6_44))) ++ ((s15_d_6_45 ++ (s15_d_6_46 ++ s15_d_6_47)) ++ ((s15_d_6_48 ++ s15_d_6_49) ++ (s15_d_6_50 ++ s15_d_6_51))))))
set_option maxRecDepth 16384 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_0 (LevelN_append s15_l_6_1 s15_l_6_2)) (LevelN_append s15_l_6_3 (LevelN_append s15_l_6_4 s15_l_6_5))) (LevelN_append (LevelN_append s15_l_6_6 (LevelN_append s15_l_6_7 s15_l_6_8)) (LevelN_append (LevelN_append s15_l_6_9 s15_l_6_10) (LevelN_append s15_l_6_11 s15_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_13 (LevelN_append s15_l_6_14 s15_l_6_15)) (LevelN_append s15_l_6_16 (LevelN_append s15_l_6_17 s15_l_6_18))) (LevelN_append (LevelN_append s15_l_6_19 (LevelN_append s15_l_6_20 s15_l_6_21)) (LevelN_append (LevelN_append s15_l_6_22 s15_l_6_23) (LevelN_append s15_l_6_24 s15_l_6_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_26 (LevelN_append s15_l_6_27 s15_l_6_28)) (LevelN_append s15_l_6_29 (LevelN_append s15_l_6_30 s15_l_6_31))) (LevelN_append (LevelN_append s15_l_6_32 (LevelN_append s15_l_6_33 s15_l_6_34)) (LevelN_append (LevelN_append s15_l_6_35 s15_l_6_36) (LevelN_append s15_l_6_37 s15_l_6_38)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_39 (LevelN_append s15_l_6_40 s15_l_6_41)) (LevelN_append s15_l_6_42 (LevelN_append s15_l_6_43 s15_l_6_44))) (LevelN_append (LevelN_append s15_l_6_45 (LevelN_append s15_l_6_46 s15_l_6_47)) (LevelN_append (LevelN_append s15_l_6_48 s15_l_6_49) (LevelN_append s15_l_6_50 s15_l_6_51))))))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 403 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := [[w2,w4,w1,w5,w18,w24],[w161,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w220,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelN true s15_T 7 s15_d_7_0 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 212 [362175194233483716,2162494367878481198,4613568674396373060,4901046878351917572,265712806978592260,2449962251875911686,2514171885111091714,14160129228026338086,16297281000459609233,4774576996451886145,4333074236268458530,4346505534821713169,13237228386360972830,7053697075542457159,3106987126475340868,6682696445271409330,13741248083503889468,545458]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := [[w2,w4,w1,w18,w24,w162],[w0,w2,w27,w1,w18,w24],[w22,w0,w2,w1,w18,w24],[w0,w2,w4,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelN true s15_T 7 s15_d_7_1 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 251 [3193582954660188972,12917286113965193246,5196639681521075022,2174160874668524228,14280681510991627557,3183012932872458466,6119147740108755732,4918867943159501129,4531046722056573409,10529252767736666457,15112511639646220571,667440331330122230,2037551953964910852,7895305929652352235,8212678506713158089,17787564390029956281,14276413095021322097,14367312700062327747,8425016044586282098,1352553334487866228,14371770497779208901,12732454328912321346,14106051152690066116,246754]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := [[w0,w2,w4,w1,w18,w48],[w79,w0,w2,w4,w1,w18],[w4,w27,w1,w8,w18,w24],[w9,w4,w27,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelN true s15_T 7 s15_d_7_2 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 220 [17831786633780894839,10734179503472786624,5859490390352197495,17502981657749218241,13885657313686994081,9359254857920590051,5743289976356343340,5057045830742327358,17502147295336541761,11667623900620930225,16951825756009337153,12759016470124149706,13496747977689088278,13482399921382220062,1957709163982337051,11912504933120416529,13767428524136405836,13958941249253415697,12794992952998608036,1246397718802339019,1738314395201699003,3693817651920143]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := [[w11,w2,w27,w1,w18,w24],[w43,w2,w27,w1,w18,w24],[w87,w2,w27,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelN true s15_T 7 s15_d_7_3 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 197 [2277532145369257284,5676422923796362131,11365190190999281595,9001739015501494715,17481737049774935753,3330345868440869345,13516210278908148204,5701344673924248377,4727672534054551825,17776854617413704555,16265909026548004066,16240280851960888506,3772983213426457653,4842555646912232243,13839372832514360171,8885619087100591195,2442011967483698299,13530985977279267299,4042457375688636]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_4 : List (List Nat) := [[w2,w4,w51,w1,w18,w24],[w2,w4,w51,w18,w24],[w26,w2,w4,w1,w18,w24],[w26,w2,w4,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelN true s15_T 7 s15_d_7_4 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 229 [7719488764022737739,1091210457293005314,3004519164252394025,3323420897106411044,17467178292698788626,2486798993881958413,1006521609249885682,2421583663246484008,13916651890018145521,11182770063027155492,2505395140610969499,2434190647270386303,217300898240531839,9250393888124699648,16225921557448983264,16148273508476726786,1288095043280699410,2162013353164344752,11182734403646337435,10304790094824878849,0]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_5 : List (List Nat) := [[w92,w2,w4,w1,w18,w24],[w96,w2,w4,w1,w18,w24],[w2,w4,w27,w1,w18,w58,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelN true s15_T 7 s15_d_7_5 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 209 [1591478490584125793,2166812031927587601,8863926396174405912,2166762558215763891,13793383339970743283,6666950401094065687,3472900234658825672,1231205835715514928,6634185079085404947,6644434258831205137,13915661123482611982,13496753814090386421,13365304004860293601,13166629278664743831,72480764846670577,1153472350023390752,2067452279421735168,13096769253496965918,6030845]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_6 : List (List Nat) := [[w83,w2,w4,w27,w1,w18,w24],[w2,w4,w27,w1,w18,w24,w93],[w94,w2,w4,w27,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_6 : LevelN true s15_T 7 s15_d_7_6 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 219 [1959558162694521569,4260723079923545340,14752032456768033713,12798123069224864533,12758435661137559495,1180248919881294364,17093756662154592319,12761813484607093683,4114959400362547615,4260408555206306708,81689712586345459,16558809790904598576,14524354116892535792,5484182653407182005,158306909759413044,1581146494440968705,13492453751084855755,3745819572124573627,13548413229249467,6666952287077743810,6333186989259]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_7 : List (List Nat) := [[w2,w4,w27,w1,w18,w24,w48],[w2,w4,w27,w1,w18,w48],[w79,w2,w4,w27,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_7 : LevelN true s15_T 7 s15_d_7_7 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 218 [5626455063035830641,1521990153954183983,5028690494042260337,9160633264379278107,13767810142496030987,9806798590962073958,17508502085191988657,14019613237022290193,6655227462416186549,2166266115898873281,8186468879094912303,8557811128046941891,16269238814211390399,13775972919831688113,2167514624174265879,17694418621592310335,6636975179167437160,3340571485299655707,17429262889945142721,17434614707153920465,1161224062421242907,2167970942952705793]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_8 : List (List Nat) := [[w2,w4,w1,w17,w18,w24],[w2,w4,w168,w1,w18,w24],[w2,w4,w1,w18,w169,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_8 : LevelN true s15_T 7 s15_d_7_8 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 204 [23327585977604921,15727601468907584,16157291050590019076,9250458505911862200,5445854705085350624,2473851045145608770,16303648863878353593,2764686027165671985,15790327152876069595,5842032186093009122,3358582587497648465,17848136106824156513,1376345778963330011,12798275850313777430,6907167415326485282,13274855892177722932,563364958962]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_9 : List (List Nat) := [[w2,w4,w1,w18,w24,w103],[w3,w7,w2,w1,w18,w24],[w3,w4,w1,w8,w18,w24],[w9,w3,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_9 : LevelN true s15_T 7 s15_d_7_9 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 259 [18109519145442718515,6789333913155942430,13329268970926373883,2232425688620777407,13812595239728168639,7139035966114364415,4919952885501655859,3861055194416143257,1446804311459840273,11066073130024037908,11931602847022173074,4690145745187805659,10782760251151031994,14669653625464918357,17374519411491314713,7734256817305038675,6432577969990478153,1970704840000129515,10778682196640306373,13671123344866190741,12805171153326550449,6148175836669881234]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_10 : List (List Nat) := [[w3,w2,w60,w1,w18,w24],[w83,w3,w2,w4,w1,w18,w24],[w94,w3,w2,w4,w1,w18,w24],[w3,w2,w4,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_10 : LevelN true s15_T 7 s15_d_7_10 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 308 [664617355761333316,11153650306701168697,10334378733250119923,12738954435889490842,11153949518496097277,5094886502427408652,13345176421087812291,9652248049029690268,10570558707713946258,12804957682254597011,13816112164191670593,2462065676460823492,1490739124765313478,11284915331657307313,13950212896135826299,10416864559261886921,12977996736866726347,3188470594258542527,4092703744838346179,12921733945904513019,18131408312314230108,2306424841986453499,4593666365289019846,3434895463004449787,8149205311567377297,13051354501147809087,3918109230071109023,11244110863683777531,13387966664615595003,5351612351]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_11 : List (List Nat) := [[w3,w2,w4,w1,w18,w48],[w79,w3,w2,w4,w1,w18],[w2,w4,w1,w221,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_11 : LevelN true s15_T 7 s15_d_7_11 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 211 [12914928636549741687,1856499666870923442,10316386910522256182,1348198005271828349,5848867227894344129,8293030664517166577,17996837159626306417,18123029917869214645,17272707527501395982,651096774437784003,4689450161997570345,1232228271577307457,1448825489606440092,3315893520614661265,4630859314560369153,4702237536624329732,265712819864092736,4054586361862]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_12 : List (List Nat) := [[w2,w170,w4,w1,w18,w24],[w2,w4,w1,w18,w40,w24],[w2,w4,w1,w18,w24,w171]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_12 : LevelN true s15_T 7 s15_d_7_12 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 218 [15788237881597891106,2612617877632717348,14006832861536330242,4766013668744110635,4765959269291606564,10237826828669942242,4907588461341839638,1965280021560169537,14749308639872160180,10368958773552991419,1951326449849347614,1274819629501059508,12978038322987368881,4907591102847261505,3588168339851855899,5485859451874569709,13958377987075206416,1201199507621396]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_13 : List (List Nat) := [[w7,w2,w1,w10,w18,w24],[w7,w2,w1,w18,w29,w24],[w7,w2,w1,w18,w24,w67],[w7,w2,w4,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_13 : LevelN true s15_T 7 s15_d_7_13 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 261 [13164499016041640731,1964048941669687801,10596848743210373865,15657770223263078684,11291854370766425496,17960229543232518541,1243293814032109560,1458059488767790100,8870854433366736404,12915783064654431099,12845888033336801713,4735607249987312449,15860512521981114395,1959546444144434203,15910017762153574837,1989214015552675539,16095844386337446811,8042051912601496894,1252563795630441536,9511269845474287199,4703106773534933473,8736840439657973169,17416579191367628561,5453526691239729970,3813759304653753325,17]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_14 : List (List Nat) := [[w7,w2,w4,w1,w18,w48],[w79,w7,w2,w4,w1,w18],[w9,w23,w4,w1,w18,w24],[w9,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_14 : LevelN true s15_T 7 s15_d_7_14 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 205 [15416121944853168865,1231279171036057953,13697485040564375919,3960761809505324919,1894789148651362167,4747150819932524244,2220816945358589652,4775012166841680196,5035377525380104518,8466531908592372,2173619911843962978,1991118950668050464,3476817258531914170,432354155804246016,1360110816113208840,15109891230602894864,131850263]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_15 : List (List Nat) := [[w23,w2,w21,w1,w18,w24],[w2,w21,w1,w18,w24],[w174,w23,w2,w1,w18,w24],[w174,w2,w1,w18,w24],[w28,w23,w2,w4,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_15 : LevelN true s15_T 7 s15_d_7_15 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 196 [12962041197729412386,1986572724680466978,17495180692967055954,2459734926292622192,3044241620412773173,12941975703302132405,2464352570652436921,17482770287470637787,12806437631683719792,1966695671963706001,16297157209012458466,2462270689920606806,13005061220403014466,13054618507237681986,11470143452535215394,2477580445998077683,16291175819299728929,2455554840623996436,2]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_16 : List (List Nat) := [[w28,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w113,w24],[w222,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_16 : LevelN true s15_T 7 s15_d_7_16 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 192 [2746672551779639296,2441373340020384289,9044590719991810,4468170072814263826,1235412507578991122,5847379128098050325,6706638246567583522,2534192552618406237,6710946348384045900,17424248138912633382,13636666035609653609,3004783044627800754,9431243906385097758,6782950050497698073,2476344420628894411,2]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_17 : List (List Nat) := [[w2,w4,w1,w18,w24,w176],[w223,w2,w4,w1,w18,w24],[w23,w2,w4,w8,w18,w24],[w23,w4,w1,w8,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_17 : LevelN true s15_T 7 s15_d_7_17 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 221 [369893433994650085,5488515765990621730,2468590804837346251,2486024386295890434,15272377176529248384,3004783043249627746,7071261807639704606,10777677003090530850,13020386674304098821,156258057593037313,17388769462570844162,2441234809761108598,16425132585862160674,4467853426768011520,2171192190169055505,2008638592817168416,4056594520635]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_18 : List (List Nat) := [[w23,w2,w60,w4,w18,w24],[w11,w23,w2,w4,w18,w24],[w23,w2,w4,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_18 : LevelN true s15_T 7 s15_d_7_18 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 192 [4477508395521428514,1948962623689991583,16356260195574942747,14648885893064961203,14684991687230874139,6985147902407541136,12804624017727890656,2307549224369113900,16977640107083010050,5412025963786559737,17316327304459300891,2469928773024673888,7071160888927074807,9809598800940140582,1005905679564321250,1808517486033764734,5412001998305424370,2315133891106701339,4608]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_19 : List (List Nat) := [[w23,w2,w4,w1,w18,w48],[w79,w23,w2,w4,w1,w18],[w9,w2,w4,w8,w18,w24],[w28,w4,w1,w8,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_19 : LevelN true s15_T 7 s15_d_7_19 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 221 [3023818281248608949,7066470450917061298,7336747688427072349,3110624913911393062,1309232136646120399,835120953285742929,10037140202606055179,803278046975134539,2315554044088819890,419434961794245122,11475702588022866432,1808584625097154084,7998430450758451216,72059802017181994,1158865554125096526,3316794536061050384,2507135000986386913,16266440975895757314,7751241217]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_20 : List (List Nat) := [[w2,w115,w1,w8,w18,w24],[w2,w115,w1,w18,w24],[w178,w2,w1,w8,w18,w24],[w178,w2,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_20 : LevelN true s15_T 7 s15_d_7_20 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 149 [2166253273829257697,11479114568694675168,11385381338304552455,16428203514759741441,4629941279476129536,14916208299531023467,1774256572904305588,1059155282354050288,16213308308298260843,11385381338304581121,12797823013887344641,1165887004512289081,2664845916660306139,511745]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_21 : List (List Nat) := [[w2,w4,w8,w18,w58,w24],[w83,w2,w4,w8,w18,w24],[w2,w4,w1,w18,w224,w24],[w180,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_21 : LevelN true s15_T 7 s15_d_7_21 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 201 [16145437718461919713,9079785911521052600,3316371188334599686,2383070560327368705,2440977185442607633,135426990067015938,351562645099974673,16167940671271686367,1161385408451318034,288237730211436256,9358497618363194115,1243381766784385760,1737833180060270897,351562443883638545,14893437037620473873,14959252709248598283,65816]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_22 : List (List Nat) := [[w2,w4,w1,w18,w24,w225],[w181,w2,w4,w1,w18,w24],[w2,w4,w1,w8,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_22 : LevelN true s15_T 7 s15_d_7_22 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 163 [3315262861304791521,3476779371961647585,432352290174536112,1134704590331393,7998399570411783171,2166759276893177357,18293652260930846976,1161928795113914537,3460680993156894977,128947015567587056,475676219686125870,6559634324629553288,85020216230022047,318]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_23 : List (List Nat) := [[w2,w4,w1,w8,w18,w48],[w79,w2,w4,w1,w8,w18],[w23,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_23 : LevelN true s15_T 7 s15_d_7_23 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 183 [12529299697363513825,7787006367240755712,9007702954041484529,12698743650653372433,1587746596679192835,75137184659271903,11021118757228513502,301180290997289217,2168429357461143887,1689949472560352,2172621911894467138,10953284809771867430,2450487208411464081,2311984542613766688,9048784168419842]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_24 : List (List Nat) := [[w2,w4,w1,w8,w18,w24],[w2,w4,w1,w18,w182,w24],[w184,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_24 : LevelN true s15_T 7 s15_d_7_24 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 170 [2166270866015302113,11169775898967688928,72064457421750753,5859183184065726470,1536098098832478289,44178034966008406,3653592579109370683,14988273974531765291,15553146574623608839,3110802011936247831,3315775238603866240,1360114684826517629,1716347675491885102,32999559650272]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_25 : List (List Nat) := [[w2,w4,w1,w18,w24,w185],[w226,w2,w4,w1,w18,w24],[w9,w28,w2,w4,w18,w24],[w9,w28,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_25 : LevelN true s15_T 7 s15_d_7_25 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 174 [2163168189509140965,3151477587323650568,10007068947994362336,17321372924348760064,4611739070482112713,13330661494131548640,13429177278821047185,17388679647996156833,1157708435089924726,81397606568316417,1946083908686581794,16178884793458561029,16149380636181574188,4105453583125]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_26 : List (List Nat) := [[w9,w2,w60,w4,w18,w24],[w9,w11,w2,w4,w18,w24],[w9,w2,w4,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_26 : LevelN true s15_T 7 s15_d_7_26 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 191 [3459638629522711074,2328630115454660635,13957868814515445760,13889581469774491940,364540868735755252,2328627897186654988,12689943790857031426,1129556465917142209,915322106114985733,14114309683036422912,13398478055714414084,13411160834459939261,216768733318749089,612595104542490631,12330302176357312240,15056380038047730847,17406852712419561477,16148678709279916249,1302553]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_27 : List (List Nat) := [[w9,w2,w4,w1,w18,w48],[w79,w9,w2,w4,w1,w18],[w2,w4,w1,w18,w186,w24],[w227,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_27 : LevelN true s15_T 7 s15_d_7_27 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 235 [550196085197755061,5727734840059887633,3110594051551462931,195082727491460767,11624161521907773713,13409423710913301199,4252436020768902056,2308057290340598496,563057569195634752,85006928252605952,1716347675610120673,100452623863124448,4819178783859937633,2387519950002667825,17372040044468052498,1286648649112125430,3324819959231619714,2166761514624493601,600453106505186]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_28 : List (List Nat) := [[w2,w4,w1,w18,w24,w187],[w228,w2,w4,w1,w18,w24],[w28,w2,w4,w18,w58,w24],[w83,w28,w2,w4,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_28 : LevelN true s15_T 7 s15_d_7_28 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 227 [149183804072925465,16938601295195932674,2460129934516027851,155376524143493152,7123329163135349256,16303631200285623010,152579376261763681,2166794508728131872,144698195560235552,1590357978146476544,1157707120647472593,13294359674799382785,1291688251798725132,16312638606237884432,2860597288358896148,16221444556638793254,572603937]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_29 : List (List Nat) := [[w28,w2,w4,w1,w18,w24,w48],[w28,w2,w4,w1,w18,w48],[w79,w28,w2,w4,w1,w18],[w20,w2,w4,w1,w33,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_29 : LevelN true s15_T 7 s15_d_7_29 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 242 [2519466187649331712,9809159795740541542,205858393149845986,5412238102998683905,214467447174055090,1297072018822398690,2725002204153975326,1235781873947316502,3319748936625889455,5412783640787018043,1363729817037196060,155376532383117841,2162292979243549224,16303631200285622562,600201851179617,2378496615865508097,7394367319307609602,1968602020800306710,95105099719643573]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_30 : List (List Nat) := [[w2,w60,w4,w1,w18,w33,w24],[w11,w2,w4,w1,w18,w33,w24],[w87,w2,w4,w1,w18,w33,w24],[w2,w4,w229,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_30 : LevelN true s15_T 7 s15_d_7_30 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 257 [17282476895368215317,12741722293298448576,1708037740685976023,8869827556891377985,8883571025027250101,10127605913913996340,16505125079351308242,16936007188916097247,12482724978578752175,1446002113042763990,8958701649358140340,4255598864636832636,12829925431314185019,4253102223531314366,1247579554517421465,13238046278324565333,3653335470479422567,17849308314698984827,15543387090832816962,15192943350664790610,7062315064152378242,2532199613534970146,6782805168125328932,2486798993881980198,146663727709]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_31 : List (List Nat) := [[w230,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w33,w24,w93],[w94,w2,w4,w1,w18,w33,w24],[w2,w4,w1,w18,w24,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_31 : LevelN true s15_T 7 s15_d_7_31 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 201 [4611739070406615040,3316907722759234016,13559778694221894040,16176188797078016480,12983661756382447572,14101816840399442259,13372688381827358753,13271313720652030675,13601470109217460770,7302500766641885523,149182846482173132,12748782126532636715,6137627082498460468,431809196590943429,3255348132953398507,15192081985294111765,1357801207640432978]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_32 : List (List Nat) := [[w190,w2,w4,w1,w18,w24],[w2,w4,w1,w191,w18,w24],[w2,w4,w231,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_32 : LevelN true s15_T 7 s15_d_7_32 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 183 [3112748391480779141,2499545083769733811,5859483699924249953,1518083958088225105,3110613729023830769,3265438668859190609,135439290437801261,16149365130776686081,16256590595639128134,432627066014371329,16150222655625637384,1302633627814862353,2167324619634303518,9431243927657276898,146589753634]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_33 : List (List Nat) := [[w2,w4,w1,w18,w24,w192],[w135,w2,w4,w1,w18,w24],[w20,w2,w60,w4,w1,w18,w24],[w87,w20,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_33 : LevelN true s15_T 7 s15_d_7_33 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 258 [1287890274233622497,1446188872723447219,1158007729937388561,1518018812045037586,10562096958551659865,1808495497952006288,11086474222592989465,10456040798015303963,12417852116567675179,4905963233855424940,1946155048559522889,15794438287158617280,12806426821358236048,7039611767001889473,11032508150016543884,904252086387772443,10704084517600070668,6165737098324480308,13149239219650009467,10209185400967601,14391167833140112722,384582056305957716]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_34 : List (List Nat) := [[w94,w20,w2,w4,w1,w18,w24],[w20,w2,w4,w1,w24,w48],[w20,w2,w4,w1,w48],[w132,w2,w4,w1,w18,w126]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_34 : LevelN true s15_T 7 s15_d_7_34 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 212 [10455397914413957778,7839859121785084795,14722830289453012377,6684917845628126552,5770541679201571711,1754171111924847888,6130829648034533713,2157528860673004817,10040028460194549665,13915551887154046197,2158723402674034059,1519189034426895313,5874122520374927125,17374312408362063233,12731872405142499665,11166878340157152760,1986572906573508363,9838642700046176745,343079098859]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_35 : List (List Nat) := [[w2,w60,w4,w1,w18,w24,w126],[w11,w2,w4,w1,w18,w24,w126],[w43,w2,w4,w1,w18,w24,w126],[w2,w4,w1,w18,w58,w24,w126]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_35 : LevelN true s15_T 7 s15_d_7_35 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 243 [2360462400997888530,2887575860216204976,240137892459193474,3761645066934807328,13889136702083013388,9375925765058753787,2440669531731988146,4629999760185524489,3317182663747945808,13740482840799491075,16135530963915451916,2383831090572364833,1243354399993049600,2167094627885072705,1491607649339224511,5769393959513493921,17314071175508328704,6773695516701294619,36417337153224962,314464920424712]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_36 : List (List Nat) := [[w83,w2,w4,w1,w18,w24,w126],[w2,w4,w193,w1,w18,w24],[w232,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w126,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_36 : LevelN true s15_T 7 s15_d_7_36 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 243 [2882341264939946514,153493052152996482,2382141743197978625,5846060865108844800,2310390589442629969,16303648860119506450,153145187989499905,9250994939132797410,9042384166322658,578712560756465138,4253119900626912258,16147965988816576512,11795241934922984978,1767871829675597313,14303182230168656625,12768232074294799889,2157753958231296698,12370019413052809714,1231190334689718751,1347105592057564847,6]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_37 : List (List Nat) := [[w64,w2,w4,w1,w18,w24],[w2,w4,w1,w233,w18,w24],[w2,w4,w194,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_37 : LevelN true s15_T 7 s15_d_7_37 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 193 [4697554858830561633,2168028989686350113,18354457523060086293,5900030323863568925,11365148251785335070,3139580686460912906,481958693125882553,16153184510354326528,9250458505911862200,13387952647953220320,13341069600677169156,16303648860119509906,2318029769723916289,2884030191039013378,2314850358171697182,2209007661568]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_38 : List (List Nat) := [[w2,w4,w1,w18,w129,w24],[w132,w2,w60,w4,w1,w18,w24],[w132,w43,w2,w4,w1,w18,w24],[w132,w83,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_38 : LevelN true s15_T 7 s15_d_7_38 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 291 [9589590021499065621,13812277622117336417,3117248691058298301,3104437190833947315,5776749087066075435,13775714307769969965,3255276892161649936,2158028257105437397,11185028638831880579,18084980705141512996,11038849495074581723,2305894343118525010,2306326942525706018,2846031069179178828,3142441475572413513,3114717615695872693,1252760142385662788,1554500341694818041,1746619857730928673,1274995111225397553,2677736473651985707,3108806116328013858,2456198112107168688,2882341587060992289,12754244387275284866,34]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_39 : List (List Nat) := [[w132,w2,w4,w1,w18,w48],[w2,w4,w47,w1,w18,w24],[w4,w47,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_39 : LevelN true s15_T 7 s15_d_7_39 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 230 [6308183354797152392,5989207729808018219,7111512912397478753,1519232660349718881,5841930768742421781,10019114406009495313,13454714107686205617,296657794198342424,16243148260817742603,13970483952828872369,16073648498962220283,12773353594728622385,1446009984011846687,1851562354256059457,1261679565753942288,16289837690551279089,12175116652246077714,17848933778318030516,4908350422239163421,1316453801018926772,2160533911529001502,4746563253488710244,2887176363974136]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_40 : List (List Nat) := [[w197,w2,w4,w1,w18,w24],[w197,w4,w1,w18,w24],[w2,w4,w1,w18,w125,w24],[w2,w4,w1,w18,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_40 : LevelN true s15_T 7 s15_d_7_40 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 292 [10417428812887339748,6161598673849848352,2469196812259721817,13067523440316358073,1964212935934169634,5972497212215345588,5935095895166362923,12980617958628963627,2500301683405630279,17450256814225612590,2572595833253188637,8869757533909978284,4878568619253045173,4929405617556735042,12403630402000602796,4918461216217009186,14934464010185656514,12705181745353074890,17848328428701886391,2387506082990108439,4910123449894060581,2449993553532167232,9233083614804181504,16079576911912497666,293167571025]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_41 : List (List Nat) := [[w2,w60,w1,w10,w18,w24],[w2,w60,w1,w18,w29,w24],[w2,w60,w1,w18,w24,w67],[w2,w60,w4,w18,w58,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_41 : LevelN true s15_T 7 s15_d_7_41 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 286 [2316013646891903780,16157670511404167904,4774451474367381538,267647663976235072,2159389689260292974,4268089506969385780,8897895208456080204,7214261715473242931,5166769220551885964,3688510538304244419,14070445063804235835,4013722338615544008,2460128972406713124,2452127322064702464,2603689412126423472,2157259408034399268,2306443342596022837,6133324367915883264,7286254321953911298,8891264514007966788,10136667836617724539,17355549153175514252,12010019137727290183,12402505094222847355,5899569292378124428,2159696748855983011,2345259172990410613,8192]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_42 : List (List Nat) := [[w83,w2,w60,w4,w18,w24],[w2,w60,w4,w1,w18,w24,w48],[w2,w60,w4,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_42 : LevelN true s15_T 7 s15_d_7_42 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 253 [2477580550955909858,4746549220566360626,14174867683602538023,16312615360946292938,6785448994165351010,16079403308746400396,5732196060851809089,13672574092957929253,2514167446229884942,2819839535048327782,4773905626103555208,2849687881157309874,2159267605709446951,8439174782233385893,2461796768540467714,192531893585834016,10672958372018135106,6854040117802136247,10136523932712759927,5899650769430413070,8248201232177765885,8588155442808971805,16102374597419542119,8703055816245604705,10135564779673214766,2157941844177605087,635818871499318]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_43 : List (List Nat) := [[w79,w2,w60,w4,w1,w18],[w15,w2,w4,w1,w18,w24],[w234,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_43 : LevelN true s15_T 7 s15_d_7_43 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 222 [4909456325010006048,17587757701744558596,17574404871024845853,14468590869617452165,7225053935595047624,2936386833874829380,12869514573661150722,3122844555981001809,5888879108938556761,402396096003945363,12806460584106438805,5405193671915189433,1153009820765127856,2395915144234406676,1729696380087361889,12686924791173681950,1157479736722698244,269554656]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_44 : List (List Nat) := [[w235,w2,w4,w1,w18,w24],[w199,w2,w4,w1,w18,w24],[w2,w4,w1,w10,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_44 : LevelN true s15_T 7 s15_d_7_44 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 201 [3939897269952951627,1098878767938466355,9280594174900559971,5404402889357112139,990422692481651471,3527359999149570891,14988840491187154227,5813306059878387210,9259436020393316352,435916779613601792,15846824714081329920,216206003164348475,401931973181956046,10504928369249594640,4734417011046614812,12684529546740490267,14653315159873679363,4468431945738138080,783]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_45 : List (List Nat) := [[w2,w4,w1,w10,w18,w48],[w79,w2,w4,w1,w10,w18],[w2,w236,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_45 : LevelN true s15_T 7 s15_d_7_45 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 206 [12731676969321851959,12479739597712065200,8196746763010247438,8319188457473115063,779126100491203443,1057508294761579696,16090018992309095264,3315775521471268705,5274195294253744136,17991195713256423983,4734411307367810096,6966224225153860635,16213240138145272548,1244395447833858308,7125082882439184386,1449103858317988224,1432163442193712148,4113]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_46 : List (List Nat) := [[w237,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w30,w24],[w2,w4,w1,w18,w24,w84]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_46 : LevelN true s15_T 7 s15_d_7_46 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 228 [10859398040948683492,456432245099011586,4992611496661194072,671084007166385673,4734439128781031092,5959737863161185307,267881145691518032,4274970206651990960,988858834866623409,14141536217186173876,322929778860545102,6976083433479799020,940901375246877664,5189188800158317440,4247934450970870259,4612812262281853915,9242517009339790336,17293965370505330756,16070565345963737216,293131913313]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_47 : List (List Nat) := [[w11,w22,w2,w1,w18,w24],[w11,w2,w4,w18,w58,w24],[w83,w11,w2,w4,w18,w24],[w11,w2,w4,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_47 : LevelN true s15_T 7 s15_d_7_47 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 248 [986358704940904960,2306969184069420032,10799665047545195954,16146214161272256827,7362829064409057474,10437509580869833184,17009266676489629932,17297481747354629088,14637748636665030173,59430025714446907,2466582897658700334,8884227704996550146,13893849799749777967,17009266675141672718,940901375242713008,9801522558143582224,4632093435432656640,16094462110815091376,49769342146050913,504662225206687359,228700372338544,13574375977577744399,66428369397108236]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_48 : List (List Nat) := [[w11,w2,w4,w1,w18,w48],[w79,w11,w2,w4,w1,w18],[w2,w238,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_48 : LevelN true s15_T 7 s15_d_7_48 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 211 [12497620300534388592,7052486411135539040,8602428885434332941,1003189165028077751,17347691900260059918,14260432129265960733,3674181815291918,289268637275119435,16149417745275159684,7206573404316779637,307636706021228756,280609183665883759,3738306686748590564,1234287693238702625,1158027746984657196,5481188773747627040,12843723921961366146,1237963373773863345,289]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_49 : List (List Nat) := [[w16,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w202,w24],[w2,w4,w1,w18,w24,w204]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_49 : LevelN true s15_T 7 s15_d_7_49 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 234 [4774291225852023330,2762275254312241417,2428446370808829272,11178661213742705042,2529652698909940633,3721421535095984786,6108800643757156906,8872738788643396122,7869708103964588963,2099279074825457718,16313959960358841634,15236204373470204373,2160544516881064406,14894743173445419591,2460409201879551668,36064132253757952,2450521284715618946,2316382786488910464,198208897634]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_50 : List (List Nat) := [[w43,w22,w2,w1,w18,w24],[w87,w22,w2,w1,w18,w24],[w22,w2,w4,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_50 : LevelN true s15_T 7 s15_d_7_50 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 219 [13165908534686366426,3688958545847852541,3576762677782771380,16386016417466827937,3950169068802843825,13418142838979513579,513940570074420,3693519043571234484,4909534656584627892,8872094015277768228,4468135988463095019,2307286814052261362,9396235223956574818,2919014403235770920,10519218722457824030,12808715125761028563,8557457342905459137,2158406313590595058,144681307716938647,468688437869]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_51 : List (List Nat) := [[w22,w2,w4,w1,w18,w48],[w79,w22,w2,w4,w1,w18],[w239,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_51 : LevelN true s15_T 7 s15_d_7_51 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 234 [3086007169647223474,15147608796267635319,12042056321065932497,14067591001097086658,7893418291445277302,13219106633949060235,8557814360563332819,2438367840726446559,2315554044088822314,2437047594921370656,2748396439479656738,4835489076035592733,19260261641560066,144798110476615748,7189543547580957497,4351535591126635537,3536390264880404014,1808545153205997881,12906820218971061115,4484623788054158129]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_52 : List (List Nat) := [[w207,w2,w4,w1,w18,w24],[w2,w4,w240,w1,w18,w24],[w241,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w29,w24,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_52 : LevelN true s15_T 7 s15_d_7_52 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 240 [1158008675959390689,5483156821765394960,12805911740841820433,3594183877890806199,5421792884762178015,2649209847943416627,4783459295545822380,16300993995342029410,2895295754726326885,72059941448198338,16158922087455786240,10965710964623724641,977809825448237491,16154644874002304713,4160252932566941909,3691563771934219769,3581517819755488059,4267779894029590563,1955186982136462179,65086499586816]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_53 : List (List Nat) := [[w94,w2,w4,w1,w18,w29,w24],[w242,w2,w4,w1,w18,w24],[w2,w39,w4,w1,w18,w24],[w39,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_53 : LevelN true s15_T 7 s15_d_7_53 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 221 [14281831074808664347,151750312820108492,16653734409453910787,4264944177047679947,1392600987348454195,226168869193200403,13106428480854369027,3328696405866755271,3709627102131905403,1282140812767997507,3593609835587705793,81457297755619613,17370807499432730881,1446812449088075549,14680803438231306692,13554907350472465167,7728467360246461153,1949854902926395060,1138210798990193967,373711844620447515]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_54 : List (List Nat) := [[w85,w2,w4,w1,w18,w24],[w85,w4,w1,w18,w24],[w2,w4,w1,w243,w18,w24],[w2,w4,w244,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_54 : LevelN true s15_T 7 s15_d_7_54 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 273 [7621493069898333252,11081606141158920854,12759903176662488595,11362961471778132470,11248234420525714197,12805025341724250457,11281828510547843917,5316993713465547089,14654068445390380907,17776951737549397660,14215247857187055389,7729278421235880425,15641811102368221659,19140590977617818,17630818624086237284,16189629239136617520,589417423276343395,1306684592408758992,2172654569435423314,15286415895604494948,2100406151297658177,16293216972437611042,2236886]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_55 : List (List Nat) := [[w2,w4,w1,w18,w24,w86],[w245,w2,w4,w1,w18,w24],[w246,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_55 : LevelN true s15_T 7 s15_d_7_55 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 207 [13532134590444875572,17527232634380081084,2890736651078015005,3761762559280245569,8900067804098872132,12883448143902653885,3736813219222825738,4919008135121953597,5888505475920362297,6425324480864752276,3826701249043508325,12962139922048031545,12876269320249384377,12962143866507616961,3177316011792720578,9323261985892139297,17126647452910493393,3581239190168385969,17473361163706651]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_56 : List (List Nat) := [[w2,w4,w1,w18,w58,w24,w67],[w83,w2,w4,w1,w18,w24,w67],[w2,w4,w142,w1,w18,w24],[w2,w4,w142,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_56 : LevelN true s15_T 7 s15_d_7_56 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 253 [10502396222945083439,12700154599353856401,554471206993114118,14997796240722243374,10076449436378193675,12817341425103341568,2428595930872799281,2529648773425005092,5827599716509093662,155288571579804461,144716049707696203,12879569076951953679,2172178825804461236,11334693422302498480,3468475677580329504,2315416779963378096,2884030160160368158,154109607074595874,9358233873049198749,2652253610223280167,3030818038125226909,2464352570698799922,16114146521844842975,691265403265]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_57 : List (List Nat) := [[w111,w2,w4,w1,w18,w24],[w111,w2,w4,w18,w24],[w2,w4,w1,w18,w67,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_57 : LevelN true s15_T 7 s15_d_7_57 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 215 [9261652909907513344,9250393888124699648,12743966054724681728,12889367639199788557,4195669499024891657,268492196813189856,17992022292740238110,4157350475109254429,4313299706940339099,3475005653612724464,17330126801829163011,12810699556734646144,13238534178371842504,13454699098052571832,3993627671717179848,3779566951089080375,15545252193069005676,4143838789122258635,12114109893142037307,8923915624346583519,16099451041164834502,8557796333854428801,25460]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_58 : List (List Nat) := [[w46,w2,w4,w1,w18,w24],[w2,w247,w4,w1,w18,w24],[w248,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_58 : LevelN true s15_T 7 s15_d_7_58 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 229 [9467785508489704780,41059266758403203,15123969983547281887,11183672919514666595,15546061763618303811,5899507967177767899,4847055462695908406,3734561044438022964,4412938425235919827,2000127391991481299,2415331351017381006,1261398090777166081,6647666282122974657,14142394775384233412,9870570693042747458,3716229906775476521,18100446599497617334,13084462791526028372,1964443864609845170,13342919673088000436,4021466095]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_59 : List (List Nat) := [[w2,w4,w1,w249,w18,w24],[w2,w4,w119,w1,w18,w24],[w2,w4,w1,w18,w146,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_59 : LevelN true s15_T 7 s15_d_7_59 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 222 [10461304679667372852,19140590977661243,4846788132378542212,265712828454027328,3746998944558614534,8872093612348940867,9512201077510766543,3761671447200826368,7071421236928316452,2314850346578600576,4842286601669046784,5989360669424405371,3693931642286715667,3775006475621253956,226027855668785987,5268634849559986659,27462427363]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_60 : List (List Nat) := [[w87,w2,w4,w1,w18,w48],[w147,w2,w4,w1,w18,w24],[w250,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_60 : LevelN true s15_T 7 s15_d_7_60 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 237 [13220185326168250231,17849865886846908275,16675834806153988381,13449076111513712225,13083484113555548084,9736205045159819962,12271088850832324839,1966102748976167499,5776265941633047349,7001229719975845990,10473486080838030720,5837036052427046928,1950548677320618073,6043932958893211997,1153009815729861981,1303235748166701844,9228398007686402326,1226352517535674849,2018141618429431217,4522376688570603]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_61 : List (List Nat) := [[w83,w2,w4,w1,w58,w24],[w2,w4,w1,w58,w24,w48],[w2,w4,w1,w58,w48],[w2,w4,w1,w18,w24,w89]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_61 : LevelN true s15_T 7 s15_d_7_61 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 167 [16188694171543823842,13105587520566386722,364685114926109680,10511132150119313230,16173866556237672633,13339092551937302008,10511258621265387002,16179182246484790797,52366594658428545,9880317859828796527,858250123584687872,2157233369248666079,16114057448733584038,4187770005576114593,11664140644544814576,764971472373280902,1360178210491578654,1176493451092448,135145235780862724]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_62 : List (List Nat) := [[w166,w2,w4,w1,w18,w24],[w2,w251,w4,w1,w18,w24],[w252,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_62 : LevelN true s15_T 7 s15_d_7_62 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 212 [4625197092188454992,6926536641366483072,13970373692987650048,922639921563173356,2383004446537949696,4697554857749528082,6994373214050779490,12948555339643556226,2387227533228761379,10600146558880125230,1613731844621222323,9392632516320001366,1302262749318433817,13372526675222665169,2964021330108854563,352587165217]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_63 : List (List Nat) := [[w2,w4,w1,w18,w24,w167],[w95,w2,w4,w1,w18,w24],[w253,w2,w4,w1,w18,w24],[w254,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_63 : LevelN true s15_T 7 s15_d_7_63 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 276 [4260408318611800011,153775575117471774,4769947532234996512,7062207303111410210,432910967152599680,2532189719007995424,14648839733789205538,153156249389779915,153347013252685826,3225142482742288386,4747527596858671136,2500168643468337771,1986572870559991330,144645176664661506,144713439088683808,2603080722641206786,2747802737510195747,2441373340020384289,2306408029372883424,2387998656019169761,32]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_64 : List (List Nat) := [[w94,w2,w4,w1,w18,w93],[w2,w4,w1,w18,w93,w48],[w99,w2,w4,w1,w18,w24],[w2,w255,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_64 : LevelN true s15_T 7 s15_d_7_64 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 251 [10847060585511159264,6774461929996986827,2513158700646769594,795764954819641099,3098760983125625659,11436978413964050,14010763342599830434,9010060205927334,4251996913210108040,11664080808938504802,919336514471757963,2459849563379409446,2765806132949157412,3156382945738711086,12826287069183848960,144117387638211043,156396591823061024,2167322268133294594,9430678632885404896,16177739653440340064,467672593]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_65 : List (List Nat) := [[w256,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w75,w24],[w94,w2,w4,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_65 : LevelN true s15_T 7 s15_d_7_65 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 190 [3316905523655475712,9430678769521853960,6438245319365149113,3151958656203012064,2165311744081965056,17061289135040372428,434753507644408833,2157448521921201672,1165067143308566730,9729677814212505618,14712312065284924040,6921120286026917376,13979213638316651702,13456089244228907500,5461823048953503226,13407304324697036,16068878657814208514,8946097]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_66 : List (List Nat) := [[w88,w2,w4,w1,w18,w24,w48],[w88,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w24,w48,w134],[w135,w2,w4,w1,w18,w24,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_66 : LevelN true s15_T 7 s15_d_7_66 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 276 [2159285990998628181,9613080216891032123,12894106484327147096,3122642662753393493,10038899141513272081,13092490900332188127,6583596209625149617,10453669563863866873,4979637151761910101,9909433383971793259,13949918955806493025,10471197961048626580,1950544200560121105,10741851546936103211,16094543546801672597,16081698596096709809,2158087826870810545,10024435366845665689,2166266784215182251,5958593334385906389,15192084112899265873,12760203066311261714,12817062813888093685,12325033525055762875,3337538523842158069,17]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_67 : List (List Nat) := [[w105,w2,w4,w1,w18,w24,w48],[w105,w2,w4,w1,w18,w24],[w2,w128,w4,w1,w18,w24,w48],[w2,w4,w1,w18,w24,w48,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_67 : LevelN true s15_T 7 s15_d_7_67 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 270 [1767687180478656785,5874970321485332838,3321987325119520533,12817063386872405851,2043327362974729658,17704117556312125919,2158831426758216221,4824795654556606443,81417810366161233,1590194564845609217,2211796836553220376,2083791048570503678,17662578165902430689,17704021168313610050,6625672398553176938,8600673650778169179,7450775156500602882,16094589040740239478,5134316740254006145,13424005333859547815,6571919597599677237,4087777023709344603,5899455018265455387,13189950349839382330,12370046615734394417,17519497191849922803,12912877720930626589,8877574752994930231,1143]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_68 : List (List Nat) := [[w90,w2,w4,w1,w18,w24,w48],[w153,w2,w4,w1,w18,w24,w48],[w2,w4,w50,w1,w18,w24,w48],[w2,w4,w50,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_68 : LevelN true s15_T 7 s15_d_7_68 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 302 [6637731292771119479,4016434007739728503,12339230888519219443,2160244260813618603,8594910876788455387,13424004235876491099,4887317619987336100,7061682926546039763,8685022790191429256,2025274793574226759,16084443562450836251,13969985119440025489,16112223547925536246,6562017069126860705,17641251912737315635,2324384224619188509,3628717254363963227,5460647476729868839,9810566613769975218,9810637029179024904,17447511037920465376,17703686083518310941,144762809050369053,1306690180552019232,153155703928922706,5561013162033164866,9261690437486387230,180713696973555200,2314885539372868816,131661]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_69 : List (List Nat) := [[w2,w4,w1,w18,w24,w48,w89],[w95,w2,w4,w1,w18,w24,w48],[w53,w2,w4,w1,w18,w24,w48],[w53,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_69 : LevelN true s15_T 7 s15_d_7_69 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 244 [16112394029654608651,12302157061688417969,16094543468138316255,12691182096394094785,8228729706962010115,12667499867759706146,12370098577872759591,13453574024926835167,2158825131412033780,1210377592864768668,2159195285584281680,612604450541928636,49735448691892326,13374316473702625759,11578053011828973045,2163328711605207519,16094525870338670651,1153021826548369857,12978821840536358912,6919787459018890758,13339110818856306182,11797775209713392531,65481133645915]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_70 : List (List Nat) := [[w88,w2,w4,w1,w18,w48],[w2,w4,w1,w18,w48,w134],[w135,w2,w4,w1,w18,w48],[w105,w2,w4,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_70 : LevelN true s15_T 7 s15_d_7_70 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 265 [2159127169976152757,6755926599850440140,17014019617610992427,1231198509124511313,1518083958461587221,16073662706681073963,12735143864804532161,2159675793868527792,6560357832283216653,18293996966424731403,16076959094445046813,13453045793121488737,10511139211633430986,2160244252760543518,15065581859484070221,3110669213269692690,12877331418479102837,16336475454228353968,1247867981452610544,9015627978462286101,3137628712552255967,12732111190450052593,13452456397997019824,1231471812582397264,9804725259921854779,11957586060737122689,9015631276305938913,16220847783074025951,16073729412871341489,2160832678466756497,17969535965]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_71 : List (List Nat) := [[w2,w128,w4,w1,w18,w48],[w2,w4,w1,w18,w48,w68],[w90,w2,w4,w1,w18,w48],[w153,w2,w4,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_71 : LevelN true s15_T 7 s15_d_7_71 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 276 [12270935082305787767,13092282833647131467,4500706614158630389,9765888585083877179,16081922933952116583,6605174998537502673,7797743121191380154,13308639039758495603,14464076252471407048,16100803160451496113,16102399703864783457,15543829706552344529,16275935917490445819,16275846454948051632,7812676298515281602,13649340872873962555,6781841933322018668,4268980209277695767,10511255808453244791,11869086992152577908,15122941910427612346,2158041970901695152,5452253372645631943,3113065128664910762,14081749099983483275,4170860385864496838,10048430063537587638,10055161977889393436,3978709662120565595,8605313955965826924,11664100993497883103,17704601072547794417,14414304876932637]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_72 : List (List Nat) := [[w2,w4,w50,w1,w18,w48],[w2,w4,w1,w18,w48,w89],[w95,w2,w4,w1,w18,w48],[w53,w2,w4,w1,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_72 : LevelN true s15_T 7 s15_d_7_72 := levelStep_fast (nl := 403) (nx := s15_x_6) (decHints s15_P 304 [2157983209709420363,12948431858262995406,2158830443432922403,13169852582997385021,17632915673999393396,1017239235252590365,5576244611714800459,13142863637432492511,17641340670807618485,2158266218775198237,12835887153982337551,12745380462626288624,2157429489602179251,725276009261894605,16275915295181486752,12683181956188014506,4268021693180784643,17357910903856235440,2157983141363169821,5436455181555409183,5615458712555012716,4308288964989673420,12948495192244046606,2098110948876143651,12847445022171179947,2158555406841199812,3228168656504275646,2472227645194953183,12034375428560595714,8339042556748721211,6585951759469310431,814372371358580744,4255350792734684815,12733032802381662987,11797922150233530277,12683743736532695643,4277012525517250035,339804742576]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_d_7 : List (List Nat) := ((((((s15_d_7_0 ++ s15_d_7_1) ++ (s15_d_7_2 ++ s15_d_7_3)) ++ ((s15_d_7_4 ++ s15_d_7_5) ++ (s15_d_7_6 ++ (s15_d_7_7 ++ s15_d_7_8)))) ++ (((s15_d_7_9 ++ s15_d_7_10) ++ (s15_d_7_11 ++ s15_d_7_12)) ++ ((s15_d_7_13 ++ s15_d_7_14) ++ (s15_d_7_15 ++ (s15_d_7_16 ++ s15_d_7_17))))) ++ ((((s15_d_7_18 ++ s15_d_7_19) ++ (s15_d_7_20 ++ s15_d_7_21)) ++ ((s15_d_7_22 ++ s15_d_7_23) ++ (s15_d_7_24 ++ (s15_d_7_25 ++ s15_d_7_26)))) ++ (((s15_d_7_27 ++ s15_d_7_28) ++ (s15_d_7_29 ++ s15_d_7_30)) ++ ((s15_d_7_31 ++ s15_d_7_32) ++ (s15_d_7_33 ++ (s15_d_7_34 ++ s15_d_7_35)))))) ++ (((((s15_d_7_36 ++ s15_d_7_37) ++ (s15_d_7_38 ++ s15_d_7_39)) ++ ((s15_d_7_40 ++ s15_d_7_41) ++ (s15_d_7_42 ++ (s15_d_7_43 ++ s15_d_7_44)))) ++ (((s15_d_7_45 ++ s15_d_7_46) ++ (s15_d_7_47 ++ s15_d_7_48)) ++ ((s15_d_7_49 ++ s15_d_7_50) ++ (s15_d_7_51 ++ (s15_d_7_52 ++ s15_d_7_53))))) ++ ((((s15_d_7_54 ++ s15_d_7_55) ++ (s15_d_7_56 ++ s15_d_7_57)) ++ ((s15_d_7_58 ++ s15_d_7_59) ++ (s15_d_7_60 ++ (s15_d_7_61 ++ s15_d_7_62)))) ++ (((s15_d_7_63 ++ s15_d_7_64) ++ (s15_d_7_65 ++ (s15_d_7_66 ++ s15_d_7_67))) ++ ((s15_d_7_68 ++ s15_d_7_69) ++ (s15_d_7_70 ++ (s15_d_7_71 ++ s15_d_7_72)))))))
set_option maxRecDepth 16384 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_7_0 s15_l_7_1) (LevelN_append s15_l_7_2 s15_l_7_3)) (LevelN_append (LevelN_append s15_l_7_4 s15_l_7_5) (LevelN_append s15_l_7_6 (LevelN_append s15_l_7_7 s15_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append s15_l_7_9 s15_l_7_10) (LevelN_append s15_l_7_11 s15_l_7_12)) (LevelN_append (LevelN_append s15_l_7_13 s15_l_7_14) (LevelN_append s15_l_7_15 (LevelN_append s15_l_7_16 s15_l_7_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_7_18 s15_l_7_19) (LevelN_append s15_l_7_20 s15_l_7_21)) (LevelN_append (LevelN_append s15_l_7_22 s15_l_7_23) (LevelN_append s15_l_7_24 (LevelN_append s15_l_7_25 s15_l_7_26)))) (LevelN_append (LevelN_append (LevelN_append s15_l_7_27 s15_l_7_28) (LevelN_append s15_l_7_29 s15_l_7_30)) (LevelN_append (LevelN_append s15_l_7_31 s15_l_7_32) (LevelN_append s15_l_7_33 (LevelN_append s15_l_7_34 s15_l_7_35)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_7_36 s15_l_7_37) (LevelN_append s15_l_7_38 s15_l_7_39)) (LevelN_append (LevelN_append s15_l_7_40 s15_l_7_41) (LevelN_append s15_l_7_42 (LevelN_append s15_l_7_43 s15_l_7_44)))) (LevelN_append (LevelN_append (LevelN_append s15_l_7_45 s15_l_7_46) (LevelN_append s15_l_7_47 s15_l_7_48)) (LevelN_append (LevelN_append s15_l_7_49 s15_l_7_50) (LevelN_append s15_l_7_51 (LevelN_append s15_l_7_52 s15_l_7_53))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_7_54 s15_l_7_55) (LevelN_append s15_l_7_56 s15_l_7_57)) (LevelN_append (LevelN_append s15_l_7_58 s15_l_7_59) (LevelN_append s15_l_7_60 (LevelN_append s15_l_7_61 s15_l_7_62)))) (LevelN_append (LevelN_append (LevelN_append s15_l_7_63 s15_l_7_64) (LevelN_append s15_l_7_65 (LevelN_append s15_l_7_66 s15_l_7_67))) (LevelN_append (LevelN_append s15_l_7_68 s15_l_7_69) (LevelN_append s15_l_7_70 (LevelN_append s15_l_7_71 s15_l_7_72)))))))
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 260 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := [[w0,w2,w4,w1,w18,w24],[w2,w4,w27,w1,w18,w24],[w3,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelN true s15_T 8 s15_d_8_0 := levelStep_fast (nl := 260) (nx := s15_x_7) (decHints s15_P 246 [17777594952546105013,17489232598683530432,5201473042311984242,5095096347056942187,14106728947917960555,10517792353224410450,4335918274853501756,3183143178844556251,17778328055437195807,14318827138821876513,1526458525298728724,11212609900121501457,13381060431183459179,6629847974413455606,17359601066934508443,2241017322365263762,1736752531142723102,13916107411411825951,13097863828614295317,10950988149988996790,16081055780701845939,1005305156307988864,7753851336876733224,13510616912590454095,6195717907594987982,4164056603638590459,15563800188978967403,17870212671339232156,1043672449167]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := [[w7,w2,w4,w1,w18,w24],[w23,w2,w4,w1,w18,w24],[w2,w4,w1,w8,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelN true s15_T 8 s15_d_8_1 := levelStep_fast (nl := 260) (nx := s15_x_7) (decHints s15_P 234 [17777594952546105009,7778108377589527627,15471126919508268724,13167768208277943438,7728542130815192092,12971483706025528911,13555507999362429974,18396956936224297419,3008129626535809299,12869332776419052395,18099723426797583545,15158886070506709560,14231997089095778917,429473590729755476,17448442892089930482,14649186103837051699,16311243668683276893,2215136760987347186,13783545599036931103,1365592415990472460,16999682026123624929,16963663074382352235,12689963638878814107,4895435195822377934,17420750608797089595,9270924144969539736,129674027955184]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_2 : List (List Nat) := [[w9,w2,w4,w1,w18,w24],[w28,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w33,w24],[w20,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_2 : LevelN true s15_T 8 s15_d_8_2 := levelStep_fast (nl := 260) (nx := s15_x_7) (decHints s15_P 281 [12725849194651125237,3125512385100952777,1004443900484455311,17721933662805946571,10365955864517758135,13548323553202788604,13568357545783855711,4468609306396508285,1365124983136058463,13599096932024393935,17503505357232353062,10660719667284435331,1365068915036769154,3292450056476331995,13741077018402667698,3323976426930942508,3103737084569317535,3342567155964777137,16944510686054232365,12877675464171368934,17488011909926925017,15104839520920727971,16587591281859839730,7499512814553367251,17684256629582116198,17746981694991692069,6349019211659499058,7377792731328893265,2190101533424555285,15275564653265679557,534873530918501]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_3 : List (List Nat) := [[w2,w4,w1,w18,w24,w126],[w132,w2,w4,w1,w18,w24],[w2,w60,w4,w1,w18,w24],[w2,w4,w1,w10,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_3 : LevelN true s15_T 8 s15_d_8_3 := levelStep_fast (nl := 260) (nx := s15_x_7) (decHints s15_P 296 [16425164600616752405,16942182738558382824,7717394510969839423,17662697342589934005,1005872756760346125,12966252041131231374,13080861521221382497,3888131830072325318,7303991668298272731,16426988201489911595,3124853670089673816,13303501968808379061,16729488282269044157,2662727079157412529,14336848565268859016,7730064383790641003,6898595660519210766,9723988601383914538,7249505839201134751,11468494020008267643,7731448469025614666,10118262286708328114,18141104806474675892,17447684869991297692,12992648317081285280,14627915773951318838,12464197611891302299,7714031402795920301,11212619140026834795,15471747097618199469,17562262194758892298,216699489799397564,69507474016489224]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_4 : List (List Nat) := [[w11,w2,w4,w1,w18,w24],[w22,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w29,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_4 : LevelN true s15_T 8 s15_d_8_4 := levelStep_fast (nl := 260) (nx := s15_x_7) (decHints s15_P 224 [15922114416958944948,11473875094334781108,7732345244683692879,18209940517405766784,15791573974248259672,16622904150930681869,15007880777389312752,580682979826839296,17297546557792980736,17994610585726726730,7091879865178333469,2893032362777632667,12914387953074775471,15334389298034845369,13166752258312694561,2545930966805580534,16293227139698735539,12934093859170885106,5542607346333883191,4157844031074854635,17848694321317903259,7399949217075273485,4328486436763460398,8859654818608296859,4049833838887506399,562676233115]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_5 : List (List Nat) := [[w43,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w24,w67],[w87,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_5 : LevelN true s15_T 8 s15_d_8_5 := levelStep_fast (nl := 260) (nx := s15_x_7) (decHints s15_P 220 [7730621252728055476,7740357791335427854,5074259903588813743,17776978587311994552,7835080056840154064,13165214771101777182,5072860117809982278,4452859627274753131,5515773419908936678,16770645162784935147,11212619140413913521,3941686573388079583,3352562583532191131,17992417886512447421,13381209602794439197,17910571487352462841,17993632803976677594,3593651176191038237,7730578513508657986,3910586686206438131,2248570240464801711,17851349506977084464,3762392581933539126,13296996133873336959,9836071861463333831]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_6 : List (List Nat) := [[w2,w4,w1,w18,w58,w24],[w83,w2,w4,w1,w18,w24],[w2,w4,w1,w18,w24,w93],[w94,w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_6 : LevelN true s15_T 8 s15_d_8_6 := levelStep_fast (nl := 260) (nx := s15_x_7) (decHints s15_P 268 [305978399945727963,590499158363705307,17335232366317079599,13956374444483074820,13576956154964876907,7516259703930220699,8644209256039571502,15212579549384290783,16085492217558539760,12827410571263422257,17430737311534527414,4746549099072333444,4263991302015465506,12029710961706513727,2413713053271075695,9580957599503688166,15848727512795194982,9492941979393196732,10804245389379498526,14388784343135034866,2787898622402790331,16741038639659745947,3593597798821666292,6061273933319972365,17335466039931057650,7712892215750726685,4746558994674755720,17374829660614919682,15272444985425972199,17374320847621318860,16107264942786792651,38433711866152257]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_7 : List (List Nat) := [[w2,w4,w1,w18,w24,w48],[w2,w4,w1,w18,w48],[w79,w2,w4,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_7 : LevelN true s15_T 8 s15_d_8_7 := levelStep_fast (nl := 260) (nx := s15_x_7) (decHints s15_P 141 [17766688433199315487,9668368470369918835,14131724444321959816,2160390695242514911,17388924849325096948,2190739393935626036,5899583621879756936,12993412257644672690,7379006593139285494,9850531237634898056,17893328488626541023,16079009526277198621,9685137125076236881,17383622962140280422,8006959644913590136,5899668361642631015,17559510751150153214,17393428453246756452,14059664518424765981,2158739207975990886,17764077672492818278,6907380809976270740,17794935019533231607,25337263279]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := (((s15_d_8_0 ++ s15_d_8_1) ++ (s15_d_8_2 ++ s15_d_8_3)) ++ ((s15_d_8_4 ++ s15_d_8_5) ++ (s15_d_8_6 ++ s15_d_8_7)))
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := (LevelN_append (LevelN_append (LevelN_append s15_l_8_0 s15_l_8_1) (LevelN_append s15_l_8_2 s15_l_8_3)) (LevelN_append (LevelN_append s15_l_8_4 s15_l_8_5) (LevelN_append s15_l_8_6 s15_l_8_7)))
def s15_x_8 := toC16 s15_d_8
theorem s15_n_8 : 27 = s15_d_8.length := rfl
def s15_d_9 : List (List Nat) := [[w2,w4,w1,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelN true s15_T 9 s15_d_9 := levelStep_fast (nl := 27) (nx := s15_x_8) (decHints s15_P 42 [17446807479620140047,7791109667643072401,2234345133318336760,16282874539530400253,17435798242070006319,14193212216512512287]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 10 := lowSearch s15_B s15_l_9 (by decide +kernel)

def stop_T : Nat := 452143671362976972
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,8,12),(3,4,12),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[2,5,4,3,0],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18374966859414961920,10,[4,5,0,2,1],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,8,[2,5,4,3,0],false),(18374966859414961920,10,[4,5,0,2,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[2,3,6,10,12,13,15,16,18,34,46,49,54],[0,4,5,8,19,20,22,28,35,47,48,51,53,55,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,1024,4096,8192,32768,65536,262144,17179869184,70368744177664,562949953421312,18014398509481984]
def stop_QM : List Nat := [1,16,32,256,524288,1048576,4194304,268435456,34359738368,140737488355328,281474976710656,2251799813685248,9007199254740992,36028797018963968,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 2 2 32767 13 15 32768 (ofL [35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0]]
def stop_d_10 : List (List Nat) := [[w2,w4,w1,w18,w24,w257]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 23 [1157442765640962049,686658949136]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17994600402346574643
def wit : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [12, 8]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 22) (p3 := 54) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127901__k13

theorem PEqualNP.Outside.V_meta_127901__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17994600402346574643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17994600402346574643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127901__k13.upper, PEqualNP.Outside.V_meta_127901__k13.lower⟩
