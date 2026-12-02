import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127814__k13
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


def w0 : Nat := 0xf0a0f0a

def w1 : Nat := 0xaaaaaaaa

def w2 : Nat := 0xffaaffaa

def w3 : Nat := 0xa000a000a000a

def w4 : Nat := 0xf0000000f0000

def w5 : Nat := 0x33ffff0030f0f0

def w6 : Nat := 0x55000000550000

def w7 : Nat := 0xaa000000aa0000

def w8 : Nat := 0xaa00aa00aa00aa

def w9 : Nat := 0xaa00aaaaaaaaaa

def w10 : Nat := 0xaaaaaa00aaaaaa

def w11 : Nat := 0xcc00cc00cc00cc

def w12 : Nat := 0xcccccc00cccccc

def w13 : Nat := 0xee00ee00ee00ee

def w14 : Nat := 0xf000f000f000f0

def w15 : Nat := 0xfa00fa00fa00fa

def w16 : Nat := 0xfc00fc00fc00fc

def w17 : Nat := 0xff000000ff0000

def w18 : Nat := 0xff0000ffff0000

def w19 : Nat := 0xff00ff00000000

def w20 : Nat := 0xffffff00000000

def w21 : Nat := 0xffffff00f0f0f0

def w22 : Nat := 0x202020202020202

def w23 : Nat := 0x2aa02aa02aa02aa

def w24 : Nat := 0x300030003000300

def w25 : Nat := 0x500050005000500

def w26 : Nat := 0x505000005050000

def w27 : Nat := 0x8aa08aa08aa08aa

def w28 : Nat := 0xa000a000a000a00

def w29 : Nat := 0xa0a00000a0a0000

def w30 : Nat := 0xa0a0a0a00000000

def w31 : Nat := 0xa0a0a0a0a0a0a0a

def w32 : Nat := 0xc0c0c0c0c0c0c0c

def w33 : Nat := 0xe0e0e0e0e0e0e0e

def w34 : Nat := 0xf0000000f000000

def w35 : Nat := 0xf000f000f000f00

def w36 : Nat := 0xf0a0f0a00000000

def w37 : Nat := 0xf0a0f0a0f000f00

def w38 : Nat := 0xf0a0f0a0f0a0f0a

def w39 : Nat := 0xf0c0f0c0f0c0f0c

def w40 : Nat := 0xf0f00000f0f0000

def w41 : Nat := 0xf0f0f0f00000000

def w42 : Nat := 0x22002200aaaaaaaa

def w43 : Nat := 0x2222222222222222

def w44 : Nat := 0x22222222aaaaaaaa

def w45 : Nat := 0x2222aaaa2222aaaa

def w46 : Nat := 0x22aa22aa22aa22aa

def w47 : Nat := 0x2a2a2a2a2a2a2a2a

def w48 : Nat := 0x3030303030303030

def w49 : Nat := 0x3232323232323232

def w50 : Nat := 0x3300330033003300

def w51 : Nat := 0x33003300bbaabbaa

def w52 : Nat := 0x33003300ff00ff00

def w53 : Nat := 0x3300ff003300ff00

def w54 : Nat := 0x3333000033330000

def w55 : Nat := 0x3333333300000000

def w56 : Nat := 0x3333ffff00000000

def w57 : Nat := 0x3333ffff3030f0f0

def w58 : Nat := 0x33cc33cc33cc33cc

def w59 : Nat := 0x4444444444444444

def w60 : Nat := 0x444444444c4c4c4c

def w61 : Nat := 0x4c4c4c4c4c4c4c4c

def w62 : Nat := 0x5050505050505050

def w63 : Nat := 0x5454545454545454

def w64 : Nat := 0x5500000055000000

def w65 : Nat := 0x5500550055005500

def w66 : Nat := 0x550055005f005f00

def w67 : Nat := 0x55005500ff00ff00

def w68 : Nat := 0x55005500ffaaffaa

def w69 : Nat := 0x5500ff005500ff00

def w70 : Nat := 0x5544554455445544

def w71 : Nat := 0x5544ffcc5544ffcc

def w72 : Nat := 0x5550555055505550

def w73 : Nat := 0x5550fff05550fff0

def w74 : Nat := 0x5555000055550000

def w75 : Nat := 0x555500005f5f0000

def w76 : Nat := 0x55550000ffff0000

def w77 : Nat := 0x5555555500000000

def w78 : Nat := 0x55ff000055ff0000

def w79 : Nat := 0x7700770077007700

def w80 : Nat := 0x7755330077553300

def w81 : Nat := 0x88880000aaaaaaaa

def w82 : Nat := 0x8888888888888888

def w83 : Nat := 0x88888888aaaaaaaa

def w84 : Nat := 0x88aa88aa88aa88aa

def w85 : Nat := 0xa0a0a0a0a0a0a0a0

def w86 : Nat := 0xa0a0aaaaa0a0aaaa

def w87 : Nat := 0xa0aaa0aaa0aaa0aa

def w88 : Nat := 0xa2a2a2a2a2a2a2a2

def w89 : Nat := 0xa8a8a8a8a8a8a8a8

def w90 : Nat := 0xaa000000aa000000

def w91 : Nat := 0xaa000000aaaaaaaa

def w92 : Nat := 0xaa00aa00aa00aa00

def w93 : Nat := 0xaa00aa00aaaaaaaa

def w94 : Nat := 0xaa00aa00ff00ff00

def w95 : Nat := 0xaa00aaaaaa00aaaa

def w96 : Nat := 0xaa00ff00aa00ff00

def w97 : Nat := 0xaa22aa22aa22aa22

def w98 : Nat := 0xaa88aa88aa88aa88

def w99 : Nat := 0xaa88ffccaa88ffcc

def w100 : Nat := 0xaaa0aaa0aaa0aaa0

def w101 : Nat := 0xaaa8aaa8aaa8aaa8

def w102 : Nat := 0xaaaa0000aaaa0000

def w103 : Nat := 0xaaaa0000ffff0000

def w104 : Nat := 0xaaaaaaaa00000000

def w105 : Nat := 0xaaaaaaaaa0a0a0a0

def w106 : Nat := 0xaaaaaaaaaaaaaaaa

def w107 : Nat := 0xaaaaffff00000000

def w108 : Nat := 0xaaaaffffa0a0f0f0

def w109 : Nat := 0xaaeeaaeeaaeeaaee

def w110 : Nat := 0xaaff0000aaff0000

def w111 : Nat := 0xaaffaaaaaaffaaaa

def w112 : Nat := 0xaaffaaff00000000

def w113 : Nat := 0xaaffaaffa0f0a0f0

def w114 : Nat := 0xaaffaaffaaaaaaaa

def w115 : Nat := 0xaeaeaeaeaeaeaeae

def w116 : Nat := 0xafaa0f00afaa0f00

def w117 : Nat := 0xafaaafaaafaaafaa

def w118 : Nat := 0xafafaaaaafafaaaa

def w119 : Nat := 0xb0b0b0b0b0b0b0b0

def w120 : Nat := 0xbb00bb00bb00bb00

def w121 : Nat := 0xbbaa3300bbaa3300

def w122 : Nat := 0xbbaabbaab3a0b3a0

def w123 : Nat := 0xbbaabbaabbaabbaa

def w124 : Nat := 0xbbbbbbbb00000000

def w125 : Nat := 0xbbbbbbbbaaaaaaaa

def w126 : Nat := 0xbbbbbbbbb0b0b0b0

def w127 : Nat := 0xc0c0c0c0c0c0c0c0

def w128 : Nat := 0xc8c8c8c8c8c8c8c8

def w129 : Nat := 0xcc00cc00cc00cc00

def w130 : Nat := 0xcc00cc00ff00ff00

def w131 : Nat := 0xcccc0000cccc0000

def w132 : Nat := 0xcccc0000eeeeaaaa

def w133 : Nat := 0xcccc0000ffff0000

def w134 : Nat := 0xcccccccc00000000

def w135 : Nat := 0xcccccccccccccccc

def w136 : Nat := 0xccee00aaccee00aa

def w137 : Nat := 0xccff0000ccff0000

def w138 : Nat := 0xccffccff00000000

def w139 : Nat := 0xccffccffc0f0c0f0

def w140 : Nat := 0xcf00cf00cf00cf00

def w141 : Nat := 0xcfcccfcccfcccfcc

def w142 : Nat := 0xdcdcdcdcdcdcdcdc

def w143 : Nat := 0xdd00dd00dd00dd00

def w144 : Nat := 0xdddd0000dddd0000

def w145 : Nat := 0xe0e0e0e0e0e0e0e0

def w146 : Nat := 0xeaeaeaeaeaeaeaea

def w147 : Nat := 0xecececececececec

def w148 : Nat := 0xeceea0aaeceea0aa

def w149 : Nat := 0xee00ee00ee00ee00

def w150 : Nat := 0xee02ee02ee02ee02

def w151 : Nat := 0xeeaaeeaaeeaaeeaa

def w152 : Nat := 0xeeccaa00eeccaa00

def w153 : Nat := 0xeeee0000eeee0000

def w154 : Nat := 0xeeeeaaaaececa0a0

def w155 : Nat := 0xeeeeaaaaeeeeaaaa

def w156 : Nat := 0xeeeeeeee00000000

def w157 : Nat := 0xeeeeeeeeaaaaaaaa

def w158 : Nat := 0xeeeeeeeee0e0e0e0

def w159 : Nat := 0xeeeeeeeeecececec

def w160 : Nat := 0xeeeeeeeeeeeeeeee

def w161 : Nat := 0xf000f000f000f000

def w162 : Nat := 0xf000ff00f000ff00

def w163 : Nat := 0xf0a0f0a0f0a0f0a0

def w164 : Nat := 0xf0f0f0f0f0f0f0f0

def w165 : Nat := 0xf0f5f0f0f0f5f0f0

def w166 : Nat := 0xf0faf0faf0faf0fa

def w167 : Nat := 0xf0fcf0fcf0fcf0fc

def w168 : Nat := 0xf0ff0000f0ff0000

def w169 : Nat := 0xf0fff0f0f0fff0f0

def w170 : Nat := 0xf0fff0fff0f0f0f0

def w171 : Nat := 0xf0fffffff0f0f0f0

def w172 : Nat := 0xf2f2f2f2f2f2f2f2

def w173 : Nat := 0xf300f300f300f300

def w174 : Nat := 0xf3f0f3f0f3f0f3f0

def w175 : Nat := 0xf3f3fffff0f0f0f0

def w176 : Nat := 0xf4f4f4f4f4f4f4f4

def w177 : Nat := 0xf500f500f500f500

def w178 : Nat := 0xf5f0f5f0f5f0f5f0

def w179 : Nat := 0xf5f50000f5f50000

def w180 : Nat := 0xf5f5f0f0f5f5f0f0

def w181 : Nat := 0xf8f8f8f8f8f8f8f8

def w182 : Nat := 0xfa00fa00fa00fa00

def w183 : Nat := 0xfaf0f0f0faf0f0f0

def w184 : Nat := 0xfaf0faf0faf0faf0

def w185 : Nat := 0xfafa0000fafa0000

def w186 : Nat := 0xfafaf0f0fafaf0f0

def w187 : Nat := 0xfafafafa00000000

def w188 : Nat := 0xfafafafaf0f0f0f0

def w189 : Nat := 0xfafafafafafafafa

def w190 : Nat := 0xfafafffff0f0f0f0

def w191 : Nat := 0xfafffafff0f0f0f0

def w192 : Nat := 0xfbfbfbfbf0f0f0f0

def w193 : Nat := 0xfc00fc00fc00fc00

def w194 : Nat := 0xfcccfcccfcccfccc

def w195 : Nat := 0xfcf0fcf0fcf0fcf0

def w196 : Nat := 0xfcfc0000fcfc0000

def w197 : Nat := 0xfcfcf0f0fcfcf0f0

def w198 : Nat := 0xfcfcfcfcfcfcfcfc

def w199 : Nat := 0xfcfffcfff0f0f0f0

def w200 : Nat := 0xfefefefef0f0f0f0

def w201 : Nat := 0xff000000ff000000

def w202 : Nat := 0xff000000ffaaaaaa

def w203 : Nat := 0xff000000ffff0000

def w204 : Nat := 0xff00ff0000000000

def w205 : Nat := 0xff00ff00ff00ff00

def w206 : Nat := 0xff0aff0aff0aff0a

def w207 : Nat := 0xff0cff0cff0cff0c

def w208 : Nat := 0xff0fff00ff0fff00

def w209 : Nat := 0xff22ff22ff22ff22

def w210 : Nat := 0xff33ff33ff00ff00

def w211 : Nat := 0xff44ff44ff44ff44

def w212 : Nat := 0xff550000ff550000

def w213 : Nat := 0xff55ff00ff55ff00

def w214 : Nat := 0xff55ff55ff00ff00

def w215 : Nat := 0xff88ff88ff88ff88

def w216 : Nat := 0xffa0ffa0ffa0ffa0

def w217 : Nat := 0xffaa0000ffaa0000

def w218 : Nat := 0xffaaaaaaff000000

def w219 : Nat := 0xffaaaaaaffa0a0a0

def w220 : Nat := 0xffaaaaaaffaaaaaa

def w221 : Nat := 0xffaaff00ffaaff00

def w222 : Nat := 0xffaaffaa00000000

def w223 : Nat := 0xffaaffaa55005500

def w224 : Nat := 0xffaaffaaaaaaaaaa

def w225 : Nat := 0xffaaffaaf0a0f0a0

def w226 : Nat := 0xffaaffaaff00ff00

def w227 : Nat := 0xffaaffaaffa0ffa0

def w228 : Nat := 0xffaaffaaffaaffaa

def w229 : Nat := 0xffcc0000ffcc0000

def w230 : Nat := 0xffccccccffcccccc

def w231 : Nat := 0xffccff00ffccff00

def w232 : Nat := 0xffccffccff00ff00

def w233 : Nat := 0xffccffccffccffcc

def w234 : Nat := 0xfff00000fff00000

def w235 : Nat := 0xfff0f0f0fff0f0f0

def w236 : Nat := 0xfff0fff0fff0fff0

def w237 : Nat := 0xfffafffaf0f0f0f0

def w238 : Nat := 0xfffafffafffafffa

def w239 : Nat := 0xfffcfffcfffcfffc

def w240 : Nat := 0xffff000000000000

def w241 : Nat := 0xffff0000ffff0000

def w242 : Nat := 0xffffffff00000000

def w243 : Nat := 0xffffffff55005500

def w244 : Nat := 0xffffffff55550000

def w245 : Nat := 0xfffffffff0f0f0f0

def w246 : Nat := 0xffffffffff000000

def w247 : Nat := 0xffffffffffcc0000

def n4_T : Nat := 0x2e2e2e2e2e2e2e2e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,32]
def n4_QM : List Nat := [1,16,64,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_d2_0 : List (List Nat) := [[w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 1 = n4_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 :=
  lowSearch n4_B n4_l2 (by decide +kernel)

def n7_T : Nat := 0xacacacacacacacac
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,32,0x80]
def n7_QM : List Nat := [1,2,16,64]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d2_0 : List (List Nat) := [[w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 1 = n7_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 3 :=
  lowSearch n7_B n7_l2 (by decide +kernel)

def n9_T : Nat := 0x8b808b808b808b8
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n9_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n9_B n7_B n7_L (by decide +kernel)
def n9_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xff,3,[0,2,1],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n9_s0
  · exact n9_s1
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [8,16,32,0x80,0x800]
def n9_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d3_0 : List (List Nat) := [[w82,w135,w164,w205],[w14,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 2 = n9_d3.length := by decide +kernel
def n9_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 :=
  levelStep_fast (nl := 2) (nx := n9_x3) (hintWords 4 32 [0xd2]) n9_cfg n9_l3 n9_len3 rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
def n9_x4 := toC16 n9_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len4 : 1 = n9_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 :=
  lowSearch n9_B n9_l4 (by decide +kernel)

def n12_T : Nat := 0x1a1a1a1a1a1a1a1a
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,16]
def n12_QM : List Nat := [1,4,32,64,0x80]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 31 3 5 32 0x421 0x7fff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d1_0 : List (List Nat) := [[w106,w119],[w146,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1_0 : LevelN true n12_T 1 n12_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_d1 : List (List Nat) := n12_d1_0
theorem n12_l1 : LevelN true n12_T 1 n12_d1 := n12_l1_0
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 2 = n12_d1.length := by decide +kernel
def n12_d2_0 : List (List Nat) := [[w106,w160,w164],[w59,w106,w164],[w106,w127,w164],[w48,w106,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2_0 : LevelN true n12_T 2 n12_d2_0 :=
  levelStep_fast (nl := 2) (nx := n12_x1) (hintWords 2 64 [2]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_d2 : List (List Nat) := n12_d2_0
theorem n12_l2 : LevelN true n12_T 2 n12_d2 := n12_l2_0
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 4 = n12_d2.length := by decide +kernel
def n12_d3_0 : List (List Nat) := [[w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 4) (nx := n12_x2) (hintWords 4 32 [0xe4]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)

def n16_T : Nat := 0xeac8eac8eac8eac8
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n16_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d3_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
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

def n17_T : Nat := 0x3e3e3e3e3e3e3e3e
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,16,32]
def n17_QM : List Nat := [1,64,0x80]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 7 5 3 8 0x1249 0x7fff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d1_0 : List (List Nat) := [[w135,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l1_0 : LevelN true n17_T 1 n17_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n17_cfg (LevelN_nil true n17_T 0) rfl rfl (by decide +kernel)
def n17_d1 : List (List Nat) := n17_d1_0
theorem n17_l1 : LevelN true n17_T 1 n17_d1 := n17_l1_0
def n17_x1 := toC16 n17_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len1 : 1 = n17_d1.length := by decide +kernel
def n17_d2_0 : List (List Nat) := [[w135,w160,w164],[w31,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2_0 : LevelN true n17_T 2 n17_d2_0 :=
  levelStep_fast (nl := 1) (nx := n17_x1) (hintWords 2 64 [1]) n17_cfg n17_l1 n17_len1 rfl (by decide +kernel)
def n17_d2 : List (List Nat) := n17_d2_0
theorem n17_l2 : LevelN true n17_T 2 n17_d2 := n17_l2_0
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 2 = n17_d2.length := by decide +kernel
def n17_d3_0 : List (List Nat) := [[w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 2) (nx := n17_x2) (hintWords 4 32 [0x6c]) n17_cfg n17_l2 n17_len2 rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)

def n19_T : Nat := 0x3ee03ee03ee03ee
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n19_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n19_B n17_B n17_L (by decide +kernel)
def n19_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n19_s0
  · exact n19_s1
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200]
def n19_QM : List Nat := [1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xf090]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)

def n20_T : Nat := 0x2e002e002e002e
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,32]
def n20_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d3_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n21_T : Nat := 0x2ae02ae02ae02ae
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n21_B n4_B n4_L (by decide +kernel)
def n21_Z : List SliceD := [(0xf0f,3,[0,1,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,32,0x80,0x200]
def n21_QM : List Nat := [1,16,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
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

def n22_T : Nat := 0xbfa0bfa0bfa0bfa
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n22_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n22_B n4_B n4_L (by decide +kernel)
def n22_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n22_s0
  · exact n22_s1
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x800]
def n22_QM : List Nat := [1,4,0x400,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)

def n27_T : Nat := 0x2c2c2c2c2c2c2c2c
def n27_R : List Nat := [0,1,2]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,32]
def n27_QM : List Nat := [1,2,16,64,0x80]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 31 3 5 32 0x421 0x7fff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d1_0 : List (List Nat) := [[w135,w145],[w142,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l1_0 : LevelN true n27_T 1 n27_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 0) rfl rfl (by decide +kernel)
def n27_d1 : List (List Nat) := n27_d1_0
theorem n27_l1 : LevelN true n27_T 1 n27_d1 := n27_l1_0
def n27_x1 := toC16 n27_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len1 : 2 = n27_d1.length := by decide +kernel
def n27_d2_0 : List (List Nat) := [[w135,w160,w164],[w43,w135,w164],[w85,w135,w164],[w62,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2_0 : LevelN true n27_T 2 n27_d2_0 :=
  levelStep_fast (nl := 2) (nx := n27_x1) (hintWords 2 64 [2]) n27_cfg n27_l1 n27_len1 rfl (by decide +kernel)
def n27_d2 : List (List Nat) := n27_d2_0
theorem n27_l2 : LevelN true n27_T 2 n27_d2 := n27_l2_0
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 4 = n27_d2.length := by decide +kernel
def n27_d3_0 : List (List Nat) := [[w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 4) (nx := n27_x2) (hintWords 4 32 [0xe4]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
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

def n28_T : Nat := 0x1818181818181818
def n28_R : List Nat := [0,1,2]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,16]
def n28_QM : List Nat := [1,2,4,32,64,0x80]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 63 2 6 64 65 0xfff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d2_0 : List (List Nat) := [[w82,w160,w164],[w106,w135,w172],[w106,w119,w135],[w106,w147,w164],[w47,w135,w164],[w89,w135,w164],[w49,w106,w164],[w31,w62,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l2_0 : LevelN true n28_T 2 n28_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 1) rfl rfl (by decide +kernel)
def n28_d2 : List (List Nat) := n28_d2_0
theorem n28_l2 : LevelN true n28_T 2 n28_d2 := n28_l2_0
def n28_x2 := toC16 n28_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len2 : 8 = n28_d2.length := by decide +kernel
def n28_d3_0 : List (List Nat) := [[w82,w106,w135,w164],[w106,w135,w160,w164],[w43,w106,w135,w164],[w85,w106,w135,w164],[w106,w135,w164,w189],[w31,w106,w135,w164],[w48,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 8) (nx := n28_x2) (hintWords 16 16 [0xf76dc3a100]) n28_cfg n28_l2 n28_len2 rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 7 = n28_d3.length := by decide +kernel
def n28_d4_0 : List (List Nat) := [[w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 7) (nx := n28_x3) (hintWords 16 16 [0x6cbad5439210]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_d4 : List (List Nat) := n28_d4_0
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := n28_l4_0
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)

def n29_T : Nat := 0x7a007a007a007a0
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n29_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n29_B n28_B n28_L (by decide +kernel)
def n29_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0xcccc,5,[0,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n29_s0
  · exact n29_s1
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [32,0x80,0x100,0x200,0x400]
def n29_QM : List Nat := [1,2,4,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 6 6 2047 5 11 2048 0x100200400801 0x7fffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d5_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1249240000000000,0x58d1249]) n29_cfg (LevelN_nil true n29_T 4) rfl rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)

def n30_T : Nat := 0x6e6e6e6e6e6e6e6e
def n30_R : List Nat := [0,1,2]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,32,64]
def n30_QM : List Nat := [1,16,0x80]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 7 5 3 8 0x1249 0x7fff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d1_0 : List (List Nat) := [[w88,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l1_0 : LevelN true n30_T 1 n30_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 0) rfl rfl (by decide +kernel)
def n30_d1 : List (List Nat) := n30_d1_0
theorem n30_l1 : LevelN true n30_T 1 n30_d1 := n30_l1_0
def n30_x1 := toC16 n30_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len1 : 1 = n30_d1.length := by decide +kernel
def n30_d2_0 : List (List Nat) := [[w85,w106,w135],[w31,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l2_0 : LevelN true n30_T 2 n30_d2_0 :=
  levelStep_fast (nl := 1) (nx := n30_x1) (hintWords 2 64 [1]) n30_cfg n30_l1 n30_len1 rfl (by decide +kernel)
def n30_d2 : List (List Nat) := n30_d2_0
theorem n30_l2 : LevelN true n30_T 2 n30_d2 := n30_l2_0
def n30_x2 := toC16 n30_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len2 : 2 = n30_d2.length := by decide +kernel
def n30_d3_0 : List (List Nat) := [[w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 2) (nx := n30_x2) (hintWords 4 32 [0xe4]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)

def n31_T : Nat := 0x7aa07aa07aa07aa
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n31_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n31_B n30_B n30_L (by decide +kernel)
def n31_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,3,1],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n31_s0
  · exact n31_s1
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(1,[]),(1,[(2,1,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400]
def n31_QM : List Nat := [1,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xac24]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)

def n32_T : Nat := 0xaf80af80af80af8
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n32_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n32_B n4_B n4_L (by decide +kernel)
def n32_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n32_s0
  · exact n32_s1
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,1)]),(0,[(2,0,2)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [8,16,32,64,0x80,0x200,0x800]
def n32_QM : List Nat := [1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xd904]) n32_cfg (LevelN_nil true n32_T 3) rfl rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 1 = n32_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 5 :=
  lowSearch n32_B n32_l4 (by decide +kernel)

def n33_T : Nat := 0x3c803c803c803c8
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n33_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n33_B n12_B n12_L (by decide +kernel)
def n33_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,4,[1,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n33_s0
  · exact n33_s1
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [8,64,0x80,0x100,0x200]
def n33_QM : List Nat := [1,2,4,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 14 14 2047 5 11 2048 0x100200400801 0x7fffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d5_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x10000000010,0xdcba9876543201]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 1 = n33_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 :=
  lowSearch n33_B n33_l5 (by decide +kernel)

def n34_T : Nat := 0x2cec2cec2cec2cec
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n34_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n34_B n4_B n4_L (by decide +kernel)
def n34_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n34_s0
  · exact n34_s1
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n34_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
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

def n36_T : Nat := 0x606060606060606
def n36_R : List Nat := [0,1,2]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4]
def n36_QM : List Nat := [1,8,16,32,64,0x80]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 63 2 6 64 65 0xfff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d1_0 : List (List Nat) := [[w189,w198],[w31,w32]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l1_0 : LevelN true n36_T 1 n36_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 0) rfl rfl (by decide +kernel)
def n36_d1 : List (List Nat) := n36_d1_0
theorem n36_l1 : LevelN true n36_T 1 n36_d1 := n36_l1_0
def n36_x1 := toC16 n36_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len1 : 2 = n36_d1.length := by decide +kernel
def n36_d2_0 : List (List Nat) := [[w106,w164,w198],[w31,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2_0 : LevelN true n36_T 2 n36_d2_0 :=
  levelStep_fast (nl := 2) (nx := n36_x1) (hintWords 2 64 [2]) n36_cfg n36_l1 n36_len1 rfl (by decide +kernel)
def n36_d2 : List (List Nat) := n36_d2_0
theorem n36_l2 : LevelN true n36_T 2 n36_d2 := n36_l2_0
def n36_x2 := toC16 n36_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len2 : 2 = n36_d2.length := by decide +kernel
def n36_d3_0 : List (List Nat) := [[w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 2) (nx := n36_x2) (hintWords 4 32 [0xc6]) n36_cfg n36_l2 n36_len2 rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 4 :=
  lowSearch n36_B n36_l3 (by decide +kernel)

def n37_T : Nat := 0x24a024a024a024a
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n37_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n37_B n27_B n27_L (by decide +kernel)
def n37_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff,4,[1,0,2],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n37_s0
  · exact n37_s1
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,8,64,0x200]
def n37_QM : List Nat := [1,4,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 2 2 4095 4 12 4096 0x1001001001 0xffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w61,w106,w164,w205],[w106,w135,w164,w216],[w106,w128,w164,w205],[w15,w106,w135,w164],[w31,w62,w135,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 5 = n37_d3.length := by decide +kernel
def n37_d4_0 : List (List Nat) := [[w85,w106,w135,w164,w205],[w106,w135,w164,w189,w205],[w31,w106,w135,w164,w205],[w62,w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 :=
  levelStep_fast (nl := 5) (nx := n37_x3) (hintWords 8 21 [0x36a442d0]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 4 = n37_d4.length := by decide +kernel
def n37_d5_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 :=
  levelStep_fast (nl := 4) (nx := n37_x4) (hintWords 8 21 [0x249b1a000,0x1248]) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 :=
  lowSearch n37_B n37_l5 (by decide +kernel)

def n38_T : Nat := 0x666066606660666
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n38_B n36_B n36_L (by decide +kernel)
def n38_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n38_s0
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,32,64,0x200,0x400]
def n38_QM : List Nat := [1,8,16,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)

def n39_T : Nat := 0x8a808a808a808a8
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [8,32,0x80,0x800]
def n39_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d3_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)

def n40_T : Nat := 0xef00ef00ef00ef0
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n40_B n27_B n27_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800]
def n40_QM : List Nat := [1,2,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)

def n41_T : Nat := 0x2c002c002c002c
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n41_B n36_B n36_L (by decide +kernel)
def n41_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [4,8,32]
def n41_QM : List Nat := [1,2,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n41_cfg (LevelN_nil true n41_T 3) rfl rfl (by decide +kernel)
def n41_d4 : List (List Nat) := n41_d4_0
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := n41_l4_0
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 1 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 5 :=
  lowSearch n41_B n41_l4 (by decide +kernel)

def n42_T : Nat := 0x2c3c2c002c3c2c
def n42_R : List Nat := [0,1,2,3,4]
def n42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x55555555,6,[1,3,2,4],false) :=
  mkSlice (w := 0) n42_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n42_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0x33333333,4,[2,0,3,4],false) :=
  mkSlice (w := 0) n42_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xf0f0f0f0,4,[0,3,4,1],false) :=
  mkSlice (w := 4) n42_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s4 : SliceProp true n42_R n42_T (0x55005500,4,[1,2,4],false) :=
  mkSlice (w := 8) n42_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s5 : SliceProp true n42_R n42_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n42_B n41_B n41_L (by decide +kernel)
def n42_Z : List SliceD := [(0x55555555,6,[1,3,2,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,4,[2,0,3,4],false),(0xf0f0f0f0,4,[0,3,4,1],false),(0x55005500,4,[1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
  · exact n42_s4
  · exact n42_s5
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(5,[]),(1,[]),(4,[]),(0,[(3,0,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[2,3,5,10,11,12,13,18,19,21],[0,1,4,6,7,8,9,14,15,16,17,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [4,8,32,0x400,0x800,0x1000,0x2000,0x40000,0x80000,0x200000]
def n42_QM : List Nat := [1,2,16,64,0x80,0x100,0x200,0x4000,0x8000,0x10000,0x20000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 6 6 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d6_0 : List (List Nat) := [[w106,w135,w164,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6_0 : LevelN true n42_T 6 n42_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x249c6db6c98c46d8,0x1451862084105042,0x124a2]) n42_cfg (LevelN_nil true n42_T 5) rfl rfl (by decide +kernel)
def n42_d6 : List (List Nat) := n42_d6_0
theorem n42_l6 : LevelN true n42_T 6 n42_d6 := n42_l6_0
def n42_x6 := toC16 n42_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len6 : 1 = n42_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 7 :=
  lowSearch n42_B n42_l6 (by decide +kernel)

def n43_T : Nat := 0x2ca02ca02ca02ca
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n43_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n43_B n7_B n7_L (by decide +kernel)
def n43_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xff,3,[1,0,2],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n43_s0
  · exact n43_s1
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,8,64,0x80,0x200]
def n43_QM : List Nat := [1,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d3_0 : List (List Nat) := [[w31,w135,w164,w205],[w11,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3_0 : LevelN true n43_T 3 n43_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_d3 : List (List Nat) := n43_d3_0
theorem n43_l3 : LevelN true n43_T 3 n43_d3 := n43_l3_0
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 2 = n43_d3.length := by decide +kernel
def n43_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 2) (nx := n43_x3) (hintWords 4 32 [0xd8]) n43_cfg n43_l3 n43_len3 rfl (by decide +kernel)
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

def n44_T : Nat := 0x6a6a6a6a6a6a6a6a
def n44_R : List Nat := [0,1,2]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,8,32,64]
def n44_QM : List Nat := [1,4,16,0x80]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 15 4 4 16 0x1111 0xffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d1_0 : List (List Nat) := [[w106,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l1_0 : LevelN true n44_T 1 n44_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n44_cfg (LevelN_nil true n44_T 0) rfl rfl (by decide +kernel)
def n44_d1 : List (List Nat) := n44_d1_0
theorem n44_l1 : LevelN true n44_T 1 n44_d1 := n44_l1_0
def n44_x1 := toC16 n44_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len1 : 1 = n44_d1.length := by decide +kernel
def n44_d2_0 : List (List Nat) := [[w106,w127,w135],[w106,w127],[w32,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l2_0 : LevelN true n44_T 2 n44_d2_0 :=
  levelStep_fast (nl := 1) (nx := n44_x1) (hintWords 2 64 [0]) n44_cfg n44_l1 n44_len1 rfl (by decide +kernel)
def n44_d2 : List (List Nat) := n44_d2_0
theorem n44_l2 : LevelN true n44_T 2 n44_d2 := n44_l2_0
def n44_x2 := toC16 n44_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len2 : 3 = n44_d2.length := by decide +kernel
def n44_d3_0 : List (List Nat) := [[w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 3) (nx := n44_x2) (hintWords 8 21 [0x5458]) n44_cfg n44_l2 n44_len2 rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 4 :=
  lowSearch n44_B n44_l3 (by decide +kernel)

def n45_T : Nat := 0x9898989898989898
def n45_R : List Nat := [0,1,2]
def n45_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
def n45_Z : List SliceD := []
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by simp [n45_Z]
def n45_C : List (Nat × List (Nat × Nat × Nat)) := []
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [8,16,0x80]
def n45_QM : List Nat := [1,2,4,32,64]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 0 0 31 3 5 32 0x421 0x7fff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d1_0 : List (List Nat) := [[w49,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l1_0 : LevelN true n45_T 1 n45_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n45_cfg (LevelN_nil true n45_T 0) rfl rfl (by decide +kernel)
def n45_d1 : List (List Nat) := n45_d1_0
theorem n45_l1 : LevelN true n45_T 1 n45_d1 := n45_l1_0
def n45_x1 := toC16 n45_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len1 : 1 = n45_d1.length := by decide +kernel
def n45_d2_0 : List (List Nat) := [[w106,w135,w189],[w48,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l2_0 : LevelN true n45_T 2 n45_d2_0 :=
  levelStep_fast (nl := 1) (nx := n45_x1) (hintWords 2 64 [0]) n45_cfg n45_l1 n45_len1 rfl (by decide +kernel)
def n45_d2 : List (List Nat) := n45_d2_0
theorem n45_l2 : LevelN true n45_T 2 n45_d2 := n45_l2_0
def n45_x2 := toC16 n45_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len2 : 2 = n45_d2.length := by decide +kernel
def n45_d3_0 : List (List Nat) := [[w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 2) (nx := n45_x2) (hintWords 4 32 [0x6c]) n45_cfg n45_l2 n45_len2 rfl (by decide +kernel)
def n45_d3 : List (List Nat) := n45_d3_0
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := n45_l3_0
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 4 :=
  lowSearch n45_B n45_l3 (by decide +kernel)

def n46_T : Nat := 0x1e1e1e1e1e1e1e1e
def n46_R : List Nat := [0,1,2]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
def n46_Z : List SliceD := []
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by simp [n46_Z]
def n46_C : List (Nat × List (Nat × Nat × Nat)) := []
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,4,8,16]
def n46_QM : List Nat := [1,32,64,0x80]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 0 0 15 4 4 16 0x1111 0xffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d1_0 : List (List Nat) := [[w160,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l1_0 : LevelN true n46_T 1 n46_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n46_cfg (LevelN_nil true n46_T 0) rfl rfl (by decide +kernel)
def n46_d1 : List (List Nat) := n46_d1_0
theorem n46_l1 : LevelN true n46_T 1 n46_d1 := n46_l1_0
def n46_x1 := toC16 n46_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len1 : 1 = n46_d1.length := by decide +kernel
def n46_d2_0 : List (List Nat) := [[w106,w160,w164],[w160,w164],[w43,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l2_0 : LevelN true n46_T 2 n46_d2_0 :=
  levelStep_fast (nl := 1) (nx := n46_x1) (hintWords 2 64 [0]) n46_cfg n46_l1 n46_len1 rfl (by decide +kernel)
def n46_d2 : List (List Nat) := n46_d2_0
theorem n46_l2 : LevelN true n46_T 2 n46_d2 := n46_l2_0
def n46_x2 := toC16 n46_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len2 : 3 = n46_d2.length := by decide +kernel
def n46_d3_0 : List (List Nat) := [[w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3_0 : LevelN true n46_T 3 n46_d3_0 :=
  levelStep_fast (nl := 3) (nx := n46_x2) (hintWords 8 21 [0x5458]) n46_cfg n46_l2 n46_len2 rfl (by decide +kernel)
def n46_d3 : List (List Nat) := n46_d3_0
theorem n46_l3 : LevelN true n46_T 3 n46_d3 := n46_l3_0
def n46_x3 := toC16 n46_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len3 : 1 = n46_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 4 :=
  lowSearch n46_B n46_l3 (by decide +kernel)

def n47_T : Nat := 0x1ef21ef21ef21ef2
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n47_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n47_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n47_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n47_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s4 : SliceProp true n47_R n47_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n47_B n46_B n46_L (by decide +kernel)
def n47_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,4,[0,2,3],false),(0xf0f,3,[3,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
  · exact n47_s4
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(4,[]),(1,[(1,0,2)]),(2,[(2,1,2)]),(4,[(1,0,1)]),(2,[(0,1,2)]),(0,[]),(4,[(2,0,1)]),(0,[(3,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[]],[1,4,5,6,7,9,10,11,12],[0,2,3,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n47_QM : List Nat := [1,4,8,0x100,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 11 11 127 9 7 128 0x102040810204081 0x7fffffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d2_0 : List (List Nat) := [[w150,w164,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l2_0 : LevelN true n47_T 2 n47_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n47_cfg (LevelN_nil true n47_T 1) rfl rfl (by decide +kernel)
def n47_d2 : List (List Nat) := n47_d2_0
theorem n47_l2 : LevelN true n47_T 2 n47_d2 := n47_l2_0
def n47_x2 := toC16 n47_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len2 : 1 = n47_d2.length := by decide +kernel
def n47_d3_0 : List (List Nat) := [[w160,w164,w193,w198],[w16,w160,w164,w198],[w160,w164,w194,w205],[w141,w160,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3_0 : LevelN true n47_T 3 n47_d3_0 :=
  levelStep_fast (nl := 1) (nx := n47_x2) (hintWords 16 16 [0xb5]) n47_cfg n47_l2 n47_len2 rfl (by decide +kernel)
def n47_d3 : List (List Nat) := n47_d3_0
theorem n47_l3 : LevelN true n47_T 3 n47_d3 := n47_l3_0
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 4 = n47_d3.length := by decide +kernel
def n47_d4_0 : List (List Nat) := [[w160,w164,w198,w205],[w135,w160,w161,w164,w205],[w35,w135,w160,w164,w205],[w43,w50,w164,w205],[w43,w135,w161,w164,w205],[w35,w43,w135,w164,w205],[w50,w106,w164,w198,w205],[w106,w135,w164,w193,w198],[w106,w135,w164,w193,w205],[w106,w135,w164,w193],[w16,w106,w135,w164,w198],[w24,w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 :=
  levelStep_fast (nl := 4) (nx := n47_x3) (hintWords 16 16 [0x70d66c6b00444444,0xc7775b1700a9220e,7]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_d4_1 : List (List Nat) := [[w106,w135,w140,w164,w205],[w106,w135,w164,w174,w205],[w106,w135,w164,w194,w205],[w106,w135,w141,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_1 : LevelN true n47_T 4 n47_d4_1 :=
  levelStep_fast (nl := 4) (nx := n47_x3) (hintWords 16 16 [0xe7d]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_d4 : List (List Nat) := (n47_d4_0 ++ n47_d4_1)
theorem n47_l4 : LevelN true n47_T 4 n47_d4 := (LevelN_append n47_l4_0 n47_l4_1)
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 16 = n47_d4.length := by decide +kernel
def n47_d5_0 : List (List Nat) := [[w135,w160,w164,w205],[w43,w135,w164,w205],[w106,w135,w164,w198,w205],[w48,w106,w135,w164,w205],[w50,w106,w135,w164,w205],[w106,w135,w161,w164,w205],[w35,w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5_0 : LevelN true n47_T 5 n47_d5_0 :=
  levelStep_fast (nl := 16) (nx := n47_x4) (hintWords 32 12 [0x300000016000800,0x108421084210000,0x421080080d31982,0x42528,0x4000b012094bdc0,0x44010840100902,0x883618ea3a4e40,0x801708c2108028,0xb60201a04240401,0x180117014000001,0x83210a0417b000,0x1202118461084e7,0x8342118c16d0102,0x18461]) n47_cfg n47_l4 n47_len4 rfl (by decide +kernel)
def n47_d5 : List (List Nat) := n47_d5_0
theorem n47_l5 : LevelN true n47_T 5 n47_d5 := n47_l5_0
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 7 = n47_d5.length := by decide +kernel
def n47_d6_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6_0 : LevelN true n47_T 6 n47_d6_0 :=
  levelStep_fast (nl := 7) (nx := n47_x5) (hintWords 32 12 [0x120481200c42c40,0x1c1e0181c068043,0x223]) n47_cfg n47_l5 n47_len5 rfl (by decide +kernel)
def n47_d6 : List (List Nat) := n47_d6_0
theorem n47_l6 : LevelN true n47_T 6 n47_d6 := n47_l6_0
def n47_x6 := toC16 n47_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len6 : 1 = n47_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 7 :=
  lowSearch n47_B n47_l6 (by decide +kernel)

def n48_T : Nat := 0x2ac02ac02ac02ac0
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n48_B n27_B n27_L (by decide +kernel)
def n48_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n48_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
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

def n49_T : Nat := 0x98b898b898b898b8
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n49_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n49_B n45_B n45_L (by decide +kernel)
def n49_Z : List SliceD := [(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n49_s0
  · exact n49_s1
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [8,16,32,0x80,0x800,0x1000,0x8000]
def n49_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x2000,0x4000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x41e4]) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 1 = n49_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 5 :=
  lowSearch n49_B n49_l4 (by decide +kernel)

def n51_T : Nat := 0x2fc02fc02fc02fc
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n51_B n46_B n46_L (by decide +kernel)
def n51_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [4,8,16,32,64,0x80,0x200]
def n51_QM : List Nat := [1,2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n51_cfg (LevelN_nil true n51_T 3) rfl rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 1 = n51_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 5 :=
  lowSearch n51_B n51_l4 (by decide +kernel)

def n53_T : Nat := 0x6a006a006a006a
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n53_B n36_B n36_L (by decide +kernel)
def n53_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,8,32,64]
def n53_QM : List Nat := [1,4,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x118000011]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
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

def n54_T : Nat := 0xeeef0000eeef000
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,8,12),(3,4,12),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n54_B n48_B n48_L (by decide +kernel)
def n54_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[12,13,14,15,17,18,19,21,22,23,25,26,27],[0,1,2,3,4,5,6,7,8,9,10,11,16,20,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n54_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x10000,0x100000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 6 6 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d5_0 : List (List Nat) := [[w106,w135,w164,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2c24b400000]) n54_cfg (LevelN_nil true n54_T 4) rfl rfl (by decide +kernel)
def n54_d5 : List (List Nat) := n54_d5_0
theorem n54_l5 : LevelN true n54_T 5 n54_d5 := n54_l5_0
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 1 = n54_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 6 :=
  lowSearch n54_B n54_l5 (by decide +kernel)

def n56_T : Nat := 0xeefaeefaeefaeefa
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
def n56_Z : List SliceD := []
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by simp [n56_Z]
def n56_C : List (Nat × List (Nat × Nat × Nat)) := []
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n56_QM : List Nat := [1,4,0x100,0x1000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d3_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l3_0 : LevelN true n56_T 3 n56_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n56_cfg (LevelN_nil true n56_T 2) rfl rfl (by decide +kernel)
def n56_d3 : List (List Nat) := n56_d3_0
theorem n56_l3 : LevelN true n56_T 3 n56_d3 := n56_l3_0
def n56_x3 := toC16 n56_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len3 : 1 = n56_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 4 :=
  lowSearch n56_B n56_l3 (by decide +kernel)

def n57_T : Nat := 0xebeaebeaebeaebea
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n57_B n36_B n36_L (by decide +kernel)
def n57_Z : List SliceD := [(0xff00,4,[1,2,0],true)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n57_s0
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[1,3,5,6,7,8,9,11,13,14,15],[0,2,4,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x800,0x2000,0x4000,0x8000]
def n57_QM : List Nat := [1,4,16,0x400,0x1000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_0 : LevelN true n57_T 4 n57_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x24924688]) n57_cfg (LevelN_nil true n57_T 3) rfl rfl (by decide +kernel)
def n57_d4 : List (List Nat) := n57_d4_0
theorem n57_l4 : LevelN true n57_T 4 n57_d4 := n57_l4_0
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 1 = n57_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 5 :=
  lowSearch n57_B n57_l4 (by decide +kernel)

def n58_T : Nat := 0xebeaefeaebeaefea
def n58_R : List Nat := [0,1,2,3,4]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0xff00ff00,5,[4,2,1,0],true) :=
  mkSlice (w := 8) n58_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0xffff,4,[0,1,3,2],false) :=
  mkSlice (w := 0) n58_B n56_B n56_L (by decide +kernel)
def n58_Z : List SliceD := [(0xff00ff00,5,[4,2,1,0],true),(0xffff,4,[0,1,3,2],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n58_s0
  · exact n58_s1
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[]),(0,[(1,0,3)]),(1,[]),(0,[(3,0,2)]),(0,[(1,0,1)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[1,3,5,6,7,8,9,10,11,13,14,15,17,19,21,22,23,24,25,27,29,30,31],[0,2,4,12,16,18,20,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n58_QM : List Nat := [1,4,16,0x1000,0x10000,0x40000,0x100000,0x4000000,0x10000000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 9 9 511 23 9 512 0x40201008040201008040201008040201008040201008040201 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d5_0 : List (List Nat) := [[w106,w135,w164,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l5_0 : LevelN true n58_T 5 n58_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x4668447665443210]) n58_cfg (LevelN_nil true n58_T 4) rfl rfl (by decide +kernel)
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

def n59_T : Nat := 0x388038803880388
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n59_B n12_B n12_L (by decide +kernel)
def n59_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n59_s0
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [8,0x80,0x100,0x200]
def n59_QM : List Nat := [1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_0 : LevelN true n59_T 4 n59_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n59_cfg (LevelN_nil true n59_T 3) rfl rfl (by decide +kernel)
def n59_d4 : List (List Nat) := n59_d4_0
theorem n59_l4 : LevelN true n59_T 4 n59_d4 := n59_l4_0
def n59_x4 := toC16 n59_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len4 : 1 = n59_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 5 :=
  lowSearch n59_B n59_l4 (by decide +kernel)

def n60_T : Nat := 0xaba0aba0aba0aba
def n60_R : List Nat := [0,1,2,3]
def n60_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
def n60_Z : List SliceD := []
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by simp [n60_Z]
def n60_C : List (Nat × List (Nat × Nat × Nat)) := []
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [2,8,16,32,0x80,0x200,0x800]
def n60_QM : List Nat := [1,4,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d3_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l3_0 : LevelN true n60_T 3 n60_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n60_cfg (LevelN_nil true n60_T 2) rfl rfl (by decide +kernel)
def n60_d3 : List (List Nat) := n60_d3_0
theorem n60_l3 : LevelN true n60_T 3 n60_d3 := n60_l3_0
def n60_x3 := toC16 n60_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len3 : 1 = n60_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 4 :=
  lowSearch n60_B n60_l3 (by decide +kernel)

def n62_T : Nat := 0x25c025c025c025c
def n62_R : List Nat := [0,1,2,3]
def n62_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n62_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0x3333,5,[0,3,2],false) :=
  mkSlice (w := 0) n62_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n62_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xff,3,[1,2,0],false) :=
  mkSlice (w := 0) n62_B n4_B n4_L (by decide +kernel)
def n62_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0x3333,5,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xff,3,[1,2,0],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(3,[]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)]),(2,[]),(1,[(2,0,2)]),(1,[(1,1,2),(0,0,3)]),(0,[(1,1,2)]),(1,[(0,0,1)]),(2,[(0,0,2)]),(1,[(2,0,1)]),(1,[(2,0,1),(1,2,3)]),(1,[(1,0,2)]),(2,[(2,0,1)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2),(1,0,2)]),(1,[(2,1,2)]),(0,[(2,1,2)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [4,8,16,64,0x200]
def n62_QM : List Nat := [1,2,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 20 20 2047 5 11 2048 0x100200400801 0x7fffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d2_0 : List (List Nat) := [[w100,w193,w198],[w16,w100,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l2_0 : LevelN true n62_T 2 n62_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [16]) n62_cfg (LevelN_nil true n62_T 1) rfl rfl (by decide +kernel)
def n62_d2 : List (List Nat) := n62_d2_0
theorem n62_l2 : LevelN true n62_T 2 n62_d2 := n62_l2_0
def n62_x2 := toC16 n62_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len2 : 2 = n62_d2.length := by decide +kernel
def n62_d3_0 : List (List Nat) := [[w106,w198,w205,w206],[w3,w106,w198,w205],[w8,w31,w198,w205],[w31,w89,w198,w205],[w106,w184,w198,w205],[w100,w106,w198,w205],[w100,w198,w205,w236],[w100,w198,w205],[w72,w198,w205,w236],[w106,w193,w198,w236],[w16,w106,w198,w236],[w23,w164,w198,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l3_0 : LevelN true n62_T 3 n62_d3_0 :=
  levelStep_fast (nl := 2) (nx := n62_x2) (hintWords 32 12 [0xad208ad20b8c108]) n62_cfg n62_l2 n62_len2 rfl (by decide +kernel)
def n62_d3_1 : List (List Nat) := [[w101,w164,w198,w205],[w16,w24,w106,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l3_1 : LevelN true n62_T 3 n62_d3_1 :=
  levelStep_fast (nl := 2) (nx := n62_x2) (hintWords 2 64 []) n62_cfg n62_l2 n62_len2 rfl (by decide +kernel)
def n62_d3 : List (List Nat) := (n62_d3_0 ++ n62_d3_1)
theorem n62_l3 : LevelN true n62_T 3 n62_d3 := (LevelN_append n62_l3_0 n62_l3_1)
def n62_x3 := toC16 n62_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len3 : 14 = n62_d3.length := by decide +kernel
def n62_d4_0 : List (List Nat) := [[w106,w135,w164,w205,w206],[w3,w106,w135,w164,w205],[w8,w31,w135,w164,w205],[w31,w106,w198,w205],[w31,w106,w135,w205,w236],[w106,w135,w164,w184,w205],[w92,w106,w164,w198,w205],[w106,w135,w164,w166,w205],[w8,w106,w164,w198,w205],[w89,w106,w164,w198,w205],[w22,w106,w164,w198,w205],[w106,w198,w205,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_0 : LevelN true n62_T 4 n62_d4_0 :=
  levelStep_fast (nl := 14) (nx := n62_x3) (hintWords 32 12 [0xbd680180d615514,0x33566c610915800,0xdeb3083dd7182d5,0x31463f7795]) n62_cfg n62_l3 n62_len3 rfl (by decide +kernel)
def n62_d4_1 : List (List Nat) := [[w106,w164,w193,w198,w205],[w106,w164,w198,w205,w239],[w16,w106,w164,w198,w205],[w24,w106,w164,w198,w205],[w100,w106,w135,w164,w205],[w100,w135,w164,w205,w236],[w100,w135,w164,w205],[w72,w135,w164,w205,w236],[w87,w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_1 : LevelN true n62_T 4 n62_d4_1 :=
  levelStep_fast (nl := 14) (nx := n62_x3) (hintWords 64 10 [0xc548081d1437c0,0x2da05924984485e,0x27082086cb209]) n62_cfg n62_l3 n62_len3 rfl (by decide +kernel)
def n62_d4 : List (List Nat) := (n62_d4_0 ++ n62_d4_1)
theorem n62_l4 : LevelN true n62_T 4 n62_d4 := (LevelN_append n62_l4_0 n62_l4_1)
def n62_x4 := toC16 n62_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len4 : 21 = n62_d4.length := by decide +kernel
def n62_d5_0 : List (List Nat) := [[w31,w106,w135,w164,w205],[w92,w106,w135,w164,w205],[w8,w106,w135,w164,w205],[w106,w164,w198,w205],[w106,w135,w164,w205,w236],[w35,w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_0 : LevelN true n62_T 5 n62_d5_0 :=
  levelStep_fast (nl := 21) (nx := n62_x4) (hintWords 64 10 [0x5020410c71c3046,0x187581041046095,0x8a0810866071d7,0x412c2086099083,0x30c0c208a682082,0x4c04104655b183,0x618c702041096,0x7006807807405c6,0x18619f1860c30c0,0x9642496068e2860,0x11f184067055066,0x821821840c40c4,0x920a8081086142,0x921824c2084083,0x2182]) n62_cfg n62_l4 n62_len4 rfl (by decide +kernel)
def n62_d5 : List (List Nat) := n62_d5_0
theorem n62_l5 : LevelN true n62_T 5 n62_d5 := n62_l5_0
def n62_x5 := toC16 n62_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len5 : 6 = n62_d5.length := by decide +kernel
def n62_d6_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l6_0 : LevelN true n62_T 6 n62_d6_0 :=
  levelStep_fast (nl := 6) (nx := n62_x5) (hintWords 32 12 [0xd8350d02608c23,0xc186318c631dc63,0x326]) n62_cfg n62_l5 n62_len5 rfl (by decide +kernel)
def n62_d6 : List (List Nat) := n62_d6_0
theorem n62_l6 : LevelN true n62_T 6 n62_d6 := n62_l6_0
def n62_x6 := toC16 n62_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len6 : 1 = n62_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 7 :=
  lowSearch n62_B n62_l6 (by decide +kernel)

def n63_T : Nat := 0x35a035a035a035a
def n63_R : List Nat := [0,1,2,3]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n63_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n63_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n63_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s3 : SliceProp true n63_R n63_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n63_B n4_B n4_L (by decide +kernel)
def n63_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
  · exact n63_s3
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(1,0,2)]),(2,[(2,0,2)]),(3,[]),(2,[]),(0,[]),(1,[(1,0,1)]),(2,[(1,0,2),(1,1,2)]),(1,[]),(2,[(1,1,2)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,8,16,64,0x100,0x200]
def n63_QM : List Nat := [1,4,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d3_0 : List (List Nat) := [[w135,w164,w228,w236],[w35,w135,w164,w228],[w117,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_0 : LevelN true n63_T 3 n63_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x16e]) n63_cfg (LevelN_nil true n63_T 2) rfl rfl (by decide +kernel)
def n63_d3 : List (List Nat) := n63_d3_0
theorem n63_l3 : LevelN true n63_T 3 n63_d3 := n63_l3_0
def n63_x3 := toC16 n63_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len3 : 3 = n63_d3.length := by decide +kernel
def n63_d4_0 : List (List Nat) := [[w135,w164,w205,w228],[w106,w135,w164,w205,w236],[w35,w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_0 : LevelN true n63_T 4 n63_d4_0 :=
  levelStep_fast (nl := 3) (nx := n63_x3) (hintWords 16 16 [0x78941a9050055050,0xa374b3]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4 : List (List Nat) := n63_d4_0
theorem n63_l4 : LevelN true n63_T 4 n63_d4 := n63_l4_0
def n63_x4 := toC16 n63_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len4 : 3 = n63_d4.length := by decide +kernel
def n63_d5_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_0 : LevelN true n63_T 5 n63_d5_0 :=
  levelStep_fast (nl := 3) (nx := n63_x4) (hintWords 16 16 [0x3244494424423333,0xb2a23333732733]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5 : List (List Nat) := n63_d5_0
theorem n63_l5 : LevelN true n63_T 5 n63_d5 := n63_l5_0
def n63_x5 := toC16 n63_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len5 : 1 = n63_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 6 :=
  lowSearch n63_B n63_l5 (by decide +kernel)

def n64_T : Nat := 0xe33f0000e33f0
def n64_R : List Nat := [0,1,2,3,4]
def n64_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,0,4),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s0 : SliceProp true n64_R n64_T (0x55555555,7,[1,2,3,4],false) :=
  mkSlice (w := 0) n64_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s1 : SliceProp true n64_R n64_T (0xaaaaaaaa,6,[2,1,4,3],false) :=
  mkSlice (w := 1) n64_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s2 : SliceProp true n64_R n64_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n64_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s3 : SliceProp true n64_R n64_T (0x44444444,4,[2,4,3],false) :=
  mkSlice (w := 2) n64_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s4 : SliceProp true n64_R n64_T (0xf0f0f0f,6,[0,4,1,3],false) :=
  mkSlice (w := 0) n64_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s5 : SliceProp true n64_R n64_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n64_B n40_B n40_L (by decide +kernel)
def n64_Z : List SliceD := [(0x55555555,7,[1,2,3,4],false),(0xaaaaaaaa,6,[2,1,4,3],false),(0x33333333,5,[0,2,3,4],false),(0x44444444,4,[2,4,3],false),(0xf0f0f0f,6,[0,4,1,3],false),(0xff00ff,5,[0,1,2,4],false)]
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n64_s0
  · exact n64_s1
  · exact n64_s2
  · exact n64_s3
  · exact n64_s4
  · exact n64_s5
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(4,[]),(5,[]),(1,[]),(0,[]),(0,[(1,1,2)]),(0,[(1,2,3)]),(0,[(3,2,3)])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[],[4,5,6,7,8,9,12,13,17,18,19],[0,1,2,3,10,11,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x1000,0x2000,0x20000,0x40000,0x80000]
def n64_QM : List Nat := [1,2,4,8,0x400,0x800,0x4000,0x8000,0x10000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 9 9 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d7_0 : List (List Nat) := [[w106,w135,w164,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l7_0 : LevelN true n64_T 7 n64_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1441221221051410,0x1010101044145135,0x7322223226231010,0x83]) n64_cfg (LevelN_nil true n64_T 6) rfl rfl (by decide +kernel)
def n64_d7 : List (List Nat) := n64_d7_0
theorem n64_l7 : LevelN true n64_T 7 n64_d7 := n64_l7_0
def n64_x7 := toC16 n64_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len7 : 1 = n64_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 8 :=
  lowSearch n64_B n64_l7 (by decide +kernel)

def n71_T : Nat := 0x24e024e024e024e
def n71_R : List Nat := [0,1,2,3]
def n71_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n71_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s1 : SliceProp true n71_R n71_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n71_B n4_B n4_L (by decide +kernel)
def n71_Z : List SliceD := [(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n71_s0
  · exact n71_s1
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [2,4,8,64,0x200]
def n71_QM : List Nat := [1,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d3_0 : List (List Nat) := [[w11,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l3_0 : LevelN true n71_T 3 n71_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n71_cfg (LevelN_nil true n71_T 2) rfl rfl (by decide +kernel)
def n71_d3 : List (List Nat) := n71_d3_0
theorem n71_l3 : LevelN true n71_T 3 n71_d3 := n71_l3_0
def n71_x3 := toC16 n71_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len3 : 1 = n71_d3.length := by decide +kernel
def n71_d4_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_0 : LevelN true n71_T 4 n71_d4_0 :=
  levelStep_fast (nl := 1) (nx := n71_x3) (hintWords 4 32 [0x9c]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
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

def n72_T : Nat := 0xaca0aca0aca0aca
def n72_R : List Nat := [0,1,2,3]
def n72_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s0 : SliceProp true n72_R n72_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n72_B n4_B n4_L (by decide +kernel)
def n72_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by
  simp only [n72_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n72_s0
def n72_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [2,8,64,0x80,0x200,0x800]
def n72_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d3_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_0 : LevelN true n72_T 3 n72_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n72_cfg (LevelN_nil true n72_T 2) rfl rfl (by decide +kernel)
def n72_d3 : List (List Nat) := n72_d3_0
theorem n72_l3 : LevelN true n72_T 3 n72_d3 := n72_l3_0
def n72_x3 := toC16 n72_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len3 : 1 = n72_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 4 :=
  lowSearch n72_B n72_l3 (by decide +kernel)

def n73_T : Nat := 0xad80ad80ad80ad8
def n73_R : List Nat := [0,1,2,3]
def n73_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0xaaaa,3,[1,3,2],false) :=
  mkSlice (w := 1) n73_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s1 : SliceProp true n73_R n73_T (0x3333,5,[0,3,2],false) :=
  mkSlice (w := 0) n73_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s2 : SliceProp true n73_R n73_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n73_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s3 : SliceProp true n73_R n73_T (0xff,3,[1,2,0],false) :=
  mkSlice (w := 0) n73_B n7_B n7_L (by decide +kernel)
def n73_Z : List SliceD := [(0xaaaa,3,[1,3,2],false),(0x3333,5,[0,3,2],false),(0xcccc,3,[0,2,3],false),(0xff,3,[1,2,0],false)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n73_s0
  · exact n73_s1
  · exact n73_s2
  · exact n73_s3
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(2,0,1)]),(1,[(1,1,2)]),(1,[(3,1,2)])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [8,16,64,0x80,0x200,0x800]
def n73_QM : List Nat := [1,2,4,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d5_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_0 : LevelN true n73_T 5 n73_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1306020504031033,0x287213331213]) n73_cfg (LevelN_nil true n73_T 4) rfl rfl (by decide +kernel)
def n73_d5 : List (List Nat) := n73_d5_0
theorem n73_l5 : LevelN true n73_T 5 n73_d5 := n73_l5_0
def n73_x5 := toC16 n73_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len5 : 1 = n73_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_L : LowN true n73_R n73_T 6 :=
  lowSearch n73_B n73_l5 (by decide +kernel)

def n74_T : Nat := 0xa50ca000a50ca
def n74_R : List Nat := [0,1,2,3,4]
def n74_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s0 : SliceProp true n74_R n74_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n74_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s1 : SliceProp true n74_R n74_T (0xf0f0f0f0,4,[1,3,0,4],false) :=
  mkSlice (w := 4) n74_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s2 : SliceProp true n74_R n74_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n74_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s3 : SliceProp true n74_R n74_T (0xffff,6,[2,1,0,3],false) :=
  mkSlice (w := 0) n74_B n73_B n73_L (by decide +kernel)
def n74_Z : List SliceD := [(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,4,[1,3,0,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,6,[2,1,0,3],false)]
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by
  simp only [n74_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n74_s0
  · exact n74_s1
  · exact n74_s2
  · exact n74_s3
def n74_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[(0,0,2)]),(3,[(2,0,2)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[]),(3,[(0,0,1)]),(3,[(2,1,3)]),(3,[(2,0,3)])]
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[],[1,3,6,7,12,14,17,19],[0,2,4,5,8,9,10,11,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [2,8,64,0x80,0x1000,0x4000,0x20000,0x80000]
def n74_QM : List Nat := [1,4,16,32,0x100,0x200,0x400,0x800,0x2000,0x8000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 11 11 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d6_0 : List (List Nat) := [[w106,w135,w164,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l6_0 : LevelN true n74_T 6 n74_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x7777165140032222,0x2222192221220082,0x71710770770a0127]) n74_cfg (LevelN_nil true n74_T 5) rfl rfl (by decide +kernel)
def n74_d6 : List (List Nat) := n74_d6_0
theorem n74_l6 : LevelN true n74_T 6 n74_d6 := n74_l6_0
def n74_x6 := toC16 n74_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len6 : 1 = n74_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 7 :=
  lowSearch n74_B n74_l6 (by decide +kernel)

def n78_T : Nat := 0xad00ad00ad00ad0
def n78_R : List Nat := [0,1,2,3]
def n78_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s0 : SliceProp true n78_R n78_T (0x3333,5,[0,3,2],false) :=
  mkSlice (w := 0) n78_B n28_B n28_L (by decide +kernel)
def n78_Z : List SliceD := [(0x3333,5,[0,3,2],false)]
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by
  simp only [n78_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n78_s0
def n78_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(2,1,2)])]
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[],[],[4,6,7,9,11],[0,1,2,3,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t :=
  mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [16,64,0x80,0x200,0x800]
def n78_QM : List Nat := [1,2,4,8,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 13 13 2047 5 11 2048 0x100200400801 0x7fffffffffffff n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_d5_0 : List (List Nat) := [[w106,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_0 : LevelN true n78_T 5 n78_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x87654321000000,0xcba90000000000]) n78_cfg (LevelN_nil true n78_T 4) rfl rfl (by decide +kernel)
def n78_d5 : List (List Nat) := n78_d5_0
theorem n78_l5 : LevelN true n78_T 5 n78_d5 := n78_l5_0
def n78_x5 := toC16 n78_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len5 : 1 = n78_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 6 :=
  lowSearch n78_B n78_l5 (by decide +kernel)

def n79_T : Nat := 0xbc0c0000bc0c0
def n79_R : List Nat := [0,1,2,3,4]
def n79_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,16,24),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s0 : SliceProp true n79_R n79_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n79_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s1 : SliceProp true n79_R n79_T (0xff00ff,6,[1,0,4,2],false) :=
  mkSlice (w := 0) n79_B n78_B n78_L (by decide +kernel)
def n79_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xff00ff,6,[1,0,4,2],false)]
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n79_s0
  · exact n79_s1
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1)]),(1,[(2,1,3)]),(1,[]),(1,[(0,1,2)]),(1,[(0,0,3)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(1,[(3,0,3)]),(1,[(0,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(1,[(0,2,3)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(1,[(2,2,3)])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[],[],[6,7,14,15,16,17,19],[0,1,2,3,4,5,8,9,10,11,12,13,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t :=
  mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [64,0x80,0x4000,0x8000,0x10000,0x20000,0x80000]
def n79_QM : List Nat := [1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 17 17 33554431 7 25 33554432 0x40000020000010000008000004000002000001 0x7fffffffffffffffffffffffffffffffffffffffffff n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_d6_0 : List (List Nat) := [[w106,w135,w164,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l6_0 : LevelN true n79_T 6 n79_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x8000000000020,0x2000300000,0x62d4918c6341cc5,0x18e0f7346318c63,0x18c63]) n79_cfg (LevelN_nil true n79_T 5) rfl rfl (by decide +kernel)
def n79_d6 : List (List Nat) := n79_d6_0
theorem n79_l6 : LevelN true n79_T 6 n79_d6 := n79_l6_0
def n79_x6 := toC16 n79_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len6 : 1 = n79_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 7 :=
  lowSearch n79_B n79_l6 (by decide +kernel)

def n107_T : Nat := 0x2ac000002ac0
def n107_R : List Nat := [0,1,2,3,4]
def n107_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_B : baseOK n107_T n107_R n107_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s0 : SliceProp true n107_R n107_T (0xaaaaaaaa,5,[3,1,2,4],false) :=
  mkSlice (w := 1) n107_B n53_B n53_L (by decide +kernel)
def n107_Z : List SliceD := [(0xaaaaaaaa,5,[3,1,2,4],false)]
theorem n107_Z_ok : ∀ s ∈ n107_Z, SliceProp true n107_R n107_T s := by
  simp only [n107_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n107_s0
def n107_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(1,0,3)]),(0,[(2,0,3)])]
def n107_t : Tabs := (n107_C.map (mkCut true n107_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_tp : TabsP true n107_R n107_T n107_t :=
  mkTabsP (cutsGood n107_Z_ok (by decide +kernel)) (by decide +kernel)
def n107_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n107_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n107_C16 := toC16 n107_t.cuts
def n107_K16 := toC16 (n107_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_cfg : DagCfg true n107_R n107_T n107_E n107_t 10 10 134217727 5 27 134217728 0x1000000200000040000008000001 0x7fffffffffffffffffffffffffffffffff n107_PM n107_QM n107_C16 n107_K16 := mkDagCfg n107_B n107_tp (by decide +kernel)
def n107_d5_0 : List (List Nat) := [[w106,w135,w164,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l5_0 : LevelN true n107_T 5 n107_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x987654320001111]) n107_cfg (LevelN_nil true n107_T 4) rfl rfl (by decide +kernel)
def n107_d5 : List (List Nat) := n107_d5_0
theorem n107_l5 : LevelN true n107_T 5 n107_d5 := n107_l5_0
def n107_x5 := toC16 n107_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_len5 : 1 = n107_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_L : LowN true n107_R n107_T 6 :=
  lowSearch n107_B n107_l5 (by decide +kernel)

def n120_T : Nat := 0x5660baa056403a0
def n120_R : List Nat := [0,1,2,3,4,5]
def n120_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8),(4,2,18),(5,1,33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_B : baseOK n120_T n120_R n120_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s0 : SliceProp true n120_R n120_T (0x55555555,5,[4,1,3,2],false) :=
  mkSlice (w := 0) n120_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s1 : SliceProp true n120_R n120_T (0xcccccccccccccccc,7,[5,4,0,2,3],false) :=
  mkSlice (w := 2) n120_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s2 : SliceProp true n120_R n120_T (0xf0f0f0f0,5,[0,1,4,3],false) :=
  mkSlice (w := 4) n120_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s3 : SliceProp true n120_R n120_T (0xff00ff00ff00ff,6,[2,5,1,4,0],false) :=
  mkSlice (w := 0) n120_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s4 : SliceProp true n120_R n120_T (0xff00ff00ff00ff00,6,[2,0,4,1,5],true) :=
  mkSlice (w := 8) n120_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s5 : SliceProp true n120_R n120_T (0xffff0000ffff0000,8,[5,2,1,3,0],false) :=
  mkSlice (w := 16) n120_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s6 : SliceProp true n120_R n120_T (0x9999999999999999,7,[3,5,0,2,4],false) :=
  mkEqSlice (src := 0) (dst := 1) n120_B n74_B n74_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s7 : SliceProp true n120_R n120_T (0x2222222222222222,5,[5,2,4,3],false) :=
  mkSlice (w := 1) n120_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s8 : SliceProp true n120_R n120_T (0x8888888888888888,4,[5,2,3,4],false) :=
  mkSlice (w := 3) n120_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s9 : SliceProp true n120_R n120_T (0x5050505,3,[4,3,1],false) :=
  mkSlice (w := 0) n120_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s10 : SliceProp true n120_R n120_T (0xa0a0a0a0a0a0a0a,5,[5,3,1,4],false) :=
  mkSlice (w := 1) n120_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s11 : SliceProp true n120_R n120_T (0xaa55aa55aa55aa55,7,[5,1,4,2,0],false) :=
  mkEqSlice (src := 0) (dst := 3) n120_B n79_B n79_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s12 : SliceProp true n120_R n120_T (0xaaaa0000aaaa,5,[5,1,2,3],false) :=
  mkSlice (w := 1) n120_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s13 : SliceProp true n120_R n120_T (0x55550000,3,[1,3,2],false) :=
  mkSlice (w := 16) n120_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s14 : SliceProp true n120_R n120_T (0x5555555500000000,5,[4,1,3,2],false) :=
  mkSlice (w := 32) n120_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s15 : SliceProp true n120_R n120_T (0xaaaaaaaa00000000,4,[3,4,1,2],true) :=
  mkSlice (w := 33) n120_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s16 : SliceProp true n120_R n120_T (0x303030303030303,5,[5,3,0,4],false) :=
  mkSlice (w := 0) n120_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s17 : SliceProp true n120_R n120_T (0xc000c000c000c,4,[5,4,0],false) :=
  mkSlice (w := 2) n120_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s18 : SliceProp true n120_R n120_T (0xc0c0c0c0,4,[0,4,3],false) :=
  mkSlice (w := 6) n120_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s19 : SliceProp true n120_R n120_T (0xcc00cc00cc00cc,5,[2,5,4,0],false) :=
  mkSlice (w := 2) n120_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s20 : SliceProp true n120_R n120_T (0xcc00cc00cc00cc00,5,[5,4,0,2],false) :=
  mkSlice (w := 10) n120_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s21 : SliceProp true n120_R n120_T (0x333300003333,5,[0,5,3,2],false) :=
  mkSlice (w := 0) n120_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s22 : SliceProp true n120_R n120_T (0xcccc0000cccc,4,[0,5,2,3],false) :=
  mkSlice (w := 2) n120_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s23 : SliceProp true n120_R n120_T (0x3333000033330000,6,[5,0,2,3],false) :=
  mkSlice (w := 16) n120_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s24 : SliceProp true n120_R n120_T (0x33333333,6,[0,4,2,3],false) :=
  mkSlice (w := 0) n120_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s25 : SliceProp true n120_R n120_T (0xcccccccc,6,[4,2,0,3],false) :=
  mkSlice (w := 2) n120_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s26 : SliceProp true n120_R n120_T (0x3333333300000000,5,[0,4,2,3],false) :=
  mkSlice (w := 32) n120_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s27 : SliceProp true n120_R n120_T (0xcccccccc00000000,5,[0,4,2,3],false) :=
  mkSlice (w := 34) n120_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s28 : SliceProp true n120_R n120_T (0xf00ff00ff00ff00f,6,[5,1,4,0,2],false) :=
  mkEqSlice (src := 2) (dst := 3) n120_B n107_B n107_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s29 : SliceProp true n120_R n120_T (0xf000f000f000f,5,[5,1,4,0],false) :=
  mkSlice (w := 0) n120_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s30 : SliceProp true n120_R n120_T (0xf000f0,4,[0,1,4],false) :=
  mkSlice (w := 4) n120_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s31 : SliceProp true n120_R n120_T (0xf000f000f000f00,5,[0,4,1,5],true) :=
  mkSlice (w := 8) n120_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s32 : SliceProp true n120_R n120_T (0xf0f00000f0f0000,5,[5,1,3,0],false) :=
  mkSlice (w := 16) n120_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s33 : SliceProp true n120_R n120_T (0xf0f00000,4,[0,1,3],false) :=
  mkSlice (w := 20) n120_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s34 : SliceProp true n120_R n120_T (0xf0f0f0f,5,[3,4,1,0],false) :=
  mkSlice (w := 0) n120_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s35 : SliceProp true n120_R n120_T (0xf0f0f0f00000000,7,[3,1,0,4],false) :=
  mkSlice (w := 32) n120_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s36 : SliceProp true n120_R n120_T (0xf0f0f0f000000000,5,[0,1,4,3],false) :=
  mkSlice (w := 36) n120_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s37 : SliceProp true n120_R n120_T (0xff000000ff0000,5,[2,5,1,0],false) :=
  mkSlice (w := 16) n120_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s38 : SliceProp true n120_R n120_T (0xff00ff,5,[2,1,4,0],false) :=
  mkSlice (w := 0) n120_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s39 : SliceProp true n120_R n120_T (0xff00ff00,4,[2,0,1,4],true) :=
  mkSlice (w := 8) n120_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s40 : SliceProp true n120_R n120_T (0xf000f00000000,4,[0,1,4],false) :=
  mkSlice (w := 32) n120_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s41 : SliceProp true n120_R n120_T (0xff00ff0000000000,5,[2,0,4,1],true) :=
  mkSlice (w := 40) n120_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s42 : SliceProp true n120_R n120_T (0xffff,5,[0,2,1,3],false) :=
  mkSlice (w := 0) n120_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s43 : SliceProp true n120_R n120_T (0xffff00000000,4,[0,1,3,2],false) :=
  mkSlice (w := 32) n120_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s44 : SliceProp true n120_R n120_T (0xffff000000000000,6,[1,2,0,3],false) :=
  mkSlice (w := 48) n120_B n63_B n63_L (by decide +kernel)
def n120_Z : List SliceD := [(0x55555555,5,[4,1,3,2],false),(0xcccccccccccccccc,7,[5,4,0,2,3],false),(0xf0f0f0f0,5,[0,1,4,3],false),(0xff00ff00ff00ff,6,[2,5,1,4,0],false),(0xff00ff00ff00ff00,6,[2,0,4,1,5],true),(0xffff0000ffff0000,8,[5,2,1,3,0],false),(0x9999999999999999,7,[3,5,0,2,4],false),(0x2222222222222222,5,[5,2,4,3],false),(0x8888888888888888,4,[5,2,3,4],false),(0x5050505,3,[4,3,1],false),(0xa0a0a0a0a0a0a0a,5,[5,3,1,4],false),(0xaa55aa55aa55aa55,7,[5,1,4,2,0],false),(0xaaaa0000aaaa,5,[5,1,2,3],false),(0x55550000,3,[1,3,2],false),(0x5555555500000000,5,[4,1,3,2],false),(0xaaaaaaaa00000000,4,[3,4,1,2],true),(0x303030303030303,5,[5,3,0,4],false),(0xc000c000c000c,4,[5,4,0],false),(0xc0c0c0c0,4,[0,4,3],false),(0xcc00cc00cc00cc,5,[2,5,4,0],false),(0xcc00cc00cc00cc00,5,[5,4,0,2],false),(0x333300003333,5,[0,5,3,2],false),(0xcccc0000cccc,4,[0,5,2,3],false),(0x3333000033330000,6,[5,0,2,3],false),(0x33333333,6,[0,4,2,3],false),(0xcccccccc,6,[4,2,0,3],false),(0x3333333300000000,5,[0,4,2,3],false),(0xcccccccc00000000,5,[0,4,2,3],false),(0xf00ff00ff00ff00f,6,[5,1,4,0,2],false),(0xf000f000f000f,5,[5,1,4,0],false),(0xf000f0,4,[0,1,4],false),(0xf000f000f000f00,5,[0,4,1,5],true),(0xf0f00000f0f0000,5,[5,1,3,0],false),(0xf0f00000,4,[0,1,3],false),(0xf0f0f0f,5,[3,4,1,0],false),(0xf0f0f0f00000000,7,[3,1,0,4],false),(0xf0f0f0f000000000,5,[0,1,4,3],false),(0xff000000ff0000,5,[2,5,1,0],false),(0xff00ff,5,[2,1,4,0],false),(0xff00ff00,4,[2,0,1,4],true),(0xf000f00000000,4,[0,1,4],false),(0xff00ff0000000000,5,[2,0,4,1],true),(0xffff,5,[0,2,1,3],false),(0xffff00000000,4,[0,1,3,2],false),(0xffff000000000000,6,[1,2,0,3],false)]
theorem n120_Z_ok : ∀ s ∈ n120_Z, SliceProp true n120_R n120_T s := by
  simp only [n120_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n120_s0
  · exact n120_s1
  · exact n120_s2
  · exact n120_s3
  · exact n120_s4
  · exact n120_s5
  · exact n120_s6
  · exact n120_s7
  · exact n120_s8
  · exact n120_s9
  · exact n120_s10
  · exact n120_s11
  · exact n120_s12
  · exact n120_s13
  · exact n120_s14
  · exact n120_s15
  · exact n120_s16
  · exact n120_s17
  · exact n120_s18
  · exact n120_s19
  · exact n120_s20
  · exact n120_s21
  · exact n120_s22
  · exact n120_s23
  · exact n120_s24
  · exact n120_s25
  · exact n120_s26
  · exact n120_s27
  · exact n120_s28
  · exact n120_s29
  · exact n120_s30
  · exact n120_s31
  · exact n120_s32
  · exact n120_s33
  · exact n120_s34
  · exact n120_s35
  · exact n120_s36
  · exact n120_s37
  · exact n120_s38
  · exact n120_s39
  · exact n120_s40
  · exact n120_s41
  · exact n120_s42
  · exact n120_s43
  · exact n120_s44
def n120_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(15,[]),(39,[]),(9,[]),(22,[]),(2,[]),(7,[]),(3,[]),(13,[]),(16,[]),(4,[]),(42,[]),(32,[]),(24,[]),(26,[]),(5,[(3,0,4)]),(20,[]),(5,[(1,0,1)]),(1,[]),(35,[]),(38,[]),(0,[]),(29,[]),(31,[]),(3,[(3,0,4)]),(41,[]),(5,[]),(12,[]),(34,[]),(33,[]),(36,[]),(21,[]),(5,[(0,2,4),(1,3,5)]),(40,[]),(37,[]),(23,[]),(6,[]),(18,[]),(14,[]),(35,[(0,1,2)]),(23,[(1,2,3)]),(24,[(1,2,3)]),(23,[(3,2,3)]),(24,[(3,2,3)]),(26,[(3,2,3)]),(3,[(1,0,1)]),(20,[(1,0,3)]),(4,[(1,0,4)]),(23,[(3,2,3),(1,0,2)]),(0,[(2,2,3)]),(5,[(0,2,4)]),(27,[]),(7,[(1,0,1)]),(23,[(1,0,2)]),(21,[(1,1,3)]),(5,[(0,2,4),(1,0,1)]),(17,[]),(19,[]),(25,[]),(20,[(3,0,2)]),(43,[]),(19,[(3,1,3)]),(5,[(1,2,4)]),(12,[(1,0,2)]),(19,[(1,0,1)]),(16,[(0,2,3)]),(14,[(0,0,1)]),(10,[]),(16,[(0,0,2)]),(5,[(3,2,4)]),(30,[]),(24,[(0,0,3)]),(24,[(2,0,3)]),(16,[(3,0,2)]),(5,[(2,2,4)]),(3,[(1,0,1),(0,4,5)]),(3,[(3,0,4),(3,1,5)]),(17,[(0,0,2)]),(5,[(2,2,4),(1,0,1)]),(2,[(1,0,3)]),(4,[(1,0,1)]),(35,[(3,0,2)]),(20,[(1,2,3)]),(2,[(2,0,3)]),(36,[(2,0,3)]),(24,[(2,0,2)]),(20,[(2,2,3)]),(4,[(3,0,1)]),(33,[(1,0,2)]),(36,[(1,0,3)]),(18,[(2,0,2)]),(2,[(2,1,3)]),(2,[(0,1,2)]),(24,[(2,1,3)]),(2,[(2,2,3)]),(11,[]),(5,[(3,3,4)]),(3,[(0,1,4)]),(19,[(0,1,3)]),(29,[(0,0,3)]),(3,[(3,1,4)]),(29,[(3,0,3)]),(3,[(0,2,3)]),(37,[(1,0,1)]),(3,[(3,0,1)]),(19,[(3,0,1)]),(42,[(1,0,3)]),(38,[(3,0,3)]),(31,[(0,0,3)]),(4,[(2,1,4)]),(31,[(2,0,3)]),(7,[(2,0,1)]),(12,[(2,0,2)]),(20,[(2,0,3)]),(5,[(1,3,4)]),(35,[(1,0,2)]),(5,[(1,3,4),(2,0,1)]),(32,[(0,0,3)]),(20,[(0,0,2)]),(28,[]),(32,[(3,1,2)]),(4,[(3,0,3)]),(4,[(3,0,2)]),(5,[(3,3,4),(1,0,1)]),(4,[(3,2,3)]),(32,[(2,1,2)]),(35,[(0,2,3)]),(25,[(0,0,2)]),(29,[(0,1,2)]),(5,[(1,2,3)]),(35,[(0,2,3),(1,0,1)]),(44,[(1,0,3)]),(5,[(1,2,3),(1,0,1)]),(5,[(1,0,1),(1,2,3)]),(3,[(0,2,3),(1,0,1)]),(16,[(0,2,3),(0,0,2)]),(42,[(3,2,3)]),(35,[(2,0,1),(0,2,3)]),(37,[(1,0,1),(0,3,4)]),(26,[(0,0,1)]),(16,[(0,0,2),(0,2,3)]),(0,[(0,0,1)]),(14,[(2,2,3)]),(21,[(1,1,3),(0,0,4)]),(5,[(1,0,1),(0,4,5)]),(24,[(0,0,1)]),(35,[(3,2,3)]),(5,[(0,0,4)]),(10,[(1,1,2)]),(34,[(1,0,2)]),(25,[(2,0,2)]),(10,[(2,1,2)]),(34,[(2,0,2)]),(3,[(0,1,4),(1,0,5)]),(5,[(0,0,4),(1,1,5)]),(5,[(0,0,4),(1,3,5)]),(24,[(2,1,2)]),(24,[(0,1,3)]),(23,[(3,0,1)]),(37,[(3,1,3)]),(21,[(2,0,1)]),(5,[(3,0,4),(1,2,3)]),(35,[(1,0,1)]),(7,[(0,2,3)]),(26,[(0,1,3)]),(35,[(1,0,1),(0,3,4)]),(35,[(3,0,1)]),(5,[(3,0,4),(2,2,3)]),(7,[(2,0,3)]),(36,[(0,1,2)]),(12,[(3,1,3)]),(3,[(3,1,4),(0,2,3)]),(35,[(0,1,3)]),(41,[(1,2,3)]),(41,[(3,2,3)]),(35,[(3,0,3)]),(4,[(1,0,3)]),(33,[(2,1,2)]),(2,[(1,1,3)]),(33,[(1,1,2)]),(16,[(0,1,3)]),(2,[(1,1,3),(0,2,4)]),(42,[(3,1,2),(2,3,4)]),(12,[(2,1,2),(2,3,4)]),(38,[(0,1,2)]),(40,[(0,1,2)]),(21,[(2,0,2)]),(35,[(2,0,1)]),(42,[(3,1,2)]),(12,[(2,1,2)]),(42,[(0,2,3)]),(12,[(0,1,3)]),(24,[(3,0,3)]),(29,[(0,0,3),(0,1,2)]),(32,[(1,1,2)]),(31,[(3,1,3)]),(29,[(0,1,2),(2,0,4)]),(31,[(1,1,3)]),(4,[(1,2,4)]),(20,[(1,0,1)]),(5,[(2,2,3)]),(5,[(2,2,3),(1,0,1)]),(16,[(2,0,1)]),(32,[(2,0,1)]),(7,[(3,1,2)]),(26,[(2,1,2)]),(24,[(3,1,3)]),(23,[(1,0,2),(0,1,4)]),(19,[(1,0,1),(0,3,4)]),(5,[(2,0,2)]),(36,[(2,2,3)]),(20,[(2,1,3)]),(24,[(0,0,2)]),(32,[(2,0,2)]),(5,[(2,0,1)]),(5,[(1,0,3)]),(5,[(2,0,3),(1,1,5)]),(5,[(2,0,3)]),(44,[])]
def n120_t : Tabs := (n120_C.map (mkCut true n120_Z),[],[[]],[5,7,8,9,18,21,22,24,26,33,35,37,39,40,41,43,49,50,53,54,56,58],[0,1,2,3,4,6,10,11,12,13,14,15,16,17,19,20,23,25,27,28,29,30,31,32,34,36,38,42,44,45,46,47,48,51,52,55,57,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_tp : TabsP true n120_R n120_T n120_t :=
  mkTabsP (cutsGood n120_Z_ok (by decide +kernel)) (by decide +kernel)
def n120_PM : List Nat := [32,0x80,0x100,0x200,0x40000,0x200000,0x400000,0x1000000,0x4000000,0x200000000,0x800000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x80000000000,0x2000000000000,0x4000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x400000000000000]
def n120_QM : List Nat := [1,2,4,8,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x4000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x8000000000000,0x10000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n120_C16 := toC16 n120_t.cuts
def n120_K16 := toC16 (n120_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_cfg : DagCfg true n120_R n120_T n120_E n120_t 219 219 4398046511103 22 42 4398046511104 0x40000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n120_PM n120_QM n120_C16 n120_K16 := mkDagCfg n120_B n120_tp (by decide +kernel)
def n120_d4_0 : List (List Nat) := [[w102,w122,w131,w164,w205],[w35,w102,w135,w154,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l4_0 : LevelN true n120_T 4 n120_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n120_cfg (LevelN_nil true n120_T 3) rfl rfl (by decide +kernel)
def n120_d4 : List (List Nat) := n120_d4_0
theorem n120_l4 : LevelN true n120_T 4 n120_d4 := n120_l4_0
def n120_x4 := toC16 n120_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len4 : 2 = n120_d4.length := by decide +kernel
def n120_d5_0 : List (List Nat) := [[w71,w105,w135,w164,w205,w241],[w50,w102,w105,w131,w164,w205],[w102,w122,w135,w164,w205,w241],[w35,w102,w105,w131,w135,w205],[w102,w135,w154,w164,w205],[w60,w105,w106,w164,w205,w229],[w106,w122,w131,w164,w205,w241],[w35,w106,w135,w154,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l5_0 : LevelN true n120_T 5 n120_d5_0 :=
  levelStep_fast (nl := 2) (nx := n120_x4) (hintWords 256 8 [0x878c3cdcdb8783db,0xdcdbdc]) n120_cfg n120_l4 n120_len4 rfl (by decide +kernel)
def n120_d5 : List (List Nat) := n120_d5_0
theorem n120_l5 : LevelN true n120_T 5 n120_d5 := n120_l5_0
def n120_x5 := toC16 n120_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len5 : 8 = n120_d5.length := by decide +kernel
def n120_d6_0 : List (List Nat) := [[w35,w106,w126,w135,w205,w241],[w106,w135,w136,w164,w205,w241,w245],[w1,w71,w106,w135,w164,w205,w241],[w51,w102,w106,w135,w164,w205,w241],[w1,w106,w121,w135,w164,w205,w241],[w71,w106,w135,w164,w205,w241,w245],[w102,w105,w135,w164,w205,w233,w241],[w106,w121,w135,w164,w205,w241,w245],[w50,w102,w106,w131,w164,w205,w245],[w50,w102,w105,w135,w164,w205,w241],[w35,w102,w106,w131,w135,w205,w245],[w102,w105,w131,w135,w164,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l6_0 : LevelN true n120_T 6 n120_d6_0 :=
  levelStep_fast (nl := 8) (nx := n120_x5) (hintWords 256 8 [0x2f0503004c4b0303,0x3c1d038283db03db,0x3dd41dc86258508,0x3cde2e868adc3c08,0x18c5c5c3c343c01,0x808348d0134df34,0xde87dc343487]) n120_cfg n120_l5 n120_len5 rfl (by decide +kernel)
def n120_d6_1 : List (List Nat) := [[w35,w102,w105,w135,w205,w241],[w99,w106,w135,w164,w205,w241,w245],[w106,w108,w135,w164,w205,w233,w241],[w74,w105,w135,w164,w205,w233,w241],[w80,w106,w135,w164,w205,w241,w245],[w74,w106,w135,w139,w164,w205,w241],[w50,w106,w108,w135,w164,w205,w241],[w50,w74,w105,w135,w164,w205,w241],[w35,w106,w108,w135,w205,w241],[w35,w74,w105,w135,w205,w241],[w106,w164,w173,w229,w242],[w39,w105,w106,w135,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l6_1 : LevelN true n120_T 6 n120_d6_1 :=
  levelStep_fast (nl := 8) (nx := n120_x5) (hintWords 256 8 [0x1d31050503031d31,0x395082f1dde311d,0x1d75940801083c1d,0x10803080301083c,0x4b03038a08019803,0xb41d311d1d75754c,0xb666666666a3b5b5,0xb9a4a3b8b5a3b7a3,0xb4b5b466666666b5,0x6680b5b580b5b5b5,0x6666666666666666,0x5b8b5a41fa4b566,0x1d05050305054b05,29]) n120_cfg n120_l5 n120_len5 rfl (by decide +kernel)
def n120_d6_2 : List (List Nat) := [[w60,w105,w106,w164,w205,w233,w241],[w105,w106,w135,w164,w205,w229],[w5,w106,w135,w164,w205,w229],[w105,w106,w135,w167,w205,w241],[w50,w105,w106,w131,w164,w205,w241],[w106,w122,w135,w164,w205,w241],[w106,w135,w148,w164,w205,w241,w242],[w35,w105,w106,w131,w135,w205,w241],[w35,w57,w106,w135,w205,w241],[w106,w135,w154,w164,w205,w241],[w105,w106,w131,w159,w164,w205,w241],[w35,w60,w105,w106,w135,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l6_2 : LevelN true n120_T 6 n120_d6_2 :=
  levelStep_fast (nl := 8) (nx := n120_x5) (hintWords 256 8 [0x6ce033a4a4e04403,0x6c3c3c6c6c3f3f02,0x3f19193f3fc1c16c,0xc4c3c3a4a4023c3c,0x53cc319193c3cc4,0xdc83e14b03348f05,0x101dd6301010144,0xe24b4b33e1636305,0x1012c310303de31,0x4405010101df3c01,0x8d03e2]) n120_cfg n120_l5 n120_len5 rfl (by decide +kernel)
def n120_d6_3 : List (List Nat) := [[w35,w75,w105,w106,w135,w205,w241],[w37,w105,w106,w135,w205,w241],[w106,w135,w164,w205,w219,w241],[w105,w106,w164,w205,w230,w241],[w12,w105,w106,w164,w205,w241],[w105,w106,w135,w169,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l6_3 : LevelN true n120_T 6 n120_d6_3 :=
  levelStep_fast (nl := 8) (nx := n120_x5) (hintWords 256 8 [0x1d0101034b311d05,0x4b013c0101630101,0x63636365ad05014b,0x3f4b4b3c3c3f8f63,0x3c44346f34340e33,0x33c3c05054b4b34,75]) n120_cfg n120_l5 n120_len5 rfl (by decide +kernel)
def n120_d6 : List (List Nat) := ((n120_d6_0 ++ n120_d6_1) ++ (n120_d6_2 ++ n120_d6_3))
theorem n120_l6 : LevelN true n120_T 6 n120_d6 := (LevelN_append (LevelN_append n120_l6_0 n120_l6_1) (LevelN_append n120_l6_2 n120_l6_3))
def n120_x6 := toC16 n120_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len6 : 42 = n120_d6.length := by decide +kernel
def n120_d7_0 : List (List Nat) := [[w38,w106,w135,w205,w241,w242],[w35,w82,w106,w135,w205,w241,w245],[w1,w106,w135,w153,w164,w205],[w106,w135,w153,w164,w205,w241,w245],[w106,w135,w153,w164,w205,w245],[w106,w135,w164,w200,w205,w241],[w106,w135,w158,w164,w205,w241],[w106,w135,w144,w164,w205,w241,w245],[w106,w135,w164,w192,w205,w241],[w35,w59,w106,w135,w205,w241,w245],[w106,w126,w135,w164,w205,w241],[w31,w106,w135,w188,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_0 : LevelN true n120_T 7 n120_d7_0 :=
  levelStep_fast (nl := 42) (nx := n120_x6) (hintWords 256 8 [0x500000505000005,0x505050518020218,0x20501010502,0x6000200180000,0x6010005010006,0x6000600020018,0x218021800010002,0x201010202010102,0x3030303092d172d,0x2d2f2f2d09092e09,0x2c05050930090c09,0x3032c3109090925,0x106000001060b01,0x33012533013c013c,0x33013b0133,0x600060006000600,0x600060006000600,0x600060006000600,0x3b3b3c1b3c1b3c00,0x30103253b3b3d1b,0x343c3f013f013c01,0x32e342e3403342e,0x12d2f2f2d030505,0x4125400301010301,0x402e3c3c0b3c4125,0x3401343c01013c2e,0x250141013f013c01,0x14301012e014201,0x342e342e34013301,0x342e342e34413441,0x3c413c25412e0101,0x413c01013c402e2e,0xb0b0b2525412e40,0x10301032e010133,0x101150101030103,0x103010301030105,0x103030505030103,0x2e342e342e340301,0x514030505032e34,0x305030503050503,0x1401030103010301,0x1010301032e142e,0x301030105010115,0x301030103010301,0x3444030301010301,0x342e342e342e3403,0x30105030501032e,0x301030103010301,0x325032525032e1c,0x301032e402e3f3f,0x3434340808030301,0x2d03050503343401,0x1080303032d2f2f,0x2525401c03080105,0x30103403c08083c,0x115010103010301,0x301030103010501,0x303050503010301,0x3409340934030101,0x903050503093409,0x503050305050305,0x103010301030103,0x92d172d0b141d14,0x9092e092c2c0909,0x30090c092d2f2f2d,0xdb2c090505050909,0x2c2c2c4309250909,0x103010501011501,0x103010301030103,0x103010301030103,0x105030501030103,0x103010301030103,0x934093403340903,0x309090309340934,0x353f09030903db09,0x305031505033f4d,0x305030101050305,0x1d08031405030505,0x101030103080503,0x4601030501010105,0x301030103011503,0x3425342534030101,0x3010301033f0808,0x3f08083f010301]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_1 : List (List Nat) := [[w8,w31,w131,w135,w164,w205,w241,w242],[w106,w135,w183,w205,w241,w242],[w78,w106,w135,w164,w205,w241,w245],[w106,w135,w152,w164,w205,w241,w242],[w68,w104,w106,w135,w164,w205,w241],[w68,w106,w135,w164,w205,w241],[w38,w104,w106,w135,w205,w241],[w106,w135,w164,w205,w223,w241],[w1,w38,w106,w135,w205,w241],[w106,w135,w163,w205,w222,w241],[w38,w106,w135,w205,w241,w245],[w38,w41,w106,w135,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_1 : LevelN true n120_T 7 n120_d7_1 :=
  levelStep_fast (nl := 42) (nx := n120_x6) (hintWords 128 9 [0x3066c204060ea09,0x310103830e0c183,0x4060cf030614184,0x41610207081c205,0x706102840610f84,0x5060c2031010383,0x706104080814183,0x1020c1841010187,0x30a141b45cb9a03,0x1020c1835abd781,0x162cb5688100c183,0x600080035ab4408,0x10003060c18306,0x50a0c408cd98339,0x82010d800808383,0x1b440808104001e6,0x50204000cd9a3b8,0x202080000200080,0x104041010404101,0x104040000404082,0x202080820208082,0x1d404082033c081,0x42810000301,0x202082810a08082,0x1010404101,0x2001b2000c00300,0x600180060018006,0xc003000403200,0x643794de5c808164,0x20a04085040b202,0x50a000050a00005,0x502142850a14102,0x104041010000106,0x600000000208082,0xc003000c00100,0x6b05ac0060018002,0xc003000000002,0xa04006da00361,0xc003000c00301,0x1001806d0184006,0x61dbb70800c00300,0x63378c29402140e3,0x6dc3b70ed020709b,0x502782810250094,0x10c000010a14085,0xa7809e02780ed,0x6dda143000014300,0x1e0a7829e,0x6001800601b4006,0x6d32003000c03680,0x6000c0000003699,0x602001000600b83,0x3000c0030018080,0x4001001400300,0x2040c0060018001,0x17065c101320410a,0xa04281010208b83,0x502042810404102,0x55ebd6850a14285,0x10a142850a142ad,0x1602d00b40a14281,0x430205f817e05781,0x345cbd7b40214081,0x2f2c140810ab9a2e,0x102157810215796,0x20a142850a14105,0x50a142850a14285,0x504142850a14102,0x20a082828614105,0x6fde141050408102,0x70dfc3782045b7ef,0x71dfc77f1040b7ef,0x458116]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_2 : List (List Nat) := [[w38,w106,w135,w205,w222,w241],[w2,w38,w106,w135,w205,w241],[w36,w38,w106,w135,w205,w241],[w0,w38,w106,w135,w205,w241],[w106,w135,w164,w205,w217,w241,w245],[w106,w135,w164,w205,w225,w241],[w106,w135,w165,w205,w241,w242],[w106,w135,w164,w205,w237,w241],[w106,w135,w166,w205,w241,w245],[w106,w135,w164,w205,w212,w241,w245],[w8,w74,w104,w135,w164,w205,w241],[w8,w106,w135,w164,w188,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_2 : LevelN true n120_T 7 n120_d7_2 :=
  levelStep_fast (nl := 42) (nx := n120_x6) (hintWords 128 9 [0xa0a000050a00005,0x20a040850428102,0xa00000000a14285,0xc040050200100,0x2000800a0018006,0x104003000c00080,0x2020810a0428101,0x602141010414081,0x104000010a04000,0xc080820208082,0x204283000018300,0x1e3c78f0a,0xa0018006000800a,0x214003000c00100,0x20a141050a1410a,0x204082820a0a185,0x50a142850414102,0x50a081050a14285,0x2d7bf7efde14285,0x205bf7f0dfc3782,0x2d60b5f1dfc77f1,0x4302040850214285,0x10a057810a04281,0x50a140810a14085,0x532157af0a14285,0x13205a016814285,0x2f5ed00bf02fc0af,0x2f32bccae68b9a2e,0x3432fc081020c083,0x50664cb468b9a2e,0x2f06b57ad325c283,0x1060c08106040af,0x3025c197020c083,0x10a040950204181,0x3406d1703020c083,0x2e680c08106b97af,0x3338c1af320d734,0x1706642830214099,0x635f8c181020cb83,0x106041af,0x4000800a0014005,0xc040050200300,0x4000800a0014005,0x214000800400200,0x502082050a10502,0x104105020814101,0x3020c1010210101,0x106041810604181,0x3020c0850204a81,0x2e5ebda030a14181,0x35cd17340604083,0x30a141850a0d794,0x2fc60c0810614185,0x35c0c083020d7e3,0x1606bc183060c1a5,0x5060ca833a0ce83,0x2e5ebd7030a14183,0x306142835c95725,0x506141ad0a0d7ad,0x165e58283060c283,0x30a141830abc1af,0x341020183020c083,0x50664cb678b9a2e,0x2f02b57ad1020283,0x80214088060c1af,0x80204408060ce03,0x5310204081000075,0x30204443060c461,0x5060c1b40694183,0x10604083380c183,0x3060c18b07d4181,0x630204183060c195,0x620a03040a183]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_3 : List (List Nat) := [[w8,w106,w135,w164,w173,w241,w242],[w106,w135,w136,w164,w205,w241,w242],[w8,w106,w131,w135,w164,w205,w241,w245],[w8,w12,w106,w164,w205,w241,w242],[w106,w110,w135,w164,w205,w241,w245],[w106,w135,w164,w191,w205,w241],[w106,w113,w135,w164,w205,w241],[w106,w135,w164,w186,w205,w221,w241,w242],[w106,w135,w186,w205,w241,w245],[w104,w106,w135,w164,w205,w221,w241],[w102,w106,w135,w164,w188,w205,w241],[w1,w102,w106,w135,w164,w205,w233,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_3 : LevelN true n120_T 7 n120_d7_3 :=
  levelStep_fast (nl := 42) (nx := n120_x6) (hintWords 256 8 [0x577060606060707,0x1f10781007060905,0x535305100e05,0x1616100607070606,0x606000300030707,0x8000606060606,0x702000403050503,0x201010200020804,0x34333403dc0348dc,0x47c03193c0c0925,0x97c167c07070604,0xe7c047c7d04077c,0x7c071606077c147c,0x1616077c06060707,0x3c3f010101030103,0x5053c03342e2e34,0x2d2f2f0309031605,0x3434030101030101,0x2d2d141616162d2d,0x301160301030103,0x105010115010105,0x103010301030103,0x301010303050503,0xb340d342d34162d,0x2d03052d03050503,0x30516030505032d,0x2d01030103010301,0x501011501162d16,0x301030103010301,0x301030103010301,0x501030103010301,0x301030103010503,0x2d03341603010301,0x33f3440342d3416,0x316032d2d03162d,0x260503162d162d16,0x3f03070202030203,0x3f03030303033f03,0x15033c030c033f03,0x503050305030305,0x253c253625360305,0x30505033c250c0c,0x5032d0503052d03,0x503030305030503,0x30505033c0c0c3c,0x26c6d0203050503,0x3020301020102,0x2000676020002,0x20b020205020203,0x2503030300080206,0x303050303033403,0x6c03030101031c03,0x303030301016303,0x1033f0303150303,0x303033434010375,0x33d6d060003081d,0x83c06dd0000]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_4 : List (List Nat) := [[w1,w50,w102,w106,w135,w164,w205,w241],[w102,w106,w131,w164,w198,w205,w242],[w16,w102,w106,w135,w164,w205,w241,w242],[w71,w106,w135,w164,w205,w241,w242],[w102,w106,w135,w164,w205,w233,w241,w245],[w106,w121,w135,w164,w205,w241,w242],[w50,w102,w106,w131,w164,w205,w242],[w50,w102,w106,w135,w164,w205,w241,w245],[w102,w106,w131,w135,w164,w205,w236,w242],[w35,w102,w106,w131,w135,w164,w205,w242],[w102,w106,w131,w135,w164,w205,w245],[w73,w102,w106,w135,w164,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_4 : LevelN true n120_T 7 n120_d7_4 :=
  levelStep_fast (nl := 42) (nx := n120_x6) (hintWords 256 8 [0x3060300df0003de,0x4060406643b3c08,0x404045c5c0400,0x606040480040400,0x4141040604040404,0x905040239040441,0x400000404000003,0x402040704050403,0x2040a0404000000,0x4dd7f0000040101,0x2f0925092e7fe004,0x8284e1e0032f0316,0x300040c3c1d03,0x50404000004df7f,0x404070402040304,0x1f04020101040000,0x40004007fe20404,0x4041d8104040404,0x2500040604040406,0x404666604040404,0x88e3414104040606,0x3c0c033f032de203,0xe3e42d2e0925033c,0x4040680045c1067,0x3c340ce510040666,0x3434343c01343334,0x18080415c255c3c,0x3434e68b34013434,0xe334344134343434,0x28b6fe541]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_5 : List (List Nat) := [[w102,w106,w116,w135,w164,w205,w241,w242],[w35,w102,w106,w135,w205,w241,w245],[w102,w105,w135,w164,w205,w241],[w106,w107,w135,w164,w205,w213,w241],[w104,w106,w135,w164,w205,w213,w241],[w106,w135,w164,w190,w205,w241],[w16,w74,w106,w135,w164,w205,w241,w242],[w99,w106,w135,w164,w205,w241,w242],[w74,w106,w135,w164,w205,w233,w241,w245],[w80,w106,w135,w164,w205,w241,w242],[w74,w84,w135,w164,w205,w241,w242],[w50,w74,w106,w135,w164,w205,w241,w245]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_5 : LevelN true n120_T 7 n120_d7_5 :=
  levelStep_fast (nl := 42) (nx := n120_x6) (hintWords 256 8 [0x1d2d178e172d8e07,0xc0c03030303172d,0x2d2f2f2d092e2e09,0xc1d1d05051d1d8e,0xe51d1de71d318e0c,0x50315030303031d,0x1503038f038f0303,0x315031503050305,0x8f03150390150815,0x1503150303030303,0x1d03150803150803,0xe63ce48fe18f038f,0x31d7e033c900808,0x83c75030803e71d,0x3000008023c08,0x102010102430002,0x203000200060102,0x204040400000502,0x101026c08020408,0x3000001020102,0x203000200060002,0x208020800000502,0x103010301030208,0x105010115010103,0x103010301030103,0x301010303050503,0x3c34753414340d34,0x503051403050503,0x3051d0305050305,0x1401030103010301,0x1e000208003c7575,2,0x200080008000300,0xa040000040000,0x10002,0xe8012f01092e08e8,0xc3c1d0c94eae90e,0,0x800020003000800,0xe01000004000400,0x5020000,0x8eb00040600,0x400080000080000,0x826000004000000,0xec012601012deb01,0x67eeed0e]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_6 : List (List Nat) := [[w35,w74,w106,w135,w205,w241,w245],[w106,w108,w135,w164,w205,w241],[w74,w105,w135,w164,w205,w241],[w35,w106,w135,w188,w205,w241],[w17,w106,w135,w164,w188,w205,w241],[w106,w135,w164,w205,w218,w241],[w1,w106,w135,w164,w205,w229],[w51,w106,w135,w164,w205,w241],[w1,w50,w106,w131,w164,w205,w241],[w106,w132,w135,w164,w205,w241],[w106,w135,w164,w202,w205,w241],[w1,w106,w164,w205,w230,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_6 : LevelN true n120_T 7 n120_d7_6 :=
  levelStep_fast (nl := 42) (nx := n120_x6) (hintWords 256 8 [0xb080c0c172d172d,0x2f2d092e2e090c0c,0x5051d1d1d8e2d2f,0xc1d0c8eef1d4305,0x11d1d1d1df01d43,0x301030105010115,0x301030103010301,0x301030103010301,0x301050305010301,0x301030103010301,0x34ed34e93403341d,0x1d031d1c033c0808,0x8083c75030803ef,0x80108011d1d013c,0x801080501050801,0x801081515080801,0x801080108010801,0x341d340108010801,0x80834ee34ea3475,0x75f01d751d43753c,0x993c08083c750808,0x9905991505990505,0x9905059905059905,0x505991d05991405,0x50513052b25252b,0x1d1d991414990505,0x1499050505051d1d,0x599252b252b9914,0x505050599050505,0x301010314991499,0x5056c03346c2534,0x30101031c036c05,0x19193f6c63637575,0x6c9a0b5e14140202,0x1b019d756375635e,0x140161011b016301,0xb010e0101140101,0x61639d1d63010b01,0xb14010114611414,0x63616363610b0b0b,0x630b630514010501,0x611461140101610b,0xb19190114011414,0xa42519a4a30000a3,0x19a4196d6da41919,0x1919a41b,0x6d0019001b006e,0xa33300a3001b003c,0x19006d0019a300a5,0x6d19001ba31b00a3,0x6d193c6e1b3c196d,0x51400000d336d19,0x33053365a80000a8,0x3333643b3b646505,0x65000000003333,0xde003b00640025,0x6400a800a8009f,0x3b6400a800a800a8,0x3b6425652565643b,0x606060e0e333b64,0x6a9a9a106330e25,0x6d06060800080006,0xabaa25494900006d,0x6060506060606ab,0x606060606060606,0x606060606060606,0x50e490606060606,0xe0e0e0e0e49050e,0x6060606060e0e0e,0x4906060606060606,0x3c3c491b49ac49ac,0x651b1b1b1b3c1b1b,0x5141b0d3c651b1b,0x1b1b3c6419196464,0xa03d3c65a03d653c,0x1b1b3c641919643c,0x64053c650546653c,0x643c651b65646565,0x6419193c3c641919,0x3365141414196419,0x643b3b646533ad25,0x3cad3cada00000ad,0x3b0064001b0065,0x1b003c00000000,0xa0000065643b3b64,0x3b0000643c651b65,0x1b001b3c3b643b64,51]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_7 : List (List Nat) := [[w1,w12,w106,w164,w205,w241],[w106,w164,w173,w233,w241,w242],[w27,w106,w135,w164,w173,w241,w242],[w32,w106,w164,w205,w229,w242],[w58,w106,w164,w205,w241,w242],[w106,w129,w164,w205,w229,w242],[w105,w106,w129,w135,w164,w205,w241],[w39,w106,w135,w205,w241,w245],[w105,w106,w135,w164,w205,w233,w241],[w106,w135,w164,w205,w229,w241,w245],[w106,w135,w164,w205,w229,w245],[w106,w135,w164,w205,w229,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_7 : LevelN true n120_T 7 n120_d7_7 :=
  levelStep_fast (nl := 42) (nx := n120_x6) (hintWords 256 8 [0x49060e0606060606,0xe0e64490e0e460e,0x606060e0e0e0e64,0x606640606060606,0x606060606060664,0x606066406066406,0x491b496449656406,0xb2b209ae64ae643c,0x7979170707070706,0x614b206b3061f06,0x907070707b2210e,0xb2b209b209b27979,0x6070716b2b216b2,0x707070707070707,0x1779f11f17170707,0xb2790e79b2177917,0x606060707b20e0e,0x1f07060905057706,0x210e0505141f7878,0x753530606050e0e,0x7060606ba070706,0xb507071616390607,0x66b51010b5a3b5a3,0xb5f1669d80791779,0xb5b5b5809db51f9d,0x797980a3b5b5b4b5,0xa39db5a3bda3bca3,0xb4b57979b4b5a5a4,0xb5b517b5b5b5b4b5,0xa479b57980798017,0x109db5a41fa4b579,0x709101009100606,0x210101010070202,0x706160609021010,0x20622061f070202,0x2020702190e0614,0x160e021609160907,0x202070207160209,0x66020e0e02020202,0x66a380a3b4666666,0x2a3bfa3be660202,0x1066660219a4a3b8,0x6666666666666666,0x266660266666610,0x80b480b466020266,0x2668002b480a402,0xa402020202020266,0x103340eb802a419,0x10301036f340103,0x5033434348f4434,0x3f08083463340305,0x4b4b4d3434346334,0x505050505050505,0x2d05052f052f2d05,0x52f050505050505,0x2f16092e2e090505,0xf2051d1d1d1d162f,0x2e2f2f0905050505,0x50505052e092e09,0x52f05052f162f16,0xe0e05050505052f,0x1030103026cf333,0x103011519036c6c,0x63346c6ceae14319,0x1944833363636334,0x3051c19031944a2,0xf43f193434f21905,0x301031990081908,0x17193f3c3f3f3c01,0x34163c2e34808017,0xc2b433c22eb42dc2,0x503050319192e84,0x2f2d19173cb417b4,0x2f2f2f802f802f2d,0x1c033c0105011903,0xb42e2eb419a4a419,0x802f2f80b41717b4,0xa4a4f4193c3f3f3c,0xb417b417b4b41919,0x2eb4802e2f2f80b4,0x2eb42eb42e85b433,0x17b419802f2f19b4,0x802f801917193cb4,0x19a4192fa42f802f,0xc5a40404a4f519a4,0x419c6c619c51b1b,0x19a4a40b19040b0b,0xc7041fa43304a419,0xb04041904c60419,0x1904a404a4040b04,0x1904c50b0419c6c6,0x19c6040b19a419a4,0x190b19c6a4c61904]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_8 : List (List Nat) := [[w106,w135,w167,w205,w241,w245],[w11,w105,w106,w135,w164,w205,w241],[w106,w135,w137,w164,w205,w241,w245],[w42,w106,w135,w164,w205,w241],[w106,w135,w164,w199,w205,w241],[w50,w106,w131,w164,w205,w241,w245],[w106,w135,w139,w164,w205,w241],[w50,w105,w106,w135,w164,w205,w241],[w45,w106,w135,w164,w205,w236,w241,w242],[w35,w45,w106,w135,w164,w205,w241,w242],[w81,w106,w135,w164,w205,w241],[w106,w135,w164,w175,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_8 : LevelN true n120_T 7 n120_d7_8 :=
  levelStep_fast (nl := 42) (nx := n120_x6) (hintWords 256 8 [0x505050534343434,0x341d3436342f2f16,0x50505050505f605,0x934092f2f340505,0x2d05050505050934,0x50505052d052f2f,0x2f1605052f050505,0x5052f052f052f16,0x103030101030505,0xf605340334340301,0x83419341c033405,0x234344d340e3f08,0x34343444348f4434,0x1031944344d6334,0x2e343c3f3f3c0103,0x30505032e2e2f34,0x1032d2d2d2f2f2d,0x141616162d2d0301,0x30505032d2d,0x3030503050303a8,0x803080364033b,0x300030003000000,0x300030003000300,0xa800a80064000500,0x364030503000800,0x33b080864050308,0x303030303ca032e,0x32e030305030315,0x516030b031d032d,0x2d03050503030505,0x32eca2eca2dca2e,0x2d2d03052d030505,0x2d03050305030503,0x2e2d2e2d05030503,0x8634345c5c850980,0xf767e3800e80860c,0x909092e092f2f0e,0xe09090986090986,0xca032e030e0e8686,0x303033303031503,0x67032d032e030303,0xca0303ca2e03ec03,0x2eca2dca2e2d03ca,0x305030503032eca,0x330333032d032e03,0x16032d2d032e2d03,0x63032e2d2e2d1603,0x10315036301f801,0x305050319630301,0xe0e3f0808633434,0x6334eee463636363,0x44bb4b4433f76334,0x31e02060202034b,0x8e1e050509030706,0x306030603050503,0x30e030305030503,0x30603080308030e,0x306030303030306,0x505030803080306,0x808060606060603,0x308030503050306,0x334033c08081405,0x315030303030334,0x334033403030503,0x303050503340334,0x3409340934030505,0x903050503093409,0x503050305050305,0x503050305030503,0x3ccbcb14]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_9 : List (List Nat) := [[w87,w106,w131,w135,w164,w205,w241,w242],[w35,w106,w131,w135,w205,w241,w245],[w105,w106,w131,w135,w164,w205,w241],[w57,w106,w135,w164,w205,w241],[w54,w105,w106,w135,w164,w205,w241],[w35,w105,w106,w135,w205,w241],[w105,w106,w135,w159,w164,w205,w241],[w60,w105,w106,w135,w164,w205,w241],[w105,w106,w135,w164,w205,w227,w241],[w66,w105,w106,w135,w164,w205,w241],[w75,w105,w106,w135,w164,w205,w241],[w105,w106,w135,w164,w201,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_9 : LevelN true n120_T 7 n120_d7_9 :=
  levelStep_fast (nl := 42) (nx := n120_x6) (hintWords 512 7 [0x300c040200df204,0x245a171680c3c04,0xb10c86048250c86,0x75ca094710c122c,0xbc5e2d0482458fa,0x140a09048b8122d,0x250c867d8b01205,0xb0588643024120c,0xdf8340080c680e,0x1bc68347e8042a34,0xd088340080c0203,0xc10081a0d1cc3c,0x18c68191a00c0a05,0xd1ee341a1107e34,0x11088fa220d01008,0xc06030a80d203f,0xc063401824060e,0xc1c03018140605,0xd0060e01838060e,0xc06030180c6803,0xd00634018d00634,0xd006091a0241203,0x2468091a0246809,0xdf609018241203,0x32c78090480c1209,0xc06010080c78cb,0x1406080400c0201,0xd0c6190c98c0605,0x2c16cf198381c34,0x1344a331e0f04a3f,0x95a0081a0206833,0x12cd84b3612cd84b,0x70966c259b0966c,0x140a6c259b0961c,0x6496fe128946205,0xc5fe1d0e8c49619,0x12c32192590c4a25,0x12de0430e875ce31,0x943a257d12c3219,0x402010c92c324b,0x3500201008040234,0x40201008042a01,0x406010a8940201,0x14020319bf49a33,0x47e010c804c601,0x40201128700208,0x140203008040201,0x4c6010c8040601,0x40201008fc0208,0x42a01378046801,0xd1e601479100201,0x5402017f1119e34,0x40263008080201,0x4d8010a8040201,0x42a01008040201,0xc3219198040234,0x4000205008043801,0x40208008fc0203,0xcc0201008040201,0x40601028046801,0x4023f008200203,0x4c60100804c601,0x12c96010a8040263,0x40205008040201,0x200208008052001,0x41001018041001,0x2002010080c0208,0x41001040040201,0x65fe1c008042a08,0x404c6010198cc665,0xcc66300854c603,0xcc683c1e0040601,0xfcc703318d20463,0x12c9605018140690,0x2010630c98c1008,99]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_10 : List (List Nat) := [[w17,w105,w106,w135,w164,w205,w241],[w106,w164,w205,w230,w241,w245],[w12,w106,w164,w205,w241,w245],[w21,w106,w135,w164,w205,w241],[w106,w135,w169,w205,w241,w245],[w106,w164,w205,w230,w241,w246],[w12,w106,w164,w205,w241,w246],[w91,w106,w135,w164,w205,w241],[w106,w135,w164,w171,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_10 : LevelN true n120_T 7 n120_d7_10 :=
  levelStep_fast (nl := 42) (nx := n120_x6) (hintWords 512 7 [0x40203018040203,0x6406340c8cc6803,0x2038030c8160805,0x8d8190c98cc608,0x1b032191e0f0d86c,0x582c0831820c66c,0xd85a2e170b42c16,0xf184c21e0fc5c2e,0xb47e3356ab60433,0xb82c2d168b85c2d,0x582c160b0582c2e,0xb45c2d170b42816,0xb85a2e168b85a2e,0xd85c33610b8663c,0x3095ac21e0b95a2e,0xd012341a0d06834,0x24682d1a0245a09,0x241234048d01234,0xb42c34168d01234,0xd2060e1a1f4683c,0x24122d168d01c0e,0x241209048245a2d,0xb42c2d0b0b41c09,0x381c0e070385a0e,0xc2a030180c2a03,0xc0a03018f0063c,0xc5a030b00c0605,0xfc063f018f006d5,0xc2c030180c0603,0x58063c01b54062d,0xf05a160b0b40616,0xc2c2d018f1aad5,0xb42c030b00c5a2d,0xfc5c2e1b0585a16,0xbc5e16028140a05,0x4100a3c060307816,0x140a05028140a05,0xb8782e178bc5c05,0x140a05028145c0c,0x140a2d028bc5e2d,0x145e05028140a05,0xbc0a2f0b0bc2c05,0x580a05028145e05,0x1c0e07038582c16,0x2c16040d810081b,0x5036140a0502804,0x1008160381c0e07,0x582c040b0580816,0x1008070b0582c16,0x1c0e040381c0807,0x7c0804058100e07,0x5008040a0102804,0x38080e020382804,0x100e04038101c04,0x38080e020100804,0x1c0e160b0582c04,0x38080b058100e07,0x1c0e0e070381c14,0x3808160b0100e07,0x1c0816070381c0e,0x100e070381c0807,0xc0a0501838080e,0xc0a0301834060d,0xcc8030a80c0605,0x34060d018200608,0xc36030180c0603,0x140608018200664,0xf0c80d069900605,0x1900605018f01008,0x2010640280c1003,0xc060d01834063c,0x1406030a80c0603,0x354062d018580603,0xc06050280c7803,0xb42c161680c0a05,0x140a031e355aa3c,0xc5a2d018145a03,0x1406050b00c0a05,0xb40a030280c5a03,0x585a16]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7 : List (List Nat) := (((n120_d7_0 ++ n120_d7_1) ++ (n120_d7_2 ++ (n120_d7_3 ++ n120_d7_4))) ++ ((n120_d7_5 ++ (n120_d7_6 ++ n120_d7_7)) ++ (n120_d7_8 ++ (n120_d7_9 ++ n120_d7_10))))
theorem n120_l7 : LevelN true n120_T 7 n120_d7 := (LevelN_append (LevelN_append (LevelN_append n120_l7_0 n120_l7_1) (LevelN_append n120_l7_2 (LevelN_append n120_l7_3 n120_l7_4))) (LevelN_append (LevelN_append n120_l7_5 (LevelN_append n120_l7_6 n120_l7_7)) (LevelN_append n120_l7_8 (LevelN_append n120_l7_9 n120_l7_10))))
def n120_x7 := toC16 n120_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len7 : 129 = n120_d7.length := by decide +kernel
def n120_d8_0 : List (List Nat) := [[w92,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w228,w241,w242],[w8,w106,w135,w164,w205,w241,w242],[w65,w106,w135,w164,w205,w241,w242],[w104,w106,w135,w164,w205,w241],[w106,w135,w164,w181,w205,w241,w242],[w106,w135,w164,w205,w215,w241,w242],[w79,w106,w135,w164,w205,w241,w242],[w82,w106,w160,w164,w205,w241,w242],[w1,w82,w106,w135,w164,w205,w241],[w82,w106,w135,w164,w205,w236,w241,w242],[w35,w82,w106,w135,w164,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_0 : LevelN true n120_T 8 n120_d8_0 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 256 8 [0x3100707030a0703,0x305030703060707,0x703070707090307,0x7030b0807030c08,0x603050307030e03,0x607030303030603,0x308030707070307,0x303150303140308,0x607070707030610,0x303061003100808,0x316030803070307,0x808071603031603,0x808030307070307,0x600060000000003,0xa02070607001706,0x600060707000700,0x600060100060100,0x20007000600,0x606000a000a0006,0x700010002000600,0x130a090a070202,0x16db0a050a0a000a,0x201190102171617,0x20702070a0a0217,0xa000b0a02010102,0xd050a010a000c0a,0xa00130e0a010a00,0x207070302010102,0x2060a0a02100a0a,0x209030a0205030a,0xa020c080a020a0a,0xa020e020a020b08,0x303060306030502,0xa02070303170317,0x208030803070607,0x610030219030315,0x808060702020703,0x202030206100210,0x1903021703080307,0x202080207170203,0x2080802020202,0x700060007000a07,0x700050707000600,0x707000707070907,0x107000b0707000c,0x507010700130e07,0x60006000000000d,0x706070700070700,0x100060100060006,0x7000600060006,0x6000600060007,0x1616070707070001,0x1616011601161616,0x701010707070707,0x50f0d0d14010114,0xd0513050506050d,0x50b051405140505,0x50515060606060b,0x1b060b0615061406,0x60d060d05050606,0x1c05140b060d0614,0x141d14051d050b05,0x903000000000b,0x5000900000503,0x300030003060005,0x1e03000503000300,0x50500060300,0x609000500050006,0x300060006000600,0x503050503000500,0x509030505030503,0x703050303050303,0x90307000a030a00,0x503050009030500,0x1d1f050005030500,0x503030505031f1d,0x9000000000305,0xa0200150a0017,0x7000a000a001500,0xe000d020015001f,0x60a000600060019,0xa000600000a0200,0x6000607000a00,0x202090a00060002,0xa000a00090a0a0a,0xe0217091709050a,0xa0a0a0217020919,0x2020202200a0a02,0xc0a0a000b0a02,0xe020a0005020a,0x700020e0e020a,0x700150007000a,0x70700060007000a,0x707070907070005,0xb0707000c070700,0x700130e07070700,0xd050707,0x700070700160009,0x14140015001f0015,0x6000600210e00,0x6000607000707,0x707000600060006,0x1609160907090707,0x707161609160e09,0x707070707070722,0x60600140e0e14,0x300030003240606,0x300030003000300,0x3060600000100,0x3000300030003,0x6010006010003,0x6000600060003,0x601000608000606,0x2503100300060100,0x12601031b030803,0x1031008081b0d03,0x603030101030301,0xe0306030e000e00,0x30606000e000306,0x30e03030e032703,0x60600080308030e,0x31e000603060600,0x319000603210006,0x30f000603210006,0x6000606001b0006,0x3000300030600,0x3000300030003,0x6000600060006,0x803270327030008,0x10091b08081b1b03,0x207090505090909,0xa02000609030702,0xc091610000a0203,0x91002091e022809,0x2729000300030909,0x1003090300060006,0x81b030309091009,0x307030e10031008,0x907000717001707,0x6030000030603,0x81b030309100600,0x1009030e0e031b08,0xa07090505090909,0x1e052a090c09070a,0x2509090909250509,0x2c0909031003272b,0x909dc]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_1 : List (List Nat) := [[w82,w106,w135,w164,w205,w241,w245],[w1,w106,w135,w160,w164,w205,w241],[w33,w106,w135,w164,w205,w241,w242],[w106,w135,w149,w164,w205,w241,w242],[w13,w106,w135,w164,w205,w241,w242],[w106,w135,w153,w164,w205,w241,w242],[w106,w135,w153,w164,w205,w242],[w106,w135,w156,w164,w205,w241],[w106,w135,w160,w164,w205,w241,w245],[w106,w135,w164,w172,w205,w241,w242],[w106,w135,w164,w205,w209,w241,w242],[w106,w135,w143,w164,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_1 : LevelN true n120_T 8 n120_d8_1 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 256 8 [0x903090934330903,0x903090305030503,0x903160909031909,0x903350909030c09,0x26340e0305030503,0x303030934090309,0x334033403340303,0x3030e0303150334,0x3409340934033409,0x303340903093409,0x30903dc09030909,0x363737360e090309,0x30e0e03030e0e03,0x106000001060d01,0x33012533010d060d,0x11b0133013b0133,0x60006000606001b,0x600060006060600,0x60006000600,0x6000600060606,0x2106000600060006,0x210606001e060600,0x606060019060600,0xf1b06060600dd1b,0x1b1b253b3b3d0600,0x5053b1b3b1b1b1b,0x505090505050605,0x505060505051005,0x50a050a05070505,0x505050c05050507,0x505050d0505050b,0x606060505130505,0x3906050505050506,0x5061b061b061006,0x50505051e050505,0x610061006100505,0x505050505100610,0x505050505050539,0x1b05050505050505,0x505050505101d10,0x706060606050505,0x1607070a07060707,0x707060707061606,0x61414061b061b07,0x710070707062114,0x71006100607070a,0x610060707071007,0x707071006100610,0x707070907070705,0x1007070710070707,0x507070710070707,0x1616070707100707,0x1616161616161616,0x707070707070707,0x60a0a0214141414,0x100a0a02070a0a02,0x50a0a02070a0a02,0x20a0a02090a0a02,0x20b0a0a020c0a0a,0x605020a020e020a,0xa06170617060606,0x1b061b060a020a02,0x6021919063a0206,0xa020a020a100610,0x610021006100610,0x17170a020a020a02,0x219191902171717,0x20202020a020a17,0x404060219190202,0x40c0b06060b0406,0x10061b061b061b06,0x41b0b06060b0406,0x4061b3c060b0b06,0x610040604100406,0x404060406040604,0x610040604100406,0x4050b0904040604,0x40a100704090b05,0x504060604070b0a,0x1039053c0e040e3c,0x3e0b250b0b042510,0xb0b3cde3c0b0b04,0x1004390b10100b04,0xb3c0b04103c100b,0x60606060b3c0b04,0x6250638061b060b,0x33063a0b06100639,0x10061006100606dd,0x1006100610061006,0x100b380b250b1006,0x10390b0b0b0b3910,0x3a0b33df330b2510,0x60606061033100b,0x515050f0d060d05,0x60b061006140605,0x50605061005061b,0x1006100610061005,0x50d05e005051006,0xb050b0514051005,0x51d050b05100514,0x3409263410141014,0x109090901090133,0x13f012e01260125,0x13301014301013f,0x3409340934333334,0x342e342e342e342e,0x33050109092e0101,0x2e1901162e090105,0x1dfde333f160119,0x13301110c333f0c,0x533010501e13333,0x25092e4009330113,0xd0d0d3f09250925,0x2e0101332e402e3f,0x60306033301013f,0x603030503030603,0x603060305030503,0x503060306030603,0x505050303060303,0x505050506030603,0x606060606060603,0x503030505030606,0x305030503050305,0x305030305030305,0x307050a030a0507,0x305050c0305050b,0x1d05030503050305,0x303050503101d10,0x606060606030505,0xa0202060a060606,0xa0a020a02060a0a,0x606020606060607,0xa06060606020606,0x2070a060a020a02,0x60606060a0a020a,0x2020a0206060206,0xa0a020a02090a0a,0x1919021717171705,0x20a0a0a02170219,0xb0a02020202020a,0x5020a020c0a0a02,0x19020a020e020a02,0x707060606060219,0x606070706070a07,0x706070707070606,0x606060606060606,0xa07060707070606,0x707060606060707,0x606060607070706,0x507070706060606,0x707070709070707,0x710070707100707,0x705070707100707,0x1616161616070707,0x707071616161616,0x1414140707070707,20]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_2 : List (List Nat) := [[w106,w135,w144,w164,w205,w241,w242],[w1,w43,w106,w135,w164,w205,w241],[w43,w106,w135,w164,w205,w241,w245],[w106,w135,w164,w176,w205,w241,w242],[w106,w135,w164,w205,w211,w241,w242],[w106,w120,w135,w164,w205,w241,w242],[w106,w124,w135,w164,w205,w241],[w59,w92,w106,w135,w164,w205,w241,w242],[w8,w59,w106,w135,w164,w205,w241,w242],[w1,w59,w106,w135,w164,w205,w241],[w59,w106,w135,w164,w205,w236,w241,w242],[w35,w59,w106,w135,w164,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_2 : LevelN true n120_T 8 n120_d8_2 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 256 8 [0x608060406040408,0x608060806040608,0x808060406080608,0x806080806080406,0x604060406040604,0x406040604060406,0x408060404060404,0x504050806040406,0xa040a0807040908,0x805041006040708,0x506080604130e06,0x250804251010390d,0x83ce23c080b0408,0x8043908080b040b,0x8040804083c10,0x30d00060306030e,0x60600330003060d,0x3b03033303250303,0x600080308033303,0x603330006060006,0x606330006031e00,0x6081b0006061900,0x600060006083300,0x300030003060600,0x300030003000300,0x600060006000600,0x325033b03000800,0x33b08081b1b0308,0x309033333340909,0x3416030903050305,0x3433031634190319,0x33303e2340c030c,0x3409033303050305,0x303030309263433,0x3403340334033403,0x903033303031503,0x2e342e342e340334,0x400303342e032e34,0x250325032525032e,0x32e402e400d0d03,0x6030e0e03030e2e,0x505050505060606,0x505050505090506,0x1b061b0646063806,0x5051e0505050506,0x506050505050506,0x609060905050505,0x505050906090609,0x505090505050505,0x505050509050505,0x705050505050505,0x90507050a050a05,0x505050509050505,0x505050513050505,0x5051b1d1d1b0d05,0x606050505050505,0x20a061706090606,0xa02070a060a020a,0x61b061b060a0a02,0x90602190e060d02,0xa0a0202060a0906,0x70a0a020a02060a,0x206100210061006,0x90a0a0a0202090a,0x1709050a0a020a02,0x170209190e021709,0x20a021b0a0a0a02,0x20b0a020202020a,0x205020a020c0a0a,0xe0e020a020e020a,0x70a070607070702,0x1606090606060607,0x1b07070706070706,0x210e061414061b06,0x707070a07070706,0x707070507070706,0xc07070707070709,0xe0707070b070707,0x906090605070707,0x1006070607070707,0x707100610061006,0x1609160907090707,0x707161609160e09,0x70707071b070707,0xe060d05140e0e14,0x50906060606050f,0x60b061506140605,0x50506050e05061b,0xe050e05050d05e3,0x90505060e050e05,0xb060d0614060d06,0x509050905090509,0x61010060b141d14,0x703063803030306,0x31b080806070a0a,0x1014030606261906,0x2525090600000606,0xd1b1b1b1b000009,0x60306030d0101,0x1047260606001006,0x600000606103906,0x1b10000009102509,0x6060d0101101b10,0x207030646030303,0x6021b0808060702,0x603150206061919,0x600001015060603,0xe0148260606061b,0x1060e013a06,0x1490e01430e0106,0xe010e010e010e,0x606000606000606,0x60600210606001e,0x606002106060019,0x6001b0606001b,0x6000606060006,0x6000600060006,0x6000600060006,0x4349434900060006,0x1b1b1b1b1b491b49,0x905050909091009,0x906090007020207,0x1610090a02000a02,0x1e1e090228090c09,0x910090905020909,0x6432900100015,0x1009100909090006,0x104a101b09090909,0x170700071001010d,0x600090709071709,0x600000615000025,0x1b254a1b09090910,0x90910090d01010d,0x1609090505050909,0x2a090c09070a0a07,0x50509091e1e0905,0x432b250909250909,0x9e42c0909091009,9]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_3 : List (List Nat) := [[w59,w106,w135,w164,w205,w241,w245],[w31,w106,w135,w189,w205,w241,w242],[w135,w164,w189,w205,w228,w241,w242],[w8,w106,w135,w164,w189,w205,w241,w242],[w8,w135,w164,w189,w205,w241,w242],[w104,w106,w135,w164,w189,w205,w241],[w106,w135,w164,w182,w205,w241,w242],[w106,w135,w164,w205,w238,w241,w242],[w15,w106,w135,w164,w205,w241,w242],[w25,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w185,w205,w241,w242],[w26,w106,w135,w164,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_3 : LevelN true n120_T 8 n120_d8_3 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 256 8 [0x901090934330901,0x901090905010509,0x901160909011909,0x901350909010c09,0x901050113050901,0x263409010934e50e,0x2601260109010909,0x14301013f013f01,0x3409340934010e01,0x3409340934093409,0x909090909090101,0xe090909090909e4,0xe01010e3f4e4e3f,0x30605030e01010e,0x30d050503050000,0x308030803050305,0x305010105,0x306000305060000,0x501000300030015,0x60100,0x8000600060006,0x300460300010003,0x501000300030500,0x1b08081b00050100,0x301010303010103,0x4f0006,0x500006,0x1004f00060006,0x64f50501606174f,0x16064f0600000609,0x4f0117014f4f164f,0x6500007060617,0x600001306060007,0x601000600060700,0x1606175000060100,0x65001014f501650,0x601000601000600,0x303034f01014f00,0x303030303060000,0x1b030c0300001603,0x603060303010103,0x303031503030303,0x603060006500003,0x303034603030603,0x303030606030351,0x803070202030303,0x303031502030603,0x903060352030219,0x5016160309030303,0x303170317030606,0x5303035353030303,0x5206525050060353,0x1703030652035206,0x353035303500315,0x317030317030353,0x353030753035007,0x1603460303460353,0x303165003501650,0x3060501035454,0x105030501030100,0x103010313050501,0x1030103,0x5000503050603,0x46030600030506,0x5000300030003,0x600050005000600,0x6000600060006,0x305030503050503,0x305001403050305,0x305000b03050046,0x31b1b1b1b05001b,0x4603031603060306,0x313070603070303,0x70607030703070a,0x603060307070703,0x503032103031403,0x607100707030305,0x707072507070703,0x3061e031b062506,0x7030a0305030703,0x503070703050703,0x1603031603030503,0x30c070703070707,0x30e0307030b0707,0x307070707050307,0x31e1e03030707,0xa00050005000000,0x60a0600000200,0x6010005010006,0x2000a00050005,0x6000a000a000600,0x1000200060006,0xdb0a050a0a02020a,0x105010205050505,0xa020a0a0a020502,0xb0a0201010202,0x50a010a000c0a0a,0x13050a010a000d,0x30a02020101020a,0xa0a0207030a0206,0x30a02060a0a0210,0xa0a0207030a0205,0xb0a0a020c0a0a02,0x5020a020e020a02,0x303030306030603,0x603060a020a0203,0x219030346020603,0x20a020a03050503,0x100210061006100a,0x50a020a02030206,0x319030205030503,0x202020a020a1702,0x700021e1e020202,0x7000600070006,0x7070705070706,0xb0707000c0707,0x107001305070107,0x5000000000d0507,0x700070005050006,0x100060006000707,0x500050006010005,0x600060007000700,0x707070001000500,0x501050505050507,0x707070707050501,0x305010105070101,0x403030303060404,0x306040c0306030b,0x403060604060306,0x3031b03030b0306,0x410040604040504,0x404060406100406,0x604030406040406,0x409030503090404,0x505040503050305,0x3031d0303050403,0xb0a040a0b07040b,0xe03050405050407,0x40c0c0405030e04,0x3040c04031e1e03,0x6000500060500,0x700050505060005,0x50407050a000a05,0x1305050105000b,0xd05050105,0x600060005000500,0x5010006000400,0x600050005000601,0x500040004000600,0x405050505000100,0x501050105040505,0x10105040c0c0405,0x501010405]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_4 : List (List Nat) := [[w106,w135,w164,w187,w189,w205,w241],[w106,w135,w164,w187,w205,w241],[w28,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w206,w241,w242],[w3,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w177,w205,w241,w242],[w29,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w179,w205,w241,w242],[w30,w31,w106,w135,w164,w205,w241],[w30,w106,w135,w164,w205,w241],[w31,w135,w164,w205,w228,w241,w242],[w8,w31,w135,w164,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_4 : LevelN true n120_T 8 n120_d8_4 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 256 8 [0x305060300000000,0x601000501050005,0x306000305060000,0x3000300030046,0x600000100030005,0x6060005000500,0x103000600060006,0x305050305030105,0x105030503050305,0x301030103130505,0x305001403010301,0x305000b03050046,0x61b1b1b1b05001b,0x506050515060606,0x150614050f1e060d,0x50506061b060b06,0x60d0605061e050d,0x1305050b060d0614,0xb051c05140d0505,0x51e051e05051d05,0x30b141d141e051e,0x703100707031707,0x707070507030607,0xb0807030c080703,0x503070305030703,0x303030325032503,0x803070703070703,0x31e030305030803,0x707070703050503,0x305050325080825,0x503080307030703,0x807050303050303,0x803030707030708,0x516101010100308,0xa0a0202150a1605,0x70a0a020a02150a,0x1e1e4602431d1d15,0x20a100505100219,0xa02060a100a020a,0x10101010100a0a02,0xa020a0a02101002,0x20a070a0a050a02,0x16db0a050a0a020a,0x205190502051605,0x20a020a0a0a0217,0xa020b0a02020202,0xd050a020a020c0a,0xa02130e0a020a02,0x2160a03021e1e02,0x3060a0a02100a0a,0x80a020a0a02050a,0x20a020b080a020c,0x3100305020a0205,0x202030303030310,0x30502080308030a,0xa03050503021e03,0x2100808100a0202,0xa02020a03020505,0x50302050308030a,0x20208020a050203,0x1502080802020202,0x716050516392525,0x13071507070a0707,0x1507070707070707,0x1405221d1d150707,0x1605051605211e1e,0x707060710070707,0x2539070707250707,0x707051e1e05251d,0x70707070a070507,0x516051607070705,0x707160505160505,0x707070c07070707,0x7130e070707070b,0x707070d05070707,0x1e1e050707070707,0x100405040c050305,0x405050306040504,0x407050a040a0507,0x504050305040b05,0x3031b0404030503,0x8041b031b030303,0x31e030305030403,0x41f041f04050403,0x403041f04040b04,0x804050305030405,0x503030503030403,0x305050304080804,0x1b04040803040804,0x60809040c080508,0x1b081b0806041b08,0xb08041b08080b04,0x405040c081b0808,0x1004060410040604,0x4040404041f041f,0x5080904041e0408,0x50c050c05040908,0x508050408050804,0xa0807040b08051d,0x405050407080a04,0x80e04130e0b0805,0x8040808040d050b,0x308040804081e1e,0x313150503130505,0x3e6050503050305,0x308030803050305,0x503250505031505,0x505030505030d05,0x805031405050346,0x325030b0805031d,0x515030503050355,0x803151503461503,0x2555030505030803,0x4603250808552555,0x503080305050305,0x5130d0d1d08081d,0x1405130d050d050d,0xd0d0b050b051405,0x43141c0505150d0d,0x50d0b1d1d0b1415,0xd0b140d0d140d05,0x50b051c05140b0d,0x564f0b141d14051d,0x57074f06064f064f,0x584f161616071657,0x4f464f4f464f1b4f,0x56575706564f4f06,0x5606560606575706,0x575717164f06564f,0x575713170916174f,0x4f4f164f16174f09,0x171757174f4f174f,0x5716574f57165716,0x5957174f57175717,0x3034f59594f5717,0x307030903131517,0x317030903560356,0x803171757091703,0x5603030303030803,0x5707031715035a03,0x308030715160317,0x303150303150308,0xe756575756035353,0x303545603560808,0x308031753035717,0x1617030317030353,0x303165703570808,0x30808]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_5 : List (List Nat) := [[w31,w104,w106,w135,w164,w205,w241],[w11,w31,w106,w135,w164,w205,w241,w242],[w31,w106,w131,w135,w164,w205,w241,w242],[w31,w35,w106,w135,w205,w241,w242],[w17,w31,w106,w135,w164,w205,w241,w242],[w8,w92,w135,w164,w205,w241,w242],[w106,w135,w164,w184,w205,w241,w242],[w65,w92,w106,w135,w164,w241,w242],[w90,w106,w135,w164,w205,w241,w242],[w78,w106,w135,w164,w205,w241,w242],[w92,w106,w135,w164,w205,w228,w241,w242],[w92,w106,w135,w164,w228,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_5 : LevelN true n120_T 8 n120_d8_5 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 256 8 [0x50305030d050503,0x315050305031305,0x306050503250505,0x503460505030505,0x5031d0805031405,0x305031e05030b08,0x503e60505030305,0x803050305030503,0x503060306030803,0x4606030506030503,0x308030803061503,0x625062506030505,0x5030546031b0808,0x8081b0503080305,0x23925060a03021b,0x606030503060a06,0x505050603060603,0x808061706430306,0x6060903061e031b,0x202070606060606,0xd02551f25221f07,0x60609020e0e250e,0x65b5b0606575706,0x917090625160606,0x625050403060909,0x606040605060343,0x1010250606060404,0x250c5c0c0b045c39,0xe0e250e0b0b5504,0x60609060306030b,0x806060606e70606,0x617060305050308,0x61e1e06031b0616,0x625065c5c050306,0x95c5c2509060808,0xdb050505181d1b09,0x516050505180a05,0x50a050518050505,0x50505050505180a,0x513050505050505,0x505051806050518,0x1846051805180518,0x2505180518051805,0x1717171718252525,0x505051d1d1d1d18,0x2518171718051e05,0x1805050505252525,0x505180518171817,0x1d170a0304050505,0x30503170a170422,0x306172506030606,0x843031705050517,0x16031e1e03161608,0x7171b5d04045d16,0x1d040c0c04070202,0x160219191d190b02,0x171b1b575716171b,0x16081617175e5e17,0x20a020d070a0308,0x70a02030203020a,0x202020208020802,0x316030307030703,0x308030707070307,0x1010030203030208,0x808100702020703,0x202030210100210,0x1603021603080307,0x202080207160203,0x302080802020202,0x503031603250325,0x30a030503160303,0x307160316160306,0x1e030305031d031d,0x506030305050303,0x1616071003050505,0x505032525252507,0x305070307070303,0x516030505030707,0x703050303050303,0x160307070a030a05,0x503050516030505,0x1607050305030503,0x503030705031607,0x7000d0707070305,0x7000000000006,0x701000700080003,0x3060703070100,0x803030303030700,0x30101030803,0x3000300030000,0x6010006010003,0x8000600060003,0x1603080300010003,0x103160301160103,0x407041b07030301,0x607040704121007,0x4e805070307040d,0x707071309070307,0xe070307040b0704,0x30d050703070413,0x3030303031b0404,0x304030804070307,0x160403031b030314,0x40b040407040704,0x304140403041f04,0x304030804070307,0x808041603031603,0x408040307070304,0x8060406080a0403,0x41004100406041b,0x805040508090406,0x80a040a08070409,0xe08050407070407,0x1b04040805080e04,0x7081b0816081b08,0xb08041b08080b04,0x41f0416081b0808,0x4040404041f0407,0x7161607043c0408,0x3c080b0408220804,0x80807040b0816e9,0x804080714080407,0x600000702020804,0xa07000016071607,0x101021b071b075f,0x1606160606060602,0x70707000a020306,0x140206061b061b07,0xa00070219140606,0x30a03060a0a0600,0xa16030a160a0307,0x808070303161646,0x8081b030101030a,0x26140a0a14030a0a,0x60000030a0a0303,0x5f06150603030303,0x301010308030803,0x3000300000000,0x100030003070700,0x600030006010006,0x800060000000000,0x6030001000300,0x31b030803060600,0x800061503012601,0x300060100060100,0x30101]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_6 : List (List Nat) := [[w92,w135,w164,w205,w228,w241,w242],[w74,w92,w106,w135,w164,w205,w241,w242],[w92,w104,w106,w135,w164,w205,w241],[w1,w92,w106,w135,w164,w205,w241],[w92,w106,w131,w135,w164,w205,w241,w242],[w92,w106,w135,w164,w205,w241,w245],[w41,w92,w106,w135,w164,w205,w241],[w8,w106,w135,w164,w228,w241,w242],[w65,w135,w164,w205,w228,w241,w242],[w104,w106,w135,w164,w205,w228,w241,w242],[w104,w106,w135,w164,w205,w228,w241],[w1,w106,w135,w164,w205,w228,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_6 : LevelN true n120_T 8 n120_d8_6 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 256 8 [0x716070707070707,0xa07070707070707,0x70702070707075f,0x202071006100602,0x610060a02020a07,0x202070206100210,0x160a0a02020a0a07,0x216161602161616,0x20702070a070216,0x20a020a02020202,0x1402020a02020a02,0x608086008080214,0x703060803080608,0x808030303080a08,0x808081403080826,0xc081d08060000,0x101080408080400,0x308030008060008,0x305030826080808,0x1514030503140314,0x606140325140603,0x1c03050305031403,0x31d081403060661,0x14031514030b0814,0x314034603030603,0x803146103141403,0x303060306030803,0x6114031406060303,0x662030803080306,0x808066106146103,0x30803610363031b,0x30e03140808611b,0x1414030d030e0315,0x346030306031503,0x1564031519030315,0x319190308030803,0x306063303331506,0x6421031e031e0315,0x15030f081b030606,0x303060306031b08,0x6419031906060303,0x63d030803080306,0x808066406196403,0x30803640365031b,0x30610190808641b,0x70603ea06390704,0x906040406060406,0xb04660606092525,0xe0e0b04390c660c,0x100606060306030b,0x308080606060606,0x6070a0a07030638,0x306062619060310,0x808066666063914,0x3666647381b2206,0x1603331609031916,0x503050309030916,0x16160316162d0903,0x31603e91616030c,0x326032603050305,0x1626160303030326,0x26032603162d1603,0x1603031503031503,0x40382d16162d0316,0x2d03031919034067,0x160316032d2d0316,0x3162d162d141603,0x303191903032d16,0x316030503140305,0x314031503030314,0x6803160316140314,0x317160308030803,0x309161603251609,0x6809030503050309,0x16030c0816031616,0x303470315030b08,0x6816031615160303,0x1616030803080316,0x808476816166803,0x308036803160369,0x60a031608086816,0x30203020a000002,0x80208020d0a0a02,0x2010102,0x600001703060003,0x601000300030a,0x60003000601,0x200080006000000,0xa00000a03000100,0x190102170308030a,0x10008000a170201,0x10102000a01000a,0x1607000000000002,0x700070707070700,0x100070007000d0a,0x6000607010007,0x20007,0x1000200060006,0xa0a07020207,0x102161616160a0a,0x70a070216020116,0xa02010102020702,0xa01000a01000a00,0x201010201010200,0x201020102010000,0x102210101010201,0x2014f0100000102,0x100016a01010101,0x601010600190101,0x11c010300010002,0x201010205010501,0x10b020101020102,0x601000501010108,0x102050100260101,0x20619010201,0x201430243010201,0x2ec06eb01010201,0x600000000010201,0x1406060046060600,0x606060006000602,0x60006060006001b,0x6000002000600,0x600060600060006,0x61c061402021400,0x605060600050013,0x615021b6c1b6ced,0x6000b0602140214,0x106190106001b06,0x1901431901060000,0x6190119016d0119,0x19011901ee,0x600430606000600,0x6000600066d1906,0x600060006000606,0x600006d000600,0x600060600060006,0x62106196d6d1900,0x61e060600060013,0x6196d1b6e1b6eef,0x6001b066d196d19,0x6001b06]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_7 : List (List Nat) := [[w106,w135,w163,w205,w228,w241,w242],[w38,w106,w135,w164,w205,w241,w242],[w38,w106,w135,w205,w228,w241,w242],[w38,w106,w135,w205,w241,w242],[w106,w135,w164,w205,w228,w241,w245],[w41,w106,w135,w164,w205,w228,w241],[w106,w135,w164,w205,w217,w241,w242],[w6,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w222,w228,w241],[w106,w135,w164,w205,w222,w241],[w2,w106,w135,w164,w205,w228,w241],[w106,w135,w164,w166,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_7 : LevelN true n120_T 8 n120_d8_7 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 256 8 [0x606000600000000,0xa020a060a0017,0x600060a06000a,0x6000601000601,0x6000002000a0006,0x606000a000a00,0x20a000100020006,0x1716db0a170a0a02,0x1702011901021716,0x2020a020a0a0a02,0xa0a001b0a020101,0xf0190a010a000c,0x20a0013190a010a,0x506050505020101,0x510050505090507,0x7050a0a0a060505,0x50507050a0a0a0a,0x505170505050c05,0x1305050505050d05,0x1705060606060505,0xa16060505050505,0x505061b061b060a,0x5050605051e0505,0x100a0a0610050505,0x505050510061006,0x5050a0a0a0a1705,0x505170505051705,0x505f10505050505,0xa160a16f2050505,0x50505050a050a05,0x6060600001706,0x170a0a02020a0600,0x170217171717130a,0x2190101,0xa000a020a060a,0x601000600060a06,0x2000a00060100,0x6000a000a000600,0x1000200060006,0x2020a020a0a0a02,0xa0a001b0a020101,0xf3050a010a001b,0x20a00f41e0a010a,0x517050605020101,0x5170a0a05060510,0xf60505f505170517,0xa0a460606060605,0x6ed05061b061b06,0x6100a0a0605ef1e,0x1b05061005100610,0x50a1e0a050a1d0a,0x1601340134051e1e,0x1626160117171701,0x3f1616011601192f,0x1901014301013f01,0x2f2f342e342e3401,0x340901190109342e,0x101342e342e3433,0x1619162f2f19162e,0x1909010501131909,0x1917161716f11905,0x162f1619192f1917,0x1f7192f0101162f,0x19190119010c190c,0x1130519010501f8,0x6f43021901011919,0x196f027102431502,0x502020202021919,0x2102050217020d17,0x6f6f700274021317,0x6f1717176f166f6f,0x6f166f1702161516,0x716f6f706f701616,0x96f7102026f716f,0x716f256f09021702,0x91616020216716f,0x517090205021317,0x170217161716f217,0x20b170216021617,0x4040617020c170c,0xa0a1b061b061706,0x40c0b06060b0406,0xb06040b06060407,0x60406061b19060b,0x40604040a040604,0x406041004060410,0x1704060406040604,0x17050b0904170a0a,0x1704170b04050409,0xa07040b0b19f719,0xa0a040a04070b0a,0x40a190a190a040b,0xe040e1905040a0a,0xa003c041904053c,0xa0006000a0006,0xf9050a0a0a0006,0xa0a0213090a0a0a,0xe0a010a000b0a04,0xd050a010a0013,0xa00060006000000,0x100060004000200,0x600060006010006,0x400040002000a00,0x2020a0001000200,0x190102041717040a,0x2040a0204170201,0x2010104020101,0x1706060006000000,0xa000a020a060a00,0x600000601000601,0x60006000600060a,0x100020002000a00,0xa000a00060000,0x2020a0006000606,0xa1702011901020a,0xa0a000a00f00a17,0x217171717f30a05,0x20a0a0a02020101,0x102130a1901020a,0x1b0a0a000b0a0102,0x517060606060a00,0xd05060a0a140605,0x61b060b050f1906,0x100a0a0610050506,0x1006100605061005,0x5fa0505050a0a14,0xa05051705170d05,0x19050a140a140a14,0x601000006011905,0x117020102000001,0x1901020102010219,0x20102010d0a,0x17060600060000,0xa000a020a060a,0x6000600060a06,0x6000002000a0006,0x606000a000a00,0x170a0a02020a0006,0x1e0a0a000a00130a,0xa0217171717f40a,0x1b0a020a020a0a,0x310030a001b0a0a,0x303050303170325,0x306030703050317,0x31d031d0316030a,0x50503031e030305,0x305050505060303,0x251025100a0a1010,0xa0a030305050310,0x503050a030a0a03,0x3fb050503030503,0x30a0a0703050305,0x30505170307050a,0x30503050305050c,0x30a160a16050305,0x305050303050a]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_8 : List (List Nat) := [[w7,w106,w135,w164,w205,w241,w242],[w8,w106,w135,w164,w205,w212,w241,w242],[w106,w135,w164,w205,w212,w241,w242],[w8,w74,w106,w135,w164,w205,w241,w242],[w8,w104,w106,w135,w164,w205,w241],[w1,w8,w106,w135,w164,w205,w241],[w8,w32,w106,w135,w164,w205,w241,w242],[w8,w106,w131,w135,w164,w205,w241,w242],[w8,w40,w106,w135,w164,w205,w241,w242],[w8,w106,w135,w164,w205,w241,w245],[w8,w41,w106,w135,w164,w205,w241],[w8,w106,w135,w164,w201,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_8 : LevelN true n120_T 8 n120_d8_8 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x40080a0206c1403,0xc1404030101404,0x280409018280805,0x8140405828080a,0x10060501028080e,0xc06030180c2004,0x100608020280402,0xc04190180c1602,0x100404050102004,0x400802020100804,0x20080a010080604,0x80619018080803,0x80404040080817,0x200404040100402,0x5c1010020101008,0x301008050202e08,0x281002040280802,0x201017040201008,0x200608018281008,0x201006040200603,0x5c0608018202010,0x804080101c1019,0x641008010080402,0x1008080a8081008,0x2810170406c101b,0x200c08038103608,0x20100b02018081b,0x6c100805820081b,0x1020040f8102e08,0x10200403010080a,0x10080b020400806,0x5c081902020081f,0x1410090205c140a,0x201004028101208,0x2c10197e0641004,0x100e08050200e04,0x28080805020080a,0x281404040641408,0x10260e058200a04,0x20080d0282c100e,0x201022040201004,0x203a08030000008,0x10100802000000c,0x181008040040208,0xc0c08018200c08,0x80603040080407,0x540408040641008,0x8040180c08,0x201008018200606,0x1404081302010fd,0xc0a020a8082a02,0x84a76030082814,0x140615010180c25,0x180c020e00c0a02,0x203a020e8201602,0x8ec020c864060b,0xc2a027f00c0406,0x82a02010540402,0x180606018200408,0xc0615019180603,0xc2806030180414,0x1d806fd0400c1015,0x18ec02010180606,0x500402019d81008,0x2004140d80c1003,0x380619018380602,0xec06150c80c3203,0x6406510180c0c03,0x6432030c9b40603,0x5432030400c1003,0x183203198ec0c03,0x78061e018640606,0x640606031b44203,0xc36080c80c1e08,0xca203018180606,0x180c6d0c80c0615,0xc10030400c3206,0xecda6d0300c0c3b,0xcda031d8201006,0x20321b018200619,0x18200a02808da08,0x140a06050180438,0x240c06030180c10,0x302006030240a05,0xc0a10070143e10,0x400c030180c0c06,0x1c0c02050080c07,0x64041b040200cff,0x180c102994c0406,0xc0c06018180c06,0x402e1708018f279,0x4000c10050100406,0x180c04030280c02,0x180c06020480810,0x100c06048404a09,0x2c0810080681810,0xc0c03058401c10,0x180c060839c0c06,0xc1008030180c06,0x1c04020380c0c46,0x183219030082006,0x400c06080540406,0x4043660030201006,0x5c1404010402048,0x102e0a06008180c,0x240804048582c05,0x102e17048140a09,0x143c1e02810180c,0x402006018180c03,0x1c0402038201006,0x14c04190c8080603,0x6c36160d85c2c53,0x5c10030400cc01b,0xc2c16019e8f417,0x245c19018cc5c09,0xdf6050c80c1203,0x645e13048640605,0x30060c0c8640619,0xc0a030c80df819,0x98062e018640605,0xc06170185c0603,0xc2c260b0645e16,0xc0615018980626,0xb806171700c0619,0xb8f62e808b85e2f,0xbc3203018645c03,0x5c0617018642c03,0xbc2c2f0b0642e03,0x643203018585e03,0x5c0415010140403,0x2404160b00c0a02,0x812710b8084a71,0x240605010140609,0x3010170105c2e02,0xc2a02058201802,0x1200471010540602,0x80402010643203,0xce203040081002,0xc2e030b80c0648,0x582a160b8082c03,0x5ce2030400c1003,0x20907101008e203,0xc2c020100ce208,0x810020b05c0608,0x282004020280e07,0x28e407050581416,0x501404050300807,0xc0c030b058280a,0x642807038280e07,0x4080e060801c2007,0x5806100801c1407,0x202c16038280e03,0x642807010080408,0x2010020a8080e07,2]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_9 : List (List Nat) := [[w106,w135,w164,w178,w205,w241,w242],[w64,w106,w135,w164,w205,w241,w242],[w106,w110,w135,w164,w205,w241,w242],[w65,w106,w135,w164,w205,w241,w243],[w65,w106,w112,w135,w164,w205,w241],[w106,w112,w135,w164,w205,w241],[w65,w104,w106,w135,w164,w205,w241],[w1,w65,w106,w135,w164,w205,w241],[w65,w106,w135,w164,w205,w241,w245],[w41,w65,w106,w135,w164,w205,w241],[w102,w106,w135,w164,w186,w205,w241,w242],[w106,w135,w164,w186,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_9 : LevelN true n120_T 8 n120_d8_9 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x140a05030180c06,0x280a09028180a05,0x580c07030140a05,0x1836060d81c2c16,0x140a1e028140a05,0x140a06028140a05,0x182c07080140a05,0x140a1b030940c07,0x1c0e070381c0a05,0x140a050381c0a05,0x140a05028140a05,0x1c1405050140e07,0x580a05028580a07,0x140a05028140a05,0x340a05028140a13,0x1c0a070b01c2c07,0x1c0005028140a05,0x480c070001c0006,0x1a06038000e00,0x240e07000140e07,0x16070201c0e07,0x1c00130701c0207,0x68140e01,0xe00030000c00,0x40006000100007,0xc00030040006,0x1000070001c0006,0x200030000800,0x582c040381c0e07,0x582c010b0042c04,0x402070201c0e04,0x2c0814008040807,0x1814040602c0c06,0x1836060b0180804,0x180c040386c0c07,0xf00c0b0a018080b,0x102004030100c1b,0x141609020180810,0x2c0e04048580a04,0x1c080703828080a,0x38080e1e0140807,0x1c0806020180a14,0x100806020100c04,0x1c0806020180806,0x58440b0201c2c16,0x502d031e0581604,0x100e070581c080b,0x1078040a01c2807,0xe000301c0014,0x1c00060001c0006,0x1c2c07038002c07,0x3607038000e07,0x3428070086c0e07,0x180006000000000,0x180e070001c0e00,0x180200030000c07,0x180006000180200,0xc00038000e00,0x1c0001000180006,0x582c160b01c0e07,0x1c2c16008580216,0x1c02010381c0e07,0x180e000a0040214,0xe00098500e01,0x1c00060001c0006,0x1c2c07038000a07,0x3607038000e07,0x400060082c0e07,0x180000000000006,0x1c0007038000c00,0xc000301c0c07,0x580216008000006,0x40e01038042c16,0x180006008500214,0xc00038000e00,0x580e070381c0006,0x1c0e07038582c16,0x180a0f068181a05,0x180a050b0180c06,0x6c0c0b038540c07,0x140a06028340a06,0x142807028340b04,0x140c0b0282c0a07,0x180e060681c2c05,0x1c2c050382c0c0d,0x1c3a07028580a16,0x1800ee0a018020b,0x180006000180006,0xa06030000c00,0x2806308700c05,0x2c0c060006c0c06,0x40000030182801,0x18402140a1180263,0x428010a0042801,0x180006000000000,0x180c0600018c200,0xc00030000c14,0x180006001840006,0x184c663308000c00,0x18428610d98c3663,0x5002ec030840214,0x1180206000000206,0x43201329180246,0x18001b0086c0264,0x180006000180006,0x3c06030000c00,0x2a06320840c06,0x6c0c060006c0c06,0x180006000000000,0x180c0600018c800,0xc00030000c19,0x180006001900006,0x190ca65320000c00,0x19032640d9943665,0xd012010c8580219,0x2402091a0580233,0xb41216028040a16,0x418160b0042c16,0x58021600c0c2c16,0x702c01028042605,0x42c011a0046905,0x582c010b0b40216,0x4023f008fc2c26,0x586801230040243,0xd05a340b0b42c34,0x10002011a0fc6840,0x585a2d0b0585a2d,0xb428160b0582c16,0x580201168585a16,0x580a6833804023f,0x342c050b04c2c14,0x50de6f0a0502c68,0x502c6f0a050de21,0x5028680b058d016,0x24d0170b1bc2814,0x1a0126f0b1a04a6f,0x242c05340142c09,0x302c16340582c68,0x1bcde6f058582c68,0x58d06f0b1bc2c6f,0x1bce0160a8582c6f,0x1a02c6f0b1bcde70,0x1c0de69379a0de16,0x582c16340582c68,0xc061634058d016,0x2c06040f80c3e03,0x240603018140604,0xc16032300e0c03,0xc06030180c0603,0xc06030600c0603,0x100c04018100803,0x10061d020103e0b,0xc06031300c0604,0x10060802074061d,0xc36030180c0603,0xc0a0301854061b,0xc0a030280c2a03,0x30061b0186c0606,0x7806030280c1603,0x940605028140603,0xc0a05028140c03,0x9416250f8943e10,0x140a0305894180c,0x140a03028140603,0xc0a0b018148c03,0x41c0a050180c0a05,0x140e030280c0a03,0x2c060702828060a,0xc0a050480c0a05,0x140605018140605,0x140a0305830180b,0x3028140603]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_10 : List (List Nat) := [[w102,w106,w135,w164,w205,w221,w241,w242],[w106,w135,w164,w205,w221,w241,w242],[w69,w102,w106,w135,w164,w205,w241,w242],[w69,w106,w135,w164,w205,w241,w242],[w74,w102,w106,w135,w164,w205,w242],[w102,w104,w106,w135,w164,w205,w241],[w1,w102,w106,w135,w164,w205,w241],[w102,w106,w135,w164,w198,w205,w241,w242],[w102,w106,w135,w164,w205,w233,w241,w242],[w50,w102,w106,w135,w164,w205,w241,w242],[w102,w106,w131,w135,w164,w205,w242],[w102,w106,w135,w164,w205,w236,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_10 : LevelN true n120_T 8 n120_d8_10 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x5c3e100802c360b,0x10160b0205c1706,0x2c0e22058881402,0xc06020c864040b,0x2c161b0300c0c03,0x100c040206c160b,0xc3a030f82c0806,0x1008040202c4c1d,0xf07803020201004,0x5c2e10080402003,0x2804020a8282e17,0x28040a01054140a,0x8161b0d82c0e0a,0x4020020c8643308,0x28040a010282010,0x28040a010181410,0x8201008040200a,0x280402050082010,0x28140205008120a,0x6404170b85c2e05,0x2814020b8083219,0x8140205008160a,0x28040b050080402,0x80a02050080e0a,0x64040a01038040a,0x18060a058880419,0xc0c04020180606,0x2008040200c3a1d,0x2c063c1e00c0808,0x1182c1f0587c161b,0x104407038102c0b,0x2c16140582c160b,0x2c160b0d80c0614,0x983e0b02010360b,0x280e0703810080b,0x1c0e070a81c0e07,0x1c0e060381c0e10,0x1c12070381c0a07,0x1c14070381c0e07,0x380e070382c0e07,0x54361f0281c0e07,0x1c0e160b0582c1b,0x6c360b038540e07,0x5042140a050280b,0xe40e070b0582c16,0x7c3e390581c0e07,0x1c28140a0501639,0x582c160b01c0e07,0x1c2c160b0582c16,0x1c0e0b0381c0e07,0x1028140a0500e07,0xc06000341606,0x200006000000006,0x1000040000600,0x2c0606008000c01,0xc0804000000806,0x101604058100604,0xc0201,0xc00030000c0003,0xc01000180200,0x180006000180003,0x10c0600008000600,0xc02260080c8603,0x14060300804060b,0xc0a030580c1603,0xc4a0b0300c360b,0x14060b018180c0b,0x2c28030e00c0a03,0x1810140582c0708,0xc16030d82c0606,0xc16038480c0606,0x2c10030580c1603,0x1806060182c1003,0xc36030180c2a03,0x1810060a80c3606,0x7406060402c060b,0x18fe063f8180606,0x74060b030201006,0x2c16030400c3a03,0x54060e0182c1008,0x2c16030680c1c03,0x1f806030300c2a03,0x5406150180c2a03,0xc3608018541003,0xc661b0300c361b,0x78061b018180c1b,0x6c36031080c3c03,0x1810210d8640619,0xc0606018180606,0x200c030300c0603,0xc0c080d80c3606,0x42c0d0a0300c0c7e,0xc7806040200c06,0xf00608019f8067e,0x1018041e020103c,0x140a04020100000,0x240804048240804,0x100a00020140004,0x2c04080101204,0x100605020380800,0x740004020000c04,0x1008040200c087e,0x10090c020103e04,0x43408220e8740806,0x100804058100804,0x10083c0200c081a,0x100010000100822,0x101204128101a04,0xe40e04020280404,0x1014000202c0804,0x10e020101400,0x100803010101c04,0x428fe00020100006,0x1008040f8103e04,0x2090204020100804,0x1fe1e1d020100682,0x10080b020100806,0x107804018103404,0x220040201c0800,0x10080b020100e04,0x102a03020103606,0x180803020740804,0x1008040d0100804,0x1008261e010080b,0x4110101603,0x100809020940804,0xe0702010200a,0x100014020380800,0x100804859fc0004,0x88080488810081f,0x100c0b031fe2489,0x100c04090181604,0x180806058100806,0x2c0825058100c04,0xe416040582c0841,0x180c041e0111604,0x100c06020180c06,0x180c06030180c04,0x180c06030180c06,0x180806030100c06,0x100c04030100c04,0x100c06030100c06,0x100c06020180d0c,0x100c04034440806,0x45516418a1062641,0x2d168b0582c1641,0x24121008024180c,0x58127e028140a1d,0x582c04038080407,0x458140202028041d,0x783c020e90c2c16,0x303a06018180602,0x1808063f074860c,0x740622018762604,0x1006030e8743a1d,0xc783c018101008]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_11 : List (List Nat) := [[w35,w102,w106,w135,w164,w205,w241,w242],[w102,w106,w135,w164,w205,w241,w245],[w41,w102,w106,w135,w164,w205,w241],[w106,w135,w164,w180,w205,w241,w242],[w74,w106,w135,w164,w205,w213,w241,w242],[w106,w135,w164,w205,w213,w241,w242],[w74,w96,w106,w135,w164,w205,w241,w242],[w96,w106,w135,w164,w205,w241,w242],[w74,w106,w135,w164,w205,w241,w244],[w74,w106,w107,w135,w164,w205,w241],[w106,w107,w135,w164,w205,w241],[w74,w104,w106,w135,w164,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_11 : LevelN true n120_T 8 n120_d8_11 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x1c2f170b81c0807,0x1806170205c0e1d,0x740c04020180606,0x1010080200c061d,0x24180c018f07803,0x240a05048242010,0x143a43038281407,0x303a1d188143c1e,0xc3b143f074860c,0x76301d0e888061d,0xd8120306030061d,0x2406091b0cc0633,0xc0a03838144c03,0x644c160184c1226,0x444c3c0b0983203,0xc0a030280c4c03,0xc063f018fc0626,0x307e031f80c0603,0xc4c3c0600c1826,0xc2a0301c644c15,0x43c6c031b0740626,0x44180c8a8f22436,0x1f806031e0f0063c,0xc18038c074061d,0x30183c0582c060c,0x3006031e0f0063c,0xc16030280c063c,0xc060b0182c0605,0xc16030580c2a03,0xc16030580c4c0b,0xc180c018200608,0x24160b018941609,0xc0a030280c1203,0x5c0617058580609,0x1c0060b058202c0b,0xc06030180d2203,0xc1815041c00670,0xd221d0182c100c,0x20160b3fa44fe91,0x74061d0182d2208,0x20100b0600c1003,0x14100604018100b,0x201208030141005,0x181006040141005,0x201008040200c08,0x140a080f0201005,0x200a08030140a05,0x940c25030400a05,0x140a08058201006,0x148c05028140a08,0x20100b028140a05,0x200a05028200a05,0x280a0a0401c0a05,0x200a08058200e08,0x141005040141009,0x140a08028202605,0x14100b04020160d,0x201008040201005,0x200c08030200c08,0x80006030001006,0x20100704020100a,0x810080c8201002,0x100004000011a,0x181008040201008,0x741008060001000,0x100804000001043,0x200201040101008,0x200c08030200c08,0x181402050081006,0x201402050080e08,0x46c0408040201006,0x182006010641008,0x18140a010081410,0x18200a050081402,0x80c10010401008,0x8120a05008040a,0x202e0505028040a,0x832190c8082e08,0x8160a050280417,0x80402010280408,0x80e08050081608,0x38040a01014040a,0x200408040081402,0x181006040201408,0x1c0008030200c08,0x201006030001007,0x201008108201008,0x1008000001014,0x18080e8200c00,0x41004040200800,0x201008000001001,0x100808218201008,0x200e08030200e08,0x1c10100381c100a,0x200a07038200c07,0x200e07038240e07,0x2c1007040281007,0x200e08070200e08,0x181006040181005,0x1c1006038200c08,0x501008040201007,0x182c06040841008,0x200c070381c0e16,0x1c10060a0201608,0x5810080b01c0e07,0x1c2c080b0582c08,0x1c100b038201007,0x1008040201007,0xc00030000c06,0x781006000180006,0x200c00108200c00,0x180821040180019,0xd05818020b,0x200008000200000,0x180006020001000,0x400060082c0c08,0x180006000180006,0x800020000c00,0x10c8643000040006,0x41604040200843,0x2010040582c0243,0x4080b008041604,0x180206030001001,0xc00030001e0b,0x141006000180006,0x200c000e0200a00,0x18081404018011a,0xc0100018020b,0x200008000000000,0x180800040001000,0x100b030200c00,0x2c1043008200200,0x40801040041001,0x180006000180208,0x800020000c00,0x2010040e90c3a43,0x340a04040200804,0x180c060283c1a06,0x182806028142a06,0x140c1b0302c0c15,0x163805028180a0d,0x1428050a0140a0d,0x340a050302c0a0b,0x181a060a0181a06,0x1416050e014280b,0x416140e8500a1d,0xc060003c1606,0x180006000180006,0x200a00028200c00,0x18011b04018001c,0x2c020b030202808,0x41001000001006,0x2002080082c1043,0x1040041001,0x1000218200000,0x1fa08030001006,0x2c0c08030000c08,0x180006000180006,0x748600040000c00,0x2c16080402c3a43,0x2c1008]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_12 : List (List Nat) := [[w1,w74,w106,w135,w164,w205,w241],[w74,w106,w135,w164,w198,w205,w241,w242],[w74,w106,w135,w164,w205,w233,w241,w242],[w50,w74,w106,w135,w164,w205,w241,w242],[w74,w106,w135,w164,w205,w236,w241,w242],[w35,w74,w106,w135,w164,w205,w241,w242],[w74,w106,w135,w164,w205,w241,w245],[w41,w74,w106,w135,w164,w205,w241],[w106,w135,w164,w205,w226,w241,w242],[w67,w106,w135,w164,w205,w241,w242],[w76,w106,w135,w164,w205,w241,w242],[w104,w106,w135,w164,w188,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_12 : LevelN true n120_T 8 n120_d8_12 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x181601498192401,0x10c8601030000001,0x24802920090c8601,0x180c00040041001,0xc00030000c00,0x18001e040180006,0x3208030004208,0x3606040841006,0x1000040000000,0xc08000200008,0x1800060d8181006,0xc00030000c00,0xf086432190c0008,0xf010081e0f01008,0,0xc00000240005,0x5000000a00,0x100016000400009,0x1400000f0380000,5,0xc00000000800,0x806000000000,0x47400220e8740006,0x1000020000800,1,0x94000d000000010,0xe00010001200,0xa000000c00,0x8008f000000a,0x340400000641c00,0,0x180006000000004,0x2500800000000000,0x25a3e1d000001894,0xb020000006,0x200040003404,0x240000001c0000,0x6000000e00,0x24200000000c00,0x18000c000740000,0x40000020000800,0xb040000092,0x4a00000000000,0x100007000280009,0x500000198380000,0x4000000014,0x880004030000000,0x40120c0625a4497,0x1c1205028241210,0x200c160001c0402,0x58100a010001402,0x783c43010748616,0x200008028083a1e,0x10c3a0c0e8308600,0x30440c000180006,0x30181d0e8743a1d,0x40208020201004,0x5c1017038000e08,0x200c000b81c1007,0x180000030200000,0x201004060303a1d,0x301808008041004,0x143a09048402009,0x280e160490c0a05,0x7886050e90c0e0a,0x748605028743c1e,0x30861d060741843,0x76461d0e888181d,0xd0120106030021d,0x2402091a0cc0233,0x4120c028040a1d,0x588619008648616,0x10c021c008984c3c,0x708601028042605,0x418011a0046924,0xf0022600898021d,0x41826060300226,0x4860100c952443,0x47c680c1a0746843,0xd07834060d24434,0x303a43062480201,0x2c180c06032461d,0x248780c060f0160b,0x3002011e2480201,0x20260b058200a08,0x2c100b040341605,0x201608218201008,0x2016080882c166f,0x30100804020100b,0x2cde2504024de0c,0x1bc0a08049bc1208,0x5c1016378241005,0x2c16080b0202e6f,0x20de0837820de08,0x2c106f041bc106f,0x74de0c0a8201808,0x1bd2c6f4b1bc186f,0x74181d0602c1008,0x20100b06020100c,0x42e0108004200b,0x2804010a0280205,0x28020a008500201,0x4021d0082c0e01,0x1420010c8040214,0x281402010282005,0x40140a008280206,0x42002080402010,0x280402050082001,0x28140105004120a,0x404050b8142e05,0x2814020a0080219,0x14140201028040a,0x50140a010280201,0x41401060281401,0x28020a008340a0a,0x43201010280207,0x41401038042802,0x400407008540207,0x80e01030080e01,0x1c04090101c0205,0x1c020c0101c0207,0x280e01038041602,0x341a05038040e01,0x40a010b0041a01,0x2c0215010040e07,0x40214008043a01,0x1c2c05028580221,0x2c1a0d0581c0402,0x80407010040202,0x404050b0142c07,0x1c04070b0080216,0x802070081c0402,0x40401008080a07,0x6c020600818020e,0x102001080100c01,0x140205040240206,0x41408038041208,0x40a050201c100a,0x41c010702c0205,0x40801040340a0b,0x200208008200208,0x436080082c0801,0x34021b008041601,0x101a040a0100a04,0x40208020100804,0x2008050e8142804,0x20021d008200808,0x4100404020080b,0x41601028101001,0xc3c05008141608,0x340205018340205,0x340a05018140a03,0x140605028040a01,0xc8c010280c8c01,0x740205018740205,0x42a030080c0203,0x140215008040a03,0xc0203030040a01,0x140601018040601,0x40a010300c0605,0x501a0d0a0340605,0x140a03058341a0b,0xc0a05018142803,0x5006050e80c0a05,0xc0a010e00c0a01,0x14021d01814020b,0x58503a14]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_13 : List (List Nat) := [[w106,w135,w164,w188,w205,w241],[w104,w106,w135,w164,w205,w226,w241],[w67,w104,w106,w135,w164,w205,w241],[w76,w104,w106,w135,w164,w205,w241],[w104,w106,w135,w164,w205,w236,w241],[w35,w104,w106,w135,w164,w205,w241],[w40,w104,w106,w135,w164,w205,w241],[w104,w106,w135,w164,w201,w205,w241],[w17,w104,w106,w135,w164,w205,w241],[w1,w106,w129,w135,w164,w205,w241],[w1,w106,w135,w164,w205,w233,w241],[w1,w11,w106,w135,w164,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_13 : LevelN true n120_T 8 n120_d8_13 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x14261c068944a0d,0x140a130e071cc05,0x4248cfe219183813,0x940a050690c3a1d,0x344a0d128140a0d,0x340a25068941a25,0x4980a1c0284c380d,0x700a9a0ea680a1d,0x143a050e8143805,0x642801938743a46,0x81a01010042802,0x1404010a0088c01,0x500214008140414,0x428024d8040414,0x14026c009d8020d,0x42a02008502801,0x42a01030042801,0x14d8010e8041606,0x1d8ec02011d8ec05,0x50ec06008340206,0x804143b034ec0b,0x700205008502805,0x80a6c029b00a05,0x500414010500a05,0x2c02140a0740214,0x180214008502801,0x80c010a8040c01,0x50020601050020d,0x83802028040a02,0x43a020a0040a05,0x842140082c0414,0x88c01010040401,0x82801028080214,0x340202008082805,0x40a01318041a01,0x2c0215010042861,0x18c0a05318043a01,0x341a0b308080461,0x14c66101008c20b,0x40461011840a63,0x40c0105804160b,0x3410060086c0206,0x201601030201601,0x50021d040140205,0x202808058043a08,0x4101b058040a05,0x2c101d008200208,0x141001040041001,0x4100b028201601,0x200208008200208,0x20020b040041001,0x501a0502834021b,0x2c1008058501a0d,0x20100b028740a14,0x140a0b040202805,0x14040501014041e,0x80402028140405,0x140405010140402,0xa40a02028080a02,0x140a05028a4ec76,0x82a05318080463,0x743a06028140405,0x1d80a05028143a1d,0x140406029d80402,0xa4ec29128140a02,0x140a020a0140a76,0x140a05028140a05,0x18c0463028700405,0x740a050102c0a02,0x1840a05029840a02,0x180a05308140a05,0x140a610a8140a61,0x140a0602814c225,0x140a610a014c205,0x140a0b02814c21d,0x140a05028140a1e,0x140a0502c980a05,0x140a05308140a61,0x4c0a2b128945605,0x502861028140a05,0x140a1d0e8743a61,0xacc2140a1840a05,0x140a05308945625,0x140a05028500a05,0x140a050a1842861,0x140a05028140a05,0x143605028140c05,0x180a05028940a05,0x1180a05028140a05,0x2c0a050a0140a05,0x140a05028780a05,0x140a05028140a05,0x140a05028140a05,0x140a054e06c369c,0x1d4161b0d86c3605,0x2700a05028141675,0x1d4ea0b058953825,0x140a0502814169c,0x2c1605028140a05,0x50280b059d43a75,0x50c6140a050281b,0x500a61318502846,0x3428050a4a02814,0x50c2140a1842861,0x274361b4e8502814,0x5028613186c3663,0x50c2063086c2806,0x18c160b0582cc214,0x9428063098d3a1d,0x1841a14030507414,0x2c16610a050c214,0x18c286105a74160b,0x18cc20530870c605,0x18416630598cc263,0x50280b0a0502814,0x1404140a050c20b,0x80a02058081602,0x6c160601018160b,0x1d81602129d80c02,0x1404053602c0406,0x50281d05808386c,0x8ec020c8643214,0x1b016029382c040b,0x81602010080402,0x6cd85d3b1d8ba0b,0x2c280201050d81b,0x1d8ba763602c160b,0x2cec0b3b0080476,0x2cd814010082876,0x828140582cd893,0x181c0605850280b,0x1901c06070180c64,0x389206030180c06,0xec7664248381c46,0x18c80e070381c64,0x180c64030180c06,0x180c06030180c06,0x180c06320180c64,0x180c64030180c06,0x18c82103018c81e,0x18c80f03018c833,0x180c06030183606,0x180c64030183206,0xecc89e030180c06,0x19140494f924c849,0x181a190c8ecc83b,0x384a19070180000,0x38326d368383219,0x64320e00064000e,0xc838320e,0x320012800dc00,0xc000a800006d,0x14200850180019,0x1800a2030cc0006,0x3200031b43206,0x2840c33000183233,0x64326d36a883200,0x6432000f0004219,0x18da2537094dc1e,0x64326d0c9b43206,0x3c32190c802521b,0x380c0636864000f,0x181c06031b41c06,0x2981c49030180c06,0x38da6d071241c0e,0x180c6d070381c0e,0x180c0603018da06,0x18da1e03018da06,0x18da19031b44206,0x183606031b41e06,0x180c06030180c06,0x180c06031b4da06,0x180c06530180c06,0x640c06031b40c06,0x1240c060329c0c06,0x28092a724864da6d,0x36864da19]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_14 : List (List Nat) := [[w1,w50,w106,w135,w164,w205,w241],[w1,w106,w131,w135,w164,w205,w241],[w1,w54,w106,w135,w164,w205,w241],[w1,w106,w135,w164,w201,w205,w241],[w1,w17,w106,w135,w164,w205,w241],[w106,w135,w164,w205,w214,w241,w242],[w94,w106,w135,w164,w205,w241,w242],[w103,w106,w135,w164,w205,w241,w242],[w89,w106,w135,w164,w205,w241,w242],[w63,w106,w135,w164,w205,w241,w242],[w11,w106,w164,w198,w205,w241,w242],[w106,w131,w164,w198,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_14 : LevelN true n120_T 8 n120_d8_14 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x3a5433198cc1c00,0x5028330004c660e,0xcc1c06000000c14,0xec7664328cc1c25,0xcc0033070cc1c64,0x2a00030000c00,0x3c65198003219,0xc0632084ca1e,0x6c66330003c661b,0x940065000000000,0x216001d800c800,0x190000600018009f,0x183206030640006,0x84c83300018012b,0x1944a6532084763b,0x380c3b320ecc825,0x4b00c0e030180c06,0x180c06098181c06,0x39580e248180c06,0x381c0e07038920e,0x180c06030381c0e,0x180c06030180c06,0x180c06030180c06,0x180c06030180c06,0x180c06030180c06,0x180c21030180c1e,0x184206030183206,0x180cac030183606,0x4ac0c06030180c06,0x180c060306c0c06,0x3c3649561255849,0x6c361b1e06c7849,0x38663c07000780f,0x18160b0586c000e,0x384a33070180000,0x38663b1d8386633,0x18001b000f01c3c,0xcc36000d8000c00,0x6c3c000f06c3600,0x6400191d86c0021,0x603018423b,0x6c001b0006c0000,0x36001e0007600,0x18009e030cc0006,0x180c3300018009e,0xec7a1b030183600,0xf0781b0d8f04a3b,0x6428140a0ec363b,0x648c4632a80323d,0x6c423c07190ca46,0x6cc8130d838332d,0x647819320643264,0x6cca1b0d86c363c,0x6c0c1b0d990ca1b,0x190321932018c81b,0x2807a651e06c363c,0x4b836330d818c865,0x19036649786c0c1b,0x6c361b1e1903219,0x1943c650d990780f,0x190ca6532078c821,0x3c36641e1943665,0x19036190c8643219,0x64320e36864321b,0x2c32190c9b41c19,0x2bc32190c8ec7619,0x64da6d0c8643219,0x64326d0c8643219,0x18da1b0c818da06,0x1b40c3b0c9b4663b,0x84321e368783219,0x6c36190c864326d,0x1b8361b3706c763b,0x6c363c0c9b4da19,0x1b4763b500ecdc3c,0x64761b1d8f0766d,0x1b81e1b1e064da6d,0x64326d0c864363c,0x5c0c06030183619,0x81402050180a05,0x81402038280c0a,0x18360605818140a,0x1804190a0182802,0x280402050400a05,0x281402050080c0a,0x400410030400c10,0x281402010280406,0x14140a010280409,0x640a020285c0a17,0x28140a010500405,0x80405010081402,0x2814020a0281402,0x28040501028040c,0x502802050080e02,0x1c0e060101c0e02,0x1c20020381c1402,0x140407038180407,0x1c0e02048080e07,0x80e07060080e07,0x1c040a0101c040b,0x580c06030180a02,0x80c02038180a05,0x80c1b0302c0e07,0x140c02130500c14,0x180e020101c2c05,0x80c140102c0c0d,0x580a16038080407,0x5804050b0140405,0x80e020101c0407,0x82814010140402,0x200c04030201604,0x40081002018080c,0x100a08048100c04,0x281007020241005,0x140a04038201404,0x201c04070200a04,0x141006020101005,0x100c08030200c08,0x2c1006020200c08,0x1408060406c1008,0x180804030100c04,0x180808020180804,0x2008050e8142804,0x200a1d028200808,0x50100404020080b,0x200808028101014,0xc00028140005,0x240606000240009,0xc0c000280c0a00,0x1c000a018280007,0x1203060001203,0x24060e00014060b,0x240009000000a00,0xa03028000600,0xc00030000c0003,0x2a03000540600,0x180006000140003,0x600040000c00,0xc0a030280c0006,0xc1203018140608,0xc2008040e41203,0xc10080180c3c10,0x180006000140a00,0x140c00030000c00,0x1c0009030140005,0xe06050001406,0x2c0c06000300c06,0x260e030040a00,0xd028180206,0x140006000180006,0xc00030000a05,0xc01000180006,0xa00030000c01,0x180006000180006,0x141200008000a00,0x140a09028240a09,0x403609028041201,0x140a0100814201b,0x196006580140201,0x2412095816c12b0,0x25601004ac01209,0x2c012b01c8256009,0x16c12062d96c125b,0x7c0cb0580400c5b,0x380c0d2d8196206,0x2c012060316cb6a6,0x16cb6092d824b6b0,0x1c12092d96c125b,0x40b6090396d60b0,0x16cb65b2d96c1209,0x41605b580416010,0x18085b07038b6b0,0x240c5c2e0240806,0x1820061c8180804,0x170081d0601a1804,0x24085c560380c0d,0x24120404824085c,0x101209020401204,0x1700809048102009,0x24b80903018b809,0x17008092e170085c,0x24125c2e024b85c,0x10081d020240809,0x170b80404810185c,0x30203902010b804,0x10b80e08170081d,0x170080e]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_15 : List (List Nat) := [[w106,w135,w164,w193,w205,w241,w242],[w16,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w196,w205,w241,w242],[w106,w115,w135,w164,w205,w241,w242],[w88,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w207,w241,w242],[w106,w135,w164,w207,w241,w242],[w106,w135,w164,w173,w205,w241,w242],[w106,w135,w164,w173,w241,w242],[w32,w106,w164,w205,w233,w241,w242],[w106,w135,w151,w164,w205,w241,w242],[w46,w106,w135,w164,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_15 : LevelN true n120_T 8 n120_d8_15 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x140a09048241209,0x400e060381c0e09,0x880e070381c0e07,0x783c14028883a1d,0x1c1205028240a21,0x280e12038240e07,0x1c12070381c0e07,0x2412090381c0e07,0x141209028401209,0x1c14070281c0e07,0x1c0e070281c0e07,0x240a05028240a09,0x1c0e07038240a05,0x400e07038400e07,0x1c0e070801c0e07,0x1c0e070381c0e05,0x80a1e0f0140e07,0x54140a01018140a,0x281402048281402,0x280405050280407,0x28040a050080e0a,0x8160a05008180a,0x14040a01038040a,0x140a09048241209,0x761a0a010081409,0x643c1e2300a3a1d,0x81409028141202,0x24120904828040a,0x81402048240409,0x240a0902828040a,0x240405048140405,0x8040201028040a,0x1012020f0780402,0x101205028241204,0x18081b048181209,0x3016040d840201b,0x783c0b02810360c,0x100805020240a1b,0x240806020240806,0x240804020240809,0x101204028240804,0x101209028141204,0x140805048141205,0x240a05028101205,0x281207020240a05,0x140a04038241404,0x10260e048240a04,0x2c080d028240a09,0x782005020741810,0x140005020300805,0x180000000180005,0x180005028140006,0xc00030000c00,0x6008000c01,0x180006000180006,0xa05028001206,0x280c0a0001c0c06,0x180c00058180e00,0x340a0600818000c,0x260e030040c00,0xc00028000c05,0x140006000180006,0x141205048000200,0xe00205028240a09,0x6c361b0d8340a01,0x40205028040205,0x180c03028140605,0x240606030180606,0xc0c030280c0a03,0x1c0c0a018280c07,0x201803030201603,0x380606018140606,0x1806060300c0a03,0xc0a030280c0606,0xc10030300c0c03,0xc0c03018180608,0x180c06018140a03,0x180606040200c06,0xc0a030280c0606,0xc4c03018140608,0xc3e080407c1a03,0xc10080180c1c0e,0x140a09030180c06,0x28040a010e01406,0x814020a8280c0a,0x183a060f818140a,0x180419070181a02,0x280406050240a05,0x80c0a080281402,0x400c0705028040a,0x280406080082006,0x14140a010280409,0x281402050080e0a,0x140405048141205,0x2814020b8080a19,0x83a0a050083e0a,0x38040a01014040a,0x281402058281402,0x28040501028040c,0x381c02050081c02,0x141206030180c02,0x7c0c0a051180c05,0x380c0d028183a06,0x181205028180aa2,0x400c1003040140a,0x281409028182005,0x140a05048141205,0x74141f068140aa2,0x380a0a070280a0a,0x240c06030180a0e,0x180e07038180a05,0x1c0e070381c2a07,0x183e0703bfc0e06,0x841c060a0140c1d,0x1c0e09028140c05,0x340e060381c1407,0x1c1a070381c0e07,0x180e07038180f30,0x400a3908018200d,0x1c0a070381c0a06,0x140e070381c0e0a,0x240a090381c1207,0x580a050b0140a05,0x300e070381c0e07,0x1c0e070581c0e07,0x1c0e070384c1c07,0x1c3a070381c1a05,0x380e070387c0e07,0x381c050281c0e07,0x141206030180c05,0x7c0f310301c0c05,0x380c0d028183a06,0x1c1205028180abb,0x340c070681a600d,0x181c05118340c0d,0x141207048140e05,0x140abb028140a09,0x380e1f038740e0d,0x381c05068140ebb,0x416406590196405,0x58f2173c81d6410,0x2c82c160b4c00e0d,0x2c9640d06ac8440d,0x580cb25902564b2,0x18f2790b818f279,0x181ab2032cc0c1f,0x1e4f20904ac9440e,0x24f279048256409,0x2c964b204ac812b2,0x180c790bac96417,0x38f2b23c858f216,0x5cf3320f85c2e79,0x1e41c795905cf217,0xc00590381cb2,0x180e07000180000,0x1c0e00230180c00,0x180006038000c00,0xc01000180200,0x1400030000c00,0xe00030000c06,0x180006000180006,0x140009030000200,0xe07030000a06,0x2c0c07000280c0a,0x40c00060180c00,0x180206000340a06,0x24200702800260e,0x4121b0486c1207,0x1c2007068500243,0x42810008040e10,0x2806070380c2801,0xc0c060300c0c06,0x180605018140609,0x1c1403050180e03,0x400606040400607,0xc0c030280c0c08,0xc0c06018140610,0x5406060180c0c06,0x1c0e030301c0603,0xc0c030400c1003,0xc0c060180c0c03,0x201006038180c07,0x400603030180606,0xc3e030400c0e03,0x200e0d0180c4c03,0xc06070800c2008,0xc1008]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_16 : List (List Nat) := [[w106,w135,w164,w195,w205,w241,w242],[w106,w129,w164,w205,w233,w241,w242],[w106,w129,w135,w164,w205,w241,w245],[w98,w106,w135,w164,w205,w241,w242],[w70,w106,w135,w164,w205,w241,w242],[w39,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w233,w241,w245],[w106,w135,w164,w205,w229,w241,w242],[w106,w135,w164,w205,w229,w242],[w106,w109,w135,w164,w205,w241,w242],[w97,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w167,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_16 : LevelN true n120_T 8 n120_d8_16 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x140a05030180c06,0x140a05028240a05,0x7c0e100301c0c05,0x140a05028183a06,0x140a05030140a1e,0x280a05028180a05,0x240c100481c1205,0x401206048240c07,0x1c0e07028140a05,0x140e07028140e07,0x140a05028140a05,0x1414050381c0a05,0x140a090281c0e0a,0x140a05028141205,0x400e05028140a05,0x140a070281c2007,0x1c0e07038140a05,0x80407030580c09,0x183e0a010081407,0x641c060a0080c22,0x1c0e070801c0e02,0x4cc14070381c0e07,0x80e07038400e07,0x1c0402038080e07,0x242c0905008040a,0x5804090b0380416,0x80e02038280e02,0x7c140a010080402,0x81402050280534,0x81c0e010080402,0xb44c34218d0122d,0xd012341a0d06809,0xd85a2e1a0b46809,0x386935070d0ce34,0x245a09048d0680e,0xb41209028b40a09,0xb41809048b42c09,0x141209168d41209,0xd01234070240a2d,0xb412340b0241209,0xe01234048246809,0x245a2d048d01234,0x241209048b45a09,0xb85a2e168381209,0x381c0e170b45c2d,0xc0005028000e,0x2406060001c0010,0xc12000280c0a00,0x1c000a018280007,0x1803060001603,0x38060e00014060b,0x400010000000a00,0x600018000600,0xc000300028060a,0x2a03000540600,0x280006000180003,0x600040000c00,0xc2e030500c0006,0xc4c03018940608,0xc1408040e42a03,0xc10080180c320a,0x180006000281400,0x180c00030000e00,0x1c0009030140005,0xe0605000140a,0x2c0c06000300c06,0x260e030040a00,0xd028180206,0x180006000180006,0x140a050000c00,0xc01000180006,0xc00030000c01,0x180006000280006,0x282e00008000c00,0x5c36170d85c2e0a,0x283643600048601,0x300140100864141b,0x180a0502b000201,0x140a050b8140a05,0x2814060281c0a10,0x3414050501c0a0a,0x140a0702814140a,0x142e05028141805,0x140a05028140a05,0x142e05048402009,0x58140a0b0140a05,0x140a050e8743a1d,0x140a05028143c05,0x24200a050242005,0x140a05028401210,0x280a0a050280a05,0x140a05028140a05,0x140a0502cd80a05,0x141405050581416,0xb81205028140a0a,0x5812170b824122e,0x645e260c8585e2f,0x211090f21864322f,0x64320e074dc331f,0x2412170485c1209,0xb82c2e048bc2c09,0x2101233170242c16,0x24122e048b8122e,0x642c09178bd4419,0xbc0a2f098641209,0x5c13360c8143209,0x245e190b8642e09,0x642c2f0b0bc2c09,0x4e032190c8bc1c2f,0x4418190c8305f39,0x380a2f0c864322f,0x641c0e0c8645e05,0x6c36174e810089d,0x2c081b050283617,0x100c040d82c0c0b,0x2c081b0586c160b,0x5c161b0c864160b,0x7c20040fa742404,0x100c04110101404,0x101606022041610,0x20416100202c0807,0x2c20044082d3a04,0x5c140a0b8103204,0x1012170282c1204,0x5c2e250585c0805,0x2c33380c85c1604,0x1c160a0501c080b,0x2c140a058101404,0x28320a0c8280839,0x2c3205020281404,0x14163c07010260e,0x6408190c82c080d,0x5d3a1008274163c,0x6c140a1c85c4a1b,0x64740b0586c360b,0x27424100b82e5219,0x40140a9a0402132,0x41029d090401612,0x28141708064200b,0x642e0b0b8942e17,0xe4140b1d02c3339,0x64160a0c828320a,0x2814001d02c333a,0x180c00000000c00,0x281400030000c00,0x4000600018000a,0x180000030040006,0x180e00030000c00,0x180005030140009,0x140a050000e06,0x300c060002c0c07,0x1a05030040c00,0x140013070180206,0x280006000180006,0xc00030000c00,0x242e0a050240001,0x470010486c121b,0x64141b0506c1a0d,0x340201068280201,0x180c07018281403,0xc1203030180c03,0x1c0606018140605,0xc0e060500c140a,0x18100c01818100b,0xc1c030300c0a03,0x180c03030180605,0x2814030180c0603,0x200608018181403,0xc06060180c0c03,0x18140a0300c0c06,0x180c03030201006,0x200617018280603,0xc06260180c3e03,0x28060a040203e0d,0x1806080400c060e,0x140a09028180c06,0x140a05048140a05,0x18140a0b0180a05,0x140a05030740c1f,0x140a06028143c05,0x140a05030140a05,0x24140a030240a07,0x140a05048181206,0x281405050281405,0x140a0502814140a,0x4ec0a05028140a09,0x280e05028140a05,0x240a0702828140a,0x140a05048140a05,0x140a05028140a05,0x141405050581416,0x5028140a0a]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_17 : List (List Nat) := [[w11,w50,w106,w164,w205,w241,w242],[w11,w106,w135,w164,w205,w241,w245],[w106,w123,w135,w164,w205,w241,w242],[w84,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w174,w205,w241,w242],[w106,w135,w137,w164,w205,w241,w242],[w106,w135,w138,w164,w205,w241],[w50,w106,w131,w164,w205,w241,w242],[w50,w106,w135,w164,w205,w241,w245],[w106,w135,w155,w164,w205,w241,w242],[w45,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w197,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_17 : LevelN true n120_T 8 n120_d8_17 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x814029981c1407,0x28040a01028040a,0xe41402050280407,0x1c0e07010080402,0x1c0e070b01c0e07,0x1c44070381c0e07,0x80e07038080e07,0x80e060b0181207,0x80c220307c0e02,0x80e020c8380c14,0x82c090b0240e02,0x80e16010242c0e,0x80402010080407,0xe06809178081c0e,0x241234130d0122f,0xbe760504824122f,0x245e13048241205,0x245e0c048245e19,0xbc0a09048bc7009,0xd068341a0381205,0xbc5e161a0246809,0x4f01c34648d06c34,0x2412341a0381c34,0x245e091a0241234,0xd192091a0581209,0x241234048d01209,0x241219048bc5e09,0xbc2c0e048241209,0x385e0e178385e16,0xe07000381c0e,0xc00030000c00,0xe07000940c06,0x18001b0301c0006,0x180200030040c00,0x18000a000180000,0x180a00048180c00,0x280007038180005,0x1606038001406,0x180206000300c06,0x380c01030001a05,0xc00030140013,0x180006000180007,0x400e00008000c00,0x5836160d8580e10,0x400e430a0048601,0x5020010081c2007,0xe07000500201,0x18000a000400006,0xa03028001203,0x28060a0001c0609,0xc18000580c0e00,0x340a150182c000c,0x260e0a80c1c00,0x2000080000005,0xc0025018940003,0x5406070000c0007,0x2a03908000600,0xc00018002a03,0x200006000180007,0x400600030000600,0xc4a030400c0e03,0x200e150180c4c03,0xc06070800c2008,0x2420100480c1008,0x142c05028140a05,0x400e06028140a05,0x143a1d0e8740e10,0x140a050f0140a05,0x140c05080140a05,0x400e10028140a0a,0x403a09038581216,0x140a05028942009,0x140e050381c0e07,0x140a050381c0a05,0x140a05028140a05,0x1414050681c0a07,0x142c050381c1405,0x140a05028580a05,0x140a05098140a05,0x400e10038340a05,0x140a050281c0a07,0x2c085d02010ba05,0x580c040d82c0c0b,0x1c201003858361b,0x50081b0582c1604,0x1808140d8f0780b,0x581404030102004,0x10200403810ba04,0x502004020400804,0x141609020107804,0x400e04048580a04,0x1c080703828080a,0x38080e1e0140807,0x100e100801c0a14,0xf02c0b020584a0b,0x400e04058502d3d,0x400e10038100e07,0x40200d0a0107804,0x167c0d068340a0d,0x4020070b0140a16,0x400a0b0e8741607,0x1c2005028580a0d,0x401a100581c2010,0x1c0a0d02cfc0a05,0x2c0a0b0281c0a10,0x580a16038400a07,0x180810038400e05,0x11020d110104404,0x18cc090e8103a80,0x198080c021980806,0x2e0082207010080c,0x18120403018080d,0x10cc10031980c25,0x357004112a80d11,0x101204034ac1c06,0x1981404050400809,0x101a0e020402004,0x241210049981a0e,0x940809128940866,0x101ab804d001c09,0x40cc04331982066,0xb57004070102066,0x982c161690c2c16,0x142c09168642c2e,0x24122d048240a2d,0x582c2d060582c2d,0x4c0a16070585b3d,0x2682330b0580a2d,0x242c16048245c2e,0x19ccf12168b85c2d,0xcc660e075086722,0xb8122d048241209,0xba80090b0241216,0xb8122e048cc5c09,0x24122e5d8b4122d,0x582c090b0245a2d,0xb45c2d170b42816,0x386633170b45c16,0x3000660e,0x180006030180006,0x180c00030000c00,0x40c0003018000b,0x180000030040006,0x180c00030000c00,0xc00030000c00,0x40006000180006,0x140c05000240c00,0x181400038180c00,0x4816060301c000a,0x18000c030180c00,0x40c00068140c01,0x10c12050004c1c06,0x2416090d8248609,0x6c160d058048601,0x2c16010082c161b,0xc0c060182c0201,0x180c06018180c06,0xc0a030280c1203,0x28060a0301c0606,0xc0c080800c0e06,0x340a0601818100c,0xc260e0300c0c03,0x180c03030180605,0xc0c030180c0603,0x1810030402c0606,0xc06060180c0c03,0x180c060300c0c06,0x180c03030201006,0x20074401d0c0603,0xc06260180c1603,0x38060b04020160d,0x1806080400c060e,0x140a05028180c06,0x140a05048140c05,0x188c061c0180a05,0x140a05030300c0b,0x140a06028143c05,0x140a05030140a05,0x240c09030240a05,0x140a05048181206,0x141205028140a05,0x140a09028140a05,0x140a05028140a05,0x280a0a0281c0a05,0x140a05048140e05,0x140a05028140a09,0x140a05028142605,0x140a0b06030160d,0xa05028140a05]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_18 : List (List Nat) := [[w106,w135,w164,w205,w231,w241,w242],[w53,w106,w135,w164,w205,w241,w242],[w56,w106,w135,w164,w205,w241],[w106,w131,w135,w164,w205,w236,w241,w242],[w35,w106,w131,w135,w164,w205,w241,w242],[w40,w106,w131,w135,w164,w205,w242],[w106,w131,w135,w164,w205,w241,w245],[w106,w131,w135,w164,w201,w205,w242],[w54,w106,w135,w164,w205,w241,w245],[w106,w135,w157,w164,w205,w241,w242],[w44,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w232,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_18 : LevelN true n120_T 8 n120_d8_18 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x5c0c09030180c06,0x181402050081406,0x281402050082a0a,0x3404060d8181606,0x401206010641c06,0x81406050242e06,0x280c0a050281402,0x1c140a01028040d,0x401a06080400c0a,0x8120a010182002,0x280409050281402,0x5c2e09028281402,0x24320e0105c2e09,0x28140a050082e02,0x8140205028040b,0x48160a050080402,0x280407050281402,0x81c02050080a02,0x1c0e0207038040a,0x1c2a070381c0c07,0x180e07038280e07,0x1c0e070281c0e07,0x1c0e070381c0e09,0x1c0e0b0381c0e0a,0x180a070381c1c07,0x182c06048180c06,0x2c0e07038180e07,0x380c140a0183606,0x1c1206048180c21,0x400c070301c0e07,0x1c2006080182006,0x5812070481c0e07,0x581216070242c09,0x2c0e070381c0e16,0x381c140381c0e07,0x5141c05030340a14,0x5180a05030141c05,0x380a0e028141a05,0x180c06070141c05,0x182806028141206,0x180c1b0302c0c15,0x500c0d030240a05,0x240a09058181a06,0x742805048141205,0xe01343218241614,0x2b0521d898182006,0x1c1205028241209,0x240c090201c0402,0x40120a010101402,0x783c09010401216,0x24b85c028081209,0x100c04030240c10,0x241209080242410,0x170b810048401209,0x402010048241209,0x10340c080401604,0x180c2508038200b,0x5c1217038100f47,0x1980c040481c1207,0x183a04330100c06,0x2c0866048241210,0x38160412830cc0c,0x24134421824160e,0x2412ac158762825,0x241205028141209,0x401207050280e16,0x1412090f0781205,0x30126633170b805,0x1701209080241209,0x1981209a40b0125c,0x6c18046602c0866,0x240812048300804,0x10120c020101204,0x10120b2e0240809,0x170083906010180b,0x33008cc66010b804,0x330b85c04b300804,0x330165c6606d981b,0x1012090217036cd,0x24120902024b809,0x1012090205c1204,0x1198092e0101209,0x1012cc02170b85c,0x1198042e09408cc,0x24b85c2e024b809,0x1719acd2e024b85c,0xd04c34218d01234,0xd012341a0d06809,0xf069011a0e06809,0x5241c34088306915,0x2412341a0381c34,0x240a34028241234,0x246819048246809,0x246833048242c09,0x240a34098141209,0xd012091a5281c09,0x246809048d01209,0x241234060241340,0x2412091a0246809,0x241209a40241209,0xf01c09048241209,0x381c3c088301838,0x101c0e070381c0e,0x28c08045181146a3,0x28c16045186d46b4,0x19820a333010360b,0x11461b5228c16b8,0x1168045a0113a0b,0x1014040902c1604,0x28080a058400810,0x290080b520101666,0x113aa31c811460b,0x101604058400804,0x19808a302198cc10,0x9500040228c08a3,0x19968103302c08b4,0x19816b85a0e148b4,0x2e0080b520119c0b,0xcc5c1033040cc0b,0xb84c3f198b8863f,0xb80a3304824180c,0x645c16170241205,0x2412090b0b8322e,0xf00a2e02838662e,0xfc1209170b81233,0xf07e2e171001225,0x381d4b198f0180c,0x941233048247e33,0xcc5c09170e01209,0x301209060b81209,0xb88009170245c09,0x30120c048944a09,0xb8182e1e02c160b,0x381c3c170385c33,0x18000000018000c,0x600018140a00,0xc00030000c0003,0x180200028180200,0xc00030000a00,0xa00018180006,0x200006000180006,0x240600008000600,0xc0c000280c0a00,0x1c000a018280007,0x1803030001603,0x18000d028180206,0xc0a00078380c01,0x140608018140605,0x501a03008cc0203,0xc02010182c1008,0x140a03018040203,0x180c03030180c03,0x140605018240606,0xc14060380c0c03,0x18100b0181c0c0a,0x140c03030201803,0xc1e0e0300c0c03,0x180c03030180605,0xc0c030180c0603,0x180608018200606,0x1406060180c1a05,0x180c06018140a03,0x180606040200c06,0xc0a030300c0c06,0xc0605018200605,0x2010140680c0633,0x34060e19838060b,0x180c06018201003,0x81406028141206,0x814020a0281402,0x183a0605818140a,0x180419070182802,0x80406050240a05,0x8140203028140a,0x400c100301c140a,0x8120a010182002,0x280409050281402,0x240a09028281402,0x5004050c8140405,0x81402050281402,0x281402010080a02,0x28040c050280414,0x80e02050080a02,0x207038040a]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_19 : List (List Nat) := [[w52,w106,w135,w164,w205,w241,w242],[w106,w125,w135,w164,w205,w241,w242],[w83,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w210,w241,w242],[w106,w130,w135,w164,w205,w241,w242],[w106,w133,w135,w164,w205,w241,w242],[w100,w106,w135,w164,w205,w241,w242],[w72,w106,w135,w164,w205,w241,w242],[w35,w106,w135,w205,w236,w241,w242],[w106,w135,w164,w205,w234,w241,w242],[w4,w106,w135,w164,w205,w241,w242],[w106,w117,w135,w164,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_19 : LevelN true n120_T 8 n120_d8_19 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 256 8 [0x1502070706020707,0x60207070a020707,0x902070705020707,0x70c020707070702,0xa070207020b0207,0x6060d0507020702,0x207060505090606,0x1402061d060b0702,0x905050602330e06,0x1006070602020707,0x707020610021006,0x509050907090202,0x207160205160502,0x202070207020207,0x500020e0e020507,0x300060006000005,0x300030003000300,0x100050601000300,0x6000600050006,0x305000903060006,0x30a000703060005,0x306000b0307000a,0xd05060106000c,0x305000f0e060106,0x600060006000500,0x300010003000800,0x305030803050305,0x808140d03010e01,0x101030301010310,0x1000060005050003,0x500090306001000,0xa00070309000503,0xc000e0307000a03,0x506030b000e03,0x5000f0e0e0306,0x300030010001000,0x300030003000300,0xe03000d050d0300,0x6000500030500,0x603000800060006,0x503050300060600,0x30e030305030803,0x1003100808140d03,0xd03080e0803030e,0x1705051710101010,0xa02140a0a02020a,0xb1d1d0b060a0a02,0x510020e0e0e1402,0x100a020a020a1005,0x100a0a020a02070a,0x1010100210101010,0x90a0a02020a0210,0x517050a0a020a02,0x1402050e05020517,0x2020a020a0a0a02,0x2140a0a02020205,0x205020a020c0a0a,0xe0e020a0207020a,0x20602070714020e,0x1610101010070710,0xb07020207160505,0xe0e0e14020b1d1d,0x207071002070702,0x20707050207070a,0x1002070707070209,0xa02070210020707,0x1005051005020702,0x1010070702100207,0x207021010021010,0x502051605160702,0x20702071602050e,0xe02050202020702,0x1b0806080e04020e,0x5080e0404080604,0xb04140810081b08,0x8080b08041b0808,0x100410040604080e,0x504050809040604,0xa040a0807040908,0x805040505040708,0xd050e080e040e0e,0x41004100405040e,0x408100404100404,0x80405100514040e,0x50e050805040805,0x414080814040b08,0xe080504080e1008,0x30a0a03050b0804,0x306161003101006,0x306030703050309,0x307160a030a0a07,0x30b0816030c0816,0x305030e030e0305,0x503050303150310,0x3160a030a0a0303,0x1503031503080308,0xa0a100305050303,0x1e10031008083810,0x31605030a160303,0x303160303050308,0x160a030a08081616,0xa0a000308080303,0x600060006000600,0x906070005050600,0x7060a000a0a0700,0xb0606000c060600,0x600130e06010500,0xd050601,0x6000505050006,0x60006000a0a0a,0x6000601000601,0x6000a00060005,0xa16000100050006,0x10505160516050a,0xa160a1616050116,0x50101050a010105,0x707070707070707,0x70d0a0707070707,0x1002070702070707,0xa07020207101010,0x1d1d1d0a0a020216,0x7021e050505021d,0x100a02020a070202,0x202050502101010,0x202020702070a07,0x202020a020a0202,0x20505020205020a,0x160505161b04041b,0x6161604160a0a16,0x40c0c0406041b16,0x416051b1e1e0b05,0x604040a04100405,0xb04100406041004,0x41e0405041f0404,0x5050904050a0a16,0x1605050407040916,0x1605051605050504,0xa0407160a0a0704,0xa050a04160a0a04,0x1605040a0a040a16,0x516050e04130e16,0xa0a0405040c040d,0x40a041b0a0a0406,0x50a0a06040a0410,0xa04160a040a0a02,0x41005020a040502,0x20a050505051004,0x502040c0c040a02,0x4050405021e0505,0x40404040402040a,0xa02020a04050402,0x505050204050504,0x202040a02040502,0x700020405040202,0x6060000000007,0x7070005060505,0x100060006070006,0x6000006010006,0x906060600060006,0x600db0506050a00,0x7000a060a000707,0x6000c0606000b06,0x60106000d050601,0x500060500130e,0x6000600060007,0x716050700010005,0x117010505160516,0x107170717071705,0x50101050501]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_20 : List (List Nat) := [[w87,w106,w135,w164,w205,w241,w242],[w34,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w168,w205,w241,w242],[w35,w106,w135,w205,w241,w245],[w106,w118,w135,w164,w205,w241,w242],[w86,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w208,w241,w242],[w106,w135,w162,w164,w205,w241,w242],[w17,w40,w106,w135,w164,w205,w242],[w105,w106,w135,w164,w205,w241],[w106,w135,w164,w201,w205,w241,w245],[w17,w106,w135,w164,w205,w241,w245]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_20 : LevelN true n120_T 8 n120_d8_20 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x402e060181c0e03,0xc12030305c2003,0x1c0606018280605,0xc0e070500c1417,0x2c100c018301017,0xc1c030700c0a03,0xc0615018940605,0x5c0e03018140605,0x2006080181c0e03,0xc06150180c2a03,0x1c2e170380c0a05,0x783c03128201147,0x200607018140603,0xc06170180c0a03,0x780617040200e17,0x1006080400c0607,0x6c0e07020180e07,0x102410038100e04,0x1c0e0d0301c0807,0x5c0e040381c0e05,0x1026050381c0e04,0x10360d0281c0e07,0x1c0a05028143604,0x10180c0201c0e07,0x140a1e028140a05,0x100e04038100a04,0x14081f020101604,0x1c0e07038100a04,0x140a05020140a04,0x1c0e07020140a05,0x100e070381c0e04,0x6c08040d8140805,0x5c2e040b0140a16,0x5c0e060206c2e06,0x14080c060100e17,0x102c050d8783c0b,0x102004030100805,0x102e04038400806,0x780805020100804,0x242c05028240804,0x100e160281c1404,0x140a05020580a05,0x300e040b8140a17,0x1c080703828080a,0x38080e0f0140807,0x1c0e0c038100a05,0x300805038780e04,0xb42e2d0b8b40a04,0xb426131685c5a17,0xb40a0d1685c5a17,0xb5c82512b702605,0x48c3a1d8c0b43219,0xb42613028169813,0x943a25a40b43219,0xb4322d128140a25,0x4c322d0284c5a19,0x140a000e8140a1d,0x140006000000000,0xc00030000a05,0x40c00030001806,0x180000030040006,0x180c00030000c00,0x180005028140009,0x1406050000e06,0x300c06000300c07,0x1a05030040c00,0x140013070180206,0x180006000140006,0xa00030000c00,0x300a0c028300001,0x41801028141805,0x14180c060301805,0x140201028140201,0x401806018140a03,0xc1203030302003,0x1c0606018140605,0xc0e0c0500c140c,0x30100c018181009,0xc1c030700c0a03,0xc061b0186c0605,0xc3603018140605,0x30100304030061b,0xc061b0180c3603,0x943e250f80c0a05,0xc180c04020360c,0x1406050180c3c1e,0x3006030280c1003,0x301008060300603,0x201003018783c03,0x142c10080402003,0x281402010282c05,0x18140a010280415,0x788c0206030180c,0x400a0508008321e,0x28200a01028040a,0x40140a010280406,0x402002080402010,0x141402050081402,0x281402050080e0a,0x1404050b0142c05,0x281402060080a0c,0x8140205008180a,0x28040c050080402,0x80a02050080e0a,0x30040a01038040a,0x1c36250d87c040c,0x1c0e15038180e07,0x1c0e070b0140a16,0x500a0c060301807,0x1c0e07028843c1e,0x142c07038180e10,0x1c0e250381c2c05,0x30180c060e41807,0x1c0e07028783c05,0x1c0e0a0381c0e05,0x1c14070381c0e07,0x1c0e130601c0e07,0x1c0a070381c1c07,0x142c070381c0a07,0x140a16028140a16,0x1c0e070381c0e16,0x140e070381c1807,0x302e0402014180c,0x5c0807020240813,0x100804048102e04,0x5808172f0240809,0x348080c061e81217,0x10180406010bc04,0x102e0b2f0100804,0x1c181602030f407,0x10081b2f010bc04,0x1e82c162f1782c1b,0x6da4d2059782c7a,0x11a6042f0102c5e,0x5808d202178087a,0x1782e5e2f178f47a,0x54f4163d1782e5e,0x569c15a68542613,0x53c2a1c06854261c,0x56a21548056a015,0x5426430a90c2a43,0x548615218543813,0x4c3925218552119,0x526853c9bcd43813,0x7026130e52d2090,0x548261c480729813,0xfc803f1b54d2090,0x582c2d0b0582c16,0x585a16168982c43,0x118780c060f05a16,0x582c3f230643352,0x586616048b42c16,0x585b550b0242d54,0x30703c168582c2d,0x10032191b0f0220c,0xb4121602858122d,0xb45a160b0b45a05,0x502c160b0582c16,0xb432160b0582c2d,0x145a13028582c16,0x302c16ab0702c16,0xb42c2d0b0582c2d,0x645e0c0c8307816,0xbc4c190c8bc8619,0x245c19178cc5c09,0xbeae050c864122f,0x305e13048642c05,0x64322f0b0582c0c,0xb86c190c8145e05,0x582c170b8587e2e,0xf0180c1e0585e2f,0x5832190c866a619,0xb85e2f170b82e2e,0x645c19170305c3c,0x642c2f178642c2e,0x642e0c0b05c1816,0x58182f0b0583217,0x645e16178581816,0x30320c]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_21 : List (List Nat) := [[w41,w106,w135,w164,w201,w205,w241],[w17,w41,w106,w135,w164,w205,w241],[w106,w135,w164,w205,w220,w241,w242],[w10,w106,w135,w164,w205,w241,w242],[w106,w164,w201,w205,w230,w241,w242],[w106,w164,w205,w230,w241,w242],[w12,w106,w164,w201,w205,w241,w242],[w12,w106,w164,w205,w241,w242],[w106,w135,w164,w205,w235,w241,w242],[w17,w106,w135,w164,w201,w205,w242],[w106,w135,w164,w201,w205,w241,w246],[w20,w106,w135,w164,w201,w205,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_21 : LevelN true n120_T 8 n120_d8_21 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x5042140a0502814,0x1a02c140b0502814,0x142c130b0502c05,0x582c680b1a01a16,0x1c13a14060302868,0x1a02c160b0593a69,0x58d0150b10c2c16,0x30180b340582c68,0x24d0160b0582c0b,0x5812161d0584a16,0x1a02c1634058d00d,0x1a0169d06030160b,0x14d0090b0142c09,0x582c16340582c68,0x5c2c160b058d016,0x582c16340302c16,0x82e02058080a02,0x5c04430b85c0405,0x84a71048082a17,0x142e0901024e217,0x301802048580a02,0x8160b010582c16,0x641602388095e0b,0x80402010083219,0x174e2712e82c040c,0x804160b05c2e16,0x1c42c0b060301616,0x2ce202011c4e217,0x5804020b1c41871,0x582e0c0b05c1816,0x18160b0300416,0x180c00030000000,0xc000381c0046,0x16060381c0007,0x40006008180006,0x1c0006000180006,0x180006000000c00,0x180006030000c00,0x580e00008000c00,0xa00048180e16,0x2c2c1b0b0140c06,0x1c86140090c0216,0x280c07000280007,0x402070581c3607,0x300c060002c0c14,0x1a05030041400,0x140013070180206,0x1c0e030a0040214,0x6c20030806c0c03,0x140605018240606,0xc141b0380c1203,0x18100a0181c0e0a,0x143603058201803,0x4c1c1b01838060d,0xc36030d80c0a03,0x1c06030a80c3603,0x2016030381c061b,0xc061b0182c1003,0x1c061f1c80c061b,0x20101b0581c3e39,0xc061f0a80c1660,0x2c06080181c0616,0x1c2a03018980603,0xc0e140182c1008,0x582c16018201003,0x6c0e1b0381c0816,0x6c0e070381c0e04,0x10160b0206c0804,0x10281b0a0502814,0x1c0816038580e07,0x1008160381c0e07,0x582c040b0580816,0x1c0e070b0582c16,0x400e040687c0e04,0x12b0140381c0e04,0x100e3a0a01c0e07,0x1c0e0b0381c0e04,0x100e070381c0e04,0x1028040f810080b,0x5828040a0100814,0x1c2010038584a1b,0x6c360b0d840201f,0x525c330d8e8280b,0x402016038402007,0xcc2c0b0b0942c1f,0x1c20071d0502d54,0x400e10038400e10,0x2043e100902c2007,0x2c28100f8402810,0x58089d02274280b,0x2040e1f020102c04,0x1016040201c0807,0x1028040a0113a04,0x1c0e040b0582c16,0x1c0e070206c0e06,0x50080b058100e07,0x1c08140d8502814,0x1c0e040481c2c07,0x102c160201c0e07,0x1c2c160b0582c16,0x1c080b038100e07,0x1c0e04ac8380e07,0x1c1607038342807,0x1c0e070381c0807,0x180c060a0102804,0x340e09030240c06,0x181606068180e06,0x188c06048380c0e,0x6c0c0b03c080c07,0x1a5e0e030342806,0x244409038242c07,0x342809aa838120b,0x1c1c070581c4407,0x6c3e14070382814,0x140a05028143625,0x580a070b0580e16,0x2c0c05028140a05,0x140a050282c180c,0x1c0a05028140a1e,0x140a060281c2c16,0x304a0b080140a05,0x140a050282c4a0c,0x1c0e07028140e07,0x140a050b0140e07,0x140a05028140a05,0x140e07050140e07,0x582c070b0580e0a,0x142c050281c0a07,0x140a0a028240a05,0x140a05098140a05,0x140a05028340a05,0x101404050101404,0x28080a020400804,0x1c14020681c1404,0x100810010100404,0x1c08160b0582c10,0x80e020101c0807,0x1020020c8502814,0x1c0807020100810,0x100404010100e04,0x100e16038100810,0x580407010080e07,0x1c0e070b0082c16,0x80e020201c0e04,0x6c08040d8080402,0x1c0e040b0582c16,0x1c0e070206c0e1b,0x50080b058100e07,0x102c140d8502814,0x1c3e04038100816,0x1c0959038380958,0x1016040201c0807,0x1028040a0103e04,0x102c070b01c0e04,0x5808070381c0e07,0x582c160b0580816,0x640e040381c0e16,0x2c0e07068500e07,0x1c0e07038100e07,0x502814020500807,0x1008140d8502814,0x582c160b0582c14,0x1c0e076b81c2807,0x113a040a0500807,0x102c160b0593a04,0x1c081b0386c0e07,0x2c16040381c0e07,0x1c08040b0102c04,0x1c1a041d01c3e04,0x100e040381c080d,0x10089d020101604,0x1c0816038140e07,0x582c040381c0e07,0x2c0e040381c0e04,0x1c08070382c0e07]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_22 : List (List Nat) := [[w20,w106,w135,w164,w205,w241],[w106,w111,w135,w164,w205,w241,w242],[w95,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w169,w205,w241,w242],[w106,w135,w164,w205,w224,w241,w242],[w9,w106,w135,w164,w205,w241,w242],[w18,w106,w135,w164,w205,w241,w242],[w106,w114,w135,w164,w205,w241,w242],[w93,w106,w135,w164,w205,w241,w242],[w106,w135,w170,w205,w241,w242],[w106,w135,w164,w203,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_22 : LevelN true n120_T 8 n120_d8_22 :=
  levelStep_fast (nl := 129) (nx := n120_x7) (hintWords 512 7 [0x16b40d028341a05,0x16b605028340a0d,0x140e050a01c0a0d,0x341a0d0682c0a0b,0x5436070b0140a16,0x142c0b0d86c1607,0x2c0e0d0681c2c05,0x1c2c050382c1a0d,0x1c3a07028580a16,0x5028000b,0xc00030000c00,0x160600028140a,0x40006008180006,0xc00030000006,0x140009030180006,0xe06030000a06,0x2c0c0700028140a,0x40e00060180c00,0x180206000340a06,0x18000602800260e,0xc00050000c00,0x5c0001000180006,0x2c2e1b0b85c140a,0x2c860b0090c0217,0x2802010c828360a,0x28140305804020b,0x6c2003080400c03,0x140605018240606,0xc140a0380c1203,0x1810070181c360a,0xc0a03058201803,0x40060501838060e,0xc06030180c3603,0x2c061b0500c140a,0xc3603058200608,0xc3e100180c3603,0x20100b080281410,0x2806030c8400610,0xc16030400c2e03,0x2016150180c4c03,0xc06190500c1408,0x6c20100f80c1008,0x140a05028142e05,0x180a05028140a17,0x30180b0b0281416,0x143c05028140a0b,0x142005028140a05,0x400a05028140a06,0x30200b080281410,0x281405028140a10,0x14140a050280a0a,0x140a05028142e05,0x140a05ab8140a05,0x28140a0501c0a05,0x140a050b8140e05,0x140a050281c0a09,0x581416028140a05,0x140a0a028280a0a,0xc0000000000a05,0x1c06000280c0a00,0x1c0e00038000600,0x140c010000c0003,0x605000180200,0x60001c0005,0x180006000180006,0x40003000200006,0x240607018140600,0xc0a03030000a00,0x43201018140608,0x14000380c1a03,0x641008038280607,0x1603018040203,0x180206000300606,0x380c01030001a05,0xc020101828000f,0x4032060181c0e03,0xc1203030642003,0x1c0609018140605,0xc0e070500c1419,0x2c100c018301019,0x640606018283203,0xc1a030280c1e0e,0xc0a030280c060d,0xc0e07018640e03,0x340a0d018200608,0x140605018640603,0x2c0e190c81c0605,0xc32190182c1008,0xc10030380c0a03,0x3406030c80c0605,0x6428030c8201007,0xc1008018640607,0x200c04030203204,0x40081002018081b,0x100a08048100c04,0x281007020241005,0x1c0e04038201404,0x201c04070201404,0x14100d020101005,0x100e080c8202c08,0x20100b040101008,0x1c0805020581019,0x100804020103204,0x580a07020640808,0x140808028200807,0x101608028640a08,0x501004038201007,0x200808028101007,0x50280005,0x600018000600,0xc000300028060a,0x180200028180200,0xc00030000a00,0x140009018180006,0xe03030000a03,0x2c060700028060a,0x40c000600c0c00,0x180206000340a06,0x140003038001e0e,0xc00050000c00,0xc00010000c0008,0x14060801814060a,0x501a03008840203,0xc0201018281008,0x281403018040203,0x342003080400c03,0x140605018240606,0xc140a0380c1203,0x30100b0181c280a,0x1c1a03058201803,0xc1e0e0a80c0c03,0xc060d018400605,0x28060a0500c0603,0x340608018200614,0x1406150180c1a05,0x281410018140a03,0x340610040201610,0xc1403018343210,0xc0605018200605,0x2010140680c0626,0xc4c1405034060a,0x341a03040981003,0x5c0a050b8342010,0x743a0b0a0281414,0x14261e0f0340a0b,0x281410080140a17,0x340a10068401610,0x281414028343c10,0x140a050b8142e05,0x501414068140a13,0x28261e050340a0a,0x201a050f3603c05,0x5c1005040340804,0x103608030201604,0x200814040281006,0x6c1008058200808,0x180804028102e08,0x402004030102004,0x10080b020101404,0x10081902020080d,0x140809040141009,0x201004028281414,0x2c10050e8141004,0x201404050200e04,0x200e04050280807,0x141608070101c0b,0x28080805020080d,0x200a04040501408,0x505820080b]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8 : List (List Nat) := ((((n120_d8_0 ++ n120_d8_1) ++ (n120_d8_2 ++ (n120_d8_3 ++ n120_d8_4))) ++ ((n120_d8_5 ++ (n120_d8_6 ++ n120_d8_7)) ++ (n120_d8_8 ++ (n120_d8_9 ++ n120_d8_10)))) ++ (((n120_d8_11 ++ (n120_d8_12 ++ n120_d8_13)) ++ (n120_d8_14 ++ (n120_d8_15 ++ n120_d8_16))) ++ ((n120_d8_17 ++ (n120_d8_18 ++ n120_d8_19)) ++ (n120_d8_20 ++ (n120_d8_21 ++ n120_d8_22)))))
theorem n120_l8 : LevelN true n120_T 8 n120_d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n120_l8_0 n120_l8_1) (LevelN_append n120_l8_2 (LevelN_append n120_l8_3 n120_l8_4))) (LevelN_append (LevelN_append n120_l8_5 (LevelN_append n120_l8_6 n120_l8_7)) (LevelN_append n120_l8_8 (LevelN_append n120_l8_9 n120_l8_10)))) (LevelN_append (LevelN_append (LevelN_append n120_l8_11 (LevelN_append n120_l8_12 n120_l8_13)) (LevelN_append n120_l8_14 (LevelN_append n120_l8_15 n120_l8_16))) (LevelN_append (LevelN_append n120_l8_17 (LevelN_append n120_l8_18 n120_l8_19)) (LevelN_append n120_l8_20 (LevelN_append n120_l8_21 n120_l8_22)))))
def n120_x8 := toC16 n120_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len8 : 275 = n120_d8.length := by decide +kernel
def n120_d9_0 : List (List Nat) := [[w82,w106,w135,w164,w205,w241,w242],[w106,w135,w160,w164,w205,w241,w242],[w43,w106,w135,w164,w205,w241,w242],[w59,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w189,w205,w241,w242],[w31,w106,w135,w164,w205,w241,w242],[w92,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w228,w241,w242],[w8,w106,w135,w164,w205,w241,w242],[w65,w106,w135,w164,w205,w241,w242],[w102,w106,w135,w164,w205,w241,w242],[w74,w106,w135,w164,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l9_0 : LevelN true n120_T 9 n120_d9_0 :=
  levelStep_fast (nl := 275) (nx := n120_x8) (hintWords 512 7 [0x181a0d030481a06,0x4c120d03380120d,0x341a06708341a06,0x340c1a068340ce2,0x181a0e06818460d,0x181ae3030341c0d,0x182a06048340c0d,0x540c1f030540c15,0x19c80e030341a06,0x181a06048181206,0x380c0d030340c0d,0x25cc09728241c06,0x25ce0e0487c1232,0x343e321907c1a0d,0x341c0e068341c0e,0x340c1203035c606,0x184a061c0341a06,0x6c0c1b030400c39,0x19d033030e81a06,0x400c10030482406,0x182006080182006,0x4c4a10030400c10,0x402406748942406,0x480ceb080480cea,0x6c340676bb0241b,0x481a12030683412,0xe8243309019dc0d,0x9420101c8340c13,0x3bc660d0d8f84a1b,0x4072100d8e81a33,0x6c660d080cc200d,0x482406068340c0d,0x182410780182410,0x4820f1030482013,0x40340609041e406,0xe80c0d083cc0c1a,0x181a06068182410,0x940c15068900c12,0x182a06080182a06,0x3d066061d0340c15,0x400c10030400c06,0x182006080182006,0x9420101c8400c10,0x3d4660d129144a38,0x4072101c8e81a33,0xcc660d080cc200d,0x341a06090340c0d,0x241a067b0241a06,0x340cf7068340c13,0x18340d06819f00d,0x341c0d0308c1a0d,0x341a0e06818260d,0x900c0d030340cf9,0x19f40621818120d,0x340c1b0306c0cfb,0x240c067e0380c0d,0x181a06068181206,0x380c0e030340c0d,0x2494097f025fa09,0x341a097f838121b,0x381c0d0d928941b,0x180c0d070381a0d,0x4000a130990c0c06,0x188c13098182606,0x6c0c1b0340e0501,0x14261e034100a06,0x141a06128140a06,0x940c12030340a12,0x143606128184a06,0x11a0013028140c1e,0x143a050d8148c05,0x11826050284c0a05,0x4200b07234180b05,0x14341b0d016121b,0x4c0b0c06c2c0b0a,0x6c1a050984c2605,0x143c1e0286c3a1d,0x4c2615028783c05,0x942405090941a05,0x11a1a0509c000a0d,0x4440b102343c0b0e,0x16241d0d014341d,0x4c0a1302c501b13,0x944a15068142613,0x4c87000284c2a43,0x11a2c158a90c2a13,0x7a2e05218743a15,0x940a0512814261e,0x744b1912c604a46,0x4c8c050f0780a25,0x740a1d8d0148c05,0x4c0a05098140a05,0x783c058d8743a46,0x4702a050f0780a05,0x480e121c8340edd,0x1e3a160981c1a39,0x1dbd1e0384c2d0d,0x480441a03868451f,0x502607098501a07,0x1182cfa0a8e42a0d,0x4702b23914842c15,0x524815110563c07,0xe42c14930542b25,0x49c0e391c81c2c38,0x504c260a0e44439,0x584416038582c07,0x4a42816940982c46,0x1c28071101c4407,0x180c14130982814,0x45487010305c0c06,0x1a540a91c8a4206,0x6c0c1b95b780d2b,0x1a5c19034b65806,0x281406080182006,0x341412050340c10,0x182006080182406,0x5c140a0b8400c10,0x2a0c0a09cbc2617,0x1c82f3298cc02e13,0x1cc33330c85c3617,0x1c8141b953741534,0x4d4360a0c828320a,0x666c0a0d06c340a,0x4e43213054e01b37,0x64321b068282613,0x401a0a6dc702a72,0x4c140d080481412,0x2826178782a7417,0x2834609d829b92a,0x4c320d054f6781a,0x40201506864260a,0x5e2c1581c082efb,0x17cbe5f9502a3815,0x667e159f054c015,0x4282100b8568019,0x1802142080281410,0x282e100c8402a10,0x5e86173005c2e0a,0x2a8d450a8668819,0x541419050641460,0x1db92b030543219,0x340c12038480c0d,0x5a1007a38582607,0x6e90076dc780e13,0x340f490d8680e1a,0x5026070984e9414,0x180c06035301b4b,0x1a3c07031180c16,0x6c0c1b2f97cbf2b,0x1a9c21035342806,0x1872070b0187206,0xe40c1b030e40c07,0x580e160b01c2806,0x5a9e460b06c2c22,0x1c36071101ea014,0x5036220a0500e14,0x483e0d05868341b,0x544260b0687c240b,0x47c16133f4441752,0x2ead559d82ea953,0x2c260b0682c3557,0x6c2a1b0f8341613,0x5436150d8543615,0x2c341b0d068361b,0x2eb2150dd601757,0x7eb61f3f07eb41f,0x2c341f0fd74175c,0x1fabc7e0587c4c0b,0x98160b0d068175f,0x68340bb082c4d60,0x2c160b13098160b,0x340c1a0d018160b,0x181a06090182406,0x4c870a035888613,0x5966c06b258e9006,0x2c1a060d55c1766,0x5a016130304c2767,0x10c0c060301ad20d,0x1a7c06920188606,0x68341b0d01aae0b,0x180d6b4901ad40b,0x5b80d6d0310c0d6c,0x192406058183e06,0x68177021dbc860b,0x2c87714902c161a,0x248160b0d0681772,0x160b0582c1692]) n120_cfg n120_l8 n120_len8 rfl (by decide +kernel)
def n120_d9_1 : List (List Nat) := [[w104,w106,w135,w164,w205,w241,w242],[w104,w106,w135,w164,w205,w241],[w1,w106,w135,w164,w205,w241],[w77,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w198,w205,w241,w242],[w32,w106,w135,w164,w205,w241,w242],[w106,w129,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w233,w241,w242],[w11,w106,w135,w164,w205,w241,w242],[w50,w106,w135,w164,w205,w241,w242],[w106,w131,w135,w164,w205,w241,w242],[w54,w106,w135,w164,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l9_1 : LevelN true n120_T 9 n120_d9_1 :=
  levelStep_fast (nl := 275) (nx := n120_x8) (hintWords 512 7 [0x341a0d0284c1a0d,0x141a05068341a05,0x340a13028340a13,0x16e81406816e614,0x5d4160d02868160d,0x341a0d068341a05,0x5658140e0140a15,0x4c1a0b0e8741614,0x340a130684c1a0d,0x341a14068140a0d,0x340a0b068341614,0x501a05068341a0d,0x143a05058143805,0x142605098141a05,0x340a0b0a074280d,0x141a05098502614,0x340a1305a4c160d,0x341a0d0684c2613,0x34271406ddeec0d,0x5e81a9306de41b78,0x45e0813068e8740d,0x24eb14d9fcb64a13,0x34740d1d036d493,0xe81a93068e81a3a,0x24d2613be04ef613,0x4c277f49a4efd7d,0x4c26130984c26df,0x4c26130984c2613,0x3a1c8130783c2613,0x49826130984df8f4,0x5ac1e0facd3a812e,0x60b03800984c2613,0x4c27850783f0983,0x618260f0784c2613,0x14260d0361c1e0f,0x340c0d028340c0d,0x141a05098141a05,0x340b880a0340a13,0x14340b068171214,0x37c1a0d02e28160d,0x140a15030180c06,0x1816060a8182806,0x341a06068140c1b,0x181a05028181a13,0x2c0c0d030500c0d,0x700a14028181a05,0x140a050e8141605,0x503a14068140a13,0x2c0a050a0500a0b,0x241210080240a0b,0x480b8b048240a05,0x402039c60242405,0xe80b6c0e876b439,0x4c1a090284c3c1e,0x482409090241a05,0x24218d048482009,0x400a1208024218e,0x14120d068140a09,0x140a09028240a09,0x63c123a028142605,0x242405c80242405,0x480a1a048680b91,0x147405090141a05,0x400a100e840720d,0x140a1e0f0140a1e,0x64c0c0d02e480c0d,0x14240d028341a06,0x340b95ca0341a0d,0x341a05cbe581a0d,0x340a23068340a1a,0x181a05068141a05,0x180a05048180c06,0x740c1f035040c38,0x14260e030340a06,0x4c1a09068141a06,0x181a0d036601a06,0x380a23068181a0d,0x240a09028240a06,0x142605028141205,0x143e1d0e87c1a05,0x141c0e028141c0e,0x1f3406cc8181a07,0x181206030180c0d,0x7c0e100301c0c46,0x380c0d0a0184406,0x340e0d068180d80,0x1c26090681f3609,0x1c34100681c240d,0x34200d0388c200d,0x181206068401a07,0x1c1a06ce0342009,0x8c2006080340c0d,0x242007080182006,0x38121f048881207,0x1c200706850139d,0x382810038400e10,0x5c1a1008034280e,0xe4140a1c85c4a25,0x48240a0902b3c12,0xe81b6d40a06b79f,0x48201706e043219,0x2b380d08043300d,0x34241208048200d,0x401a10408350210,0x288140a5105c2019,0x4814120504c2e17,0x5c4a171285f4017,0x34143a068674219,0x28320a1c828720d,0x2b47a2090481419,0x48141a0d049021a,0x287419090281a19,0x34140d0c8641a0d,0x1b4a060682b4806,0x2b4c09068281a0d,0x28240d0504c120d,0x8c1a0d050681a0d,0x381a0a068381a0a,0x181206030180c0d,0x7c0c0a050e40d18,0x380c0d068199006,0x340d8d048180d82,0x34200d050340c09,0x401a06640400da7,0x281409080182006,0x38121f04b201217,0xe4141f0683413a8,0x381a0a07028320a,0x1f52120901c1a0e,0x1c2412086a82412,0x4c2c1203eac2c12,0x684412038341a07,0x501a07d60883407,0x4828120384c7412,0x581a10080375a0d,0x1c2010038584a25,0xcc7414b7088455c,0x401a100b0530633,0x69c1a10090401a07,0x502410068435c0d,0x4020bb038401a10,0x584a16128580ebb,0x400e3a0a05b5e33,0x5020070801c2007,0x6c00c0d030506633,0x180c060681b6206,0x1a4e068c8181206,0x683606ae82c0d42,0x1b080e030341606,0x6c8120d030341a06,0x341a06098241a06,0x3417b4068340db3,0x4c1a0d070340c1a,0x1b6a0d068381a06,0x340c090681b1c09,0x681a0dd70340c0d,0x181c060682c1a06,0x6813b704ed8120e,0x6e41c09dc02c121a,0x6835ba058341609,0x2c160e0702c161a,0x8c36120802c1c0e,0x6834101186c2410,0x942410118942410,0x482023080482023,0x34200d0682c4610,0x341a0b09040460b,0x6c4a1b1c0342010,0x6c360b0d8402039,0x2f0a330d8e8160b,0x40202306848200d,0x341612080402023,0x40161a068343410,0x2c4a10080e4200d,0xcf76330582c3425,0x2c20390802c740b,0x2c160b058406610]) n120_cfg n120_l8 n120_len8 rfl (by decide +kernel)
def n120_d9_2 : List (List Nat) := [[w106,w134,w135,w164,w205,w241,w242],[w55,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w236,w241,w242],[w35,w106,w135,w164,w205,w241,w242],[w40,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w241,w245],[w41,w106,w135,w164,w205,w241],[w106,w135,w164,w201,w205,w241,w242],[w17,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w204,w205,w241,w242],[w19,w106,w135,w164,w205,w241,w242],[w106,w135,w164,w205,w240,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l9_2 : LevelN true n120_T 9 n120_d9_2 :=
  levelStep_fast (nl := 275) (nx := n120_x8) (hintWords 512 7 [0x177a06de0181a05,0x141206030180c0d,0x2c0c15030500c05,0x380c0d028183a06,0x340a0d068180a13,0x142605068142605,0x6fc280d02ef8280d,0x2c1a050d02c1a05,0x140a06068340a23,0x340c14030340c09,0x340c0d068381606,0x240a09028241a05,0x142605028141205,0x1416140e8501a05,0x380a0d02838260e,0x17800e068140a0e,0x141a0d087041c0d,0x4c0a0d0284c0a0d,0x401a05e10401a05,0x340a1a070340bc3,0x401c0d06817880e,0x503805028541c10,0x2c3a1d058502010,0x380a13070381a05,0x402010080400a05,0x401a0508038200e,0x400a14068341c0d,0x140a050e8141605,0x502014068140a13,0x380a05070400a10,0x4020e5068141cd1,0x282c16028142cfd,0x2a0c0ae28582c0a,0x5bc3a1daf7182d0f,0x580a130f07af605,0x40140a080400a05,0x401a0a090281a10,0x400a100e8436c12,0x4c1413098580a1e,0x142dc7098178e05,0x140a13028140a16,0x5814160984c1413,0x7202c0a0b0280a0a,0x17920a0d058340a,0x3414130284c140d,0x5e1a07028783c05,0x340fcb0bc200fca,0x141a170901c2417,0x7300e130981c27c7,0x1f9a170d01c3417,0x340a130384c0a0d,0x1426167f0944ae6,0x1c2e170385a3405,0x7af805b80743b5f,0x580a050b014261e,0x744bb70385c2e07,0x4c0e050f0780a25,0x142c130985b8e05,0x7382613028140a16,0x1c2e07098142605,0x780a05038780e17,0x179e0c888140a1e,0x48180d02f40190a,0x683405068302405,0x339205e88339805,0x141a050d04c19d2,0x6c3e0d0284c0a13,0x1181805028303625,0x2c180c0586e861b,0x300a130f07afa05,0x943e250f8300a05,0x14161a06033700b,0x141805060143c1e,0x68340c0d014260c,0x2c26050284c0a05,0x780bd305830340c,0x39c0a1e060140a1e,0x4c261309bfdeaef,0x442360a7d126728,0x4c261309f502771,0x6a3439d0984c2613,0x4c27bb0884773af,0x4c26130984c2613,0x4c26130884427ce,0x4c27d608847aa13,0x3422130884c2613,0x341a13098342714,0x4c1a130984c1a0d,0x34260d6b034260d,0x4c261309834743a,0x359ad61a85166929,0xe81a3a068e81b72,0x4c740d6b034740d,0x4dacd60984c2613,0xe4361fec359add7,0x47c0e162306c2c1b,0x1e9007ed06fb21b,0x2c361b0581e8c1b,0x5829861086efc14,0x483e0d038583e39,0x1fbddd0687fb9db,0x6e816070f8e40e12,0x7c7214058683e1f,0x4c2ddf0b04c0e14,0x580e160b01f9807,0x5baa460b02c2c22,0x780161a0d01fae14,0x4c27e10a0340e1a,0x8bc60df10502607,0x1fc00b0d01c341a,0x50160b0a0500e14,0x6e6c0af206e760a,0x4814120803415e5,0x2bcc17098281a10,0x2c341a0504c2fc9,0x2826190682835e0,0x6c20100f8343213,0x2814220bc6c3617,0x5fc160b0d86c161b,0x7c201705e1c3219,0x401610050282010,0x5c20190802c201f,0x5c34220b85c140a,0x2c33d60c85fa60b,0x68441a0578017d8,0x64160a0c828321a,0x581a0d068341619,0x79c320d038580a05,0x6432070681fd019,0x340a0b0e8741607,0x140a160284c3219,0x34320d0c8340e16,0x2c0e190c81c1a07,0x1432190282c1a0d,0x1c2605098141a07,0x142c070b0140e0d,0x140a13028140a16,0x641a07098340e0d,0x340be90c8340e1a,0x4c2819038640e0d,0x640a0d028340e0d,0x2bd40d068280a19,0x34200d057ac1a0d,0x141a0a068401a0a,0x340a0d057b0260d,0x341413068282613,0x17da0b06828340b,0x5c1a10080341a0d,0x50140a0a05c0a05,0x641a05058743a0b,0x400a050b8142619,0x34200b080281410,0x141a19080340a10,0x5c0a17028281414,0x340a05098140a05,0x281a05050501414,0x36432050684c280d,0x341a0d068340a19,0x5436140d8140a15,0x3681ada068340a14,0x14161b0d82c1a05,0x141a05098341a0d,0x14280d068501a05,0x340a0d068341a0d,0x341a05058341a0b,0x340a050e0142805,0x2c1a05098142605,0x142605028143a05,0x51b414068141a05,0x2c281d0a0340ada,0x681a0b028502805,0x2c1a1a058341a05,0x340a0d]) n120_cfg n120_l8 n120_len8 rfl (by decide +kernel)
def n120_d9 : List (List Nat) := (n120_d9_0 ++ (n120_d9_1 ++ n120_d9_2))
theorem n120_l9 : LevelN true n120_T 9 n120_d9 := (LevelN_append n120_l9_0 (LevelN_append n120_l9_1 n120_l9_2))
def n120_x9 := toC16 n120_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len9 : 36 = n120_d9.length := by decide +kernel
def n120_d10_0 : List (List Nat) := [[w106,w135,w164,w205,w241,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l10_0 : LevelN true n120_T 10 n120_d10_0 :=
  levelStep_fast (nl := 36) (nx := n120_x9) (hintWords 256 8 [0x13e0df13dedddcdb,0xe61a1ae5e4e3e2e1,0xeb13eae91313e8e7,0x1af1f0efeeed13ec,0xf513f41313f3f21a,0x1313f71a1a13f613,0xfb1a1afaf91313f8,0x1a131afefd1313fc]) n120_cfg n120_l9 n120_len9 rfl (by decide +kernel)
def n120_d10 : List (List Nat) := n120_d10_0
theorem n120_l10 : LevelN true n120_T 10 n120_d10 := n120_l10_0
def n120_x10 := toC16 n120_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len10 : 1 = n120_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_L : LowN true n120_R n120_T 11 :=
  lowSearch n120_B n120_l10 (by decide +kernel)


def raw : Nat := 389011242676913056
def wit : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [15, 14]⟩, ⟨.not, [13]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n120_T) (V := 13) (p0 := 8) (p1 := 10) (p2 := 26) (p3 := 27)
    (by decide +kernel) (by decide +kernel) n120_B n120_L h hlt

end PEqualNP.Outside.V_meta_127814__k13

theorem PEqualNP.Outside.V_meta_127814__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (389011242676913056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (389011242676913056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127814__k13.upper, PEqualNP.Outside.V_meta_127814__k13.lower⟩
