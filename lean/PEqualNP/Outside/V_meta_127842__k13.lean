import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127842__k13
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


def w0 : Nat := 0xffaaffaaffaa

def w1 : Nat := 0xffff00000000

def w2 : Nat := 0x50005000500050

def w3 : Nat := 0xaa00aa00aa00aa

def w4 : Nat := 0xcc00cc00cc00cc

def w5 : Nat := 0xee00ee00ee00ee

def w6 : Nat := 0xf000f000f000f0

def w7 : Nat := 0xfa00fa00fa00fa

def w8 : Nat := 0xff00aa00aa00aa

def w9 : Nat := 0xff00ff00000000

def w10 : Nat := 0x300030003000300

def w11 : Nat := 0x500050005000500

def w12 : Nat := 0x606060606060606

def w13 : Nat := 0xa0a0a0a0a0a0a0a

def w14 : Nat := 0xace0ace0ace0ace

def w15 : Nat := 0xb000b000b000b00

def w16 : Nat := 0xc0c0c0c0c0c0c0c

def w17 : Nat := 0xc0e0c0e0c0e0c0e

def w18 : Nat := 0xcae0cae0cae0cae

def w19 : Nat := 0xe0c0e0c0e0c0e0c

def w20 : Nat := 0xe0e0e0e0e0e0e0e

def w21 : Nat := 0xf000f000f000f00

def w22 : Nat := 0xf0a0f0a0f0a0f0a

def w23 : Nat := 0xf0a0f0affaaffaa

def w24 : Nat := 0xf0c0f0c0f0c0f0c

def w25 : Nat := 0x1100110011001100

def w26 : Nat := 0x11aa11aa11aa11aa

def w27 : Nat := 0x2200220022002200

def w28 : Nat := 0x2222222222222222

def w29 : Nat := 0x22aa22aa22aa22aa

def w30 : Nat := 0x22ee22ee22ee22ee

def w31 : Nat := 0x2f222f222f222f22

def w32 : Nat := 0x3030303030303030

def w33 : Nat := 0x3232323232323232

def w34 : Nat := 0x32fa32fa32fa32fa

def w35 : Nat := 0x3300330033003300

def w36 : Nat := 0x3322332233223322

def w37 : Nat := 0x3330333033303330

def w38 : Nat := 0x33aa33aa33aa33aa

def w39 : Nat := 0x3b0a3b0a3b0a3b0a

def w40 : Nat := 0x3f0c3f0c3f0c3f0c

def w41 : Nat := 0x4400440044004400

def w42 : Nat := 0x4444444444444444

def w43 : Nat := 0x44cc44cc44cc44cc

def w44 : Nat := 0x44ee44ee44ee44ee

def w45 : Nat := 0x4544454445444544

def w46 : Nat := 0x4c4c4c4c4c4c4c4c

def w47 : Nat := 0x4f444f444f444f44

def w48 : Nat := 0x5050505050505050

def w49 : Nat := 0x50f050f050f050f0

def w50 : Nat := 0x5100510051005100

def w51 : Nat := 0x5400540054005400

def w52 : Nat := 0x5454545454545454

def w53 : Nat := 0x54fc54fc54fc54fc

def w54 : Nat := 0x5500550055005500

def w55 : Nat := 0x5544554455445544

def w56 : Nat := 0x5550555055505550

def w57 : Nat := 0x5555000055550000

def w58 : Nat := 0x5555555500000000

def w59 : Nat := 0x55aa55aa55aa55aa

def w60 : Nat := 0x55cc55cc55cc55cc

def w61 : Nat := 0x5700570057005700

def w62 : Nat := 0x5d005d005d005d00

def w63 : Nat := 0x5d0c5d0c5d0c5d0c

def w64 : Nat := 0x6060606060606060

def w65 : Nat := 0x6666666666666666

def w66 : Nat := 0x7700770077007700

def w67 : Nat := 0x7722772277227722

def w68 : Nat := 0x7744774477447744

def w69 : Nat := 0x7770777077707770

def w70 : Nat := 0x8888888888888888

def w71 : Nat := 0x88aa88aa88aa88aa

def w72 : Nat := 0x88cc88cc88cc88cc

def w73 : Nat := 0x8a8a8a8a8a8a8a8a

def w74 : Nat := 0x8f888f888f888f88

def w75 : Nat := 0x99cc99cc99cc99cc

def w76 : Nat := 0xa0a0a0a0a0a0a0a0

def w77 : Nat := 0xa0aaa0aaa0aaa0aa

def w78 : Nat := 0xa2a2a2a2a2a2a2a2

def w79 : Nat := 0xa8a8a8a8a8a8a8a8

def w80 : Nat := 0xa8fca8fca8fca8fc

def w81 : Nat := 0xaa00aa00aa00aa00

def w82 : Nat := 0xaa22aa22aa22aa22

def w83 : Nat := 0xaa88aa88aa88aa88

def w84 : Nat := 0xaaa0aaa0aaa0aaa0

def w85 : Nat := 0xaaaa0000aaaa0000

def w86 : Nat := 0xaaaaaaaa00000000

def w87 : Nat := 0xaaaaaaaaaaaaaaaa

def w88 : Nat := 0xaaeeaaeeaaeeaaee

def w89 : Nat := 0xaafaaafaaafaaafa

def w90 : Nat := 0xab00ab00ab00ab00

def w91 : Nat := 0xabaaabaaabaaabaa

def w92 : Nat := 0xae00ae00ae00ae00

def w93 : Nat := 0xae0cae0cae0cae0c

def w94 : Nat := 0xaeaeaeaeaeaeaeae

def w95 : Nat := 0xafaaafaaafaaafaa

def w96 : Nat := 0xb0b0b0b0b0b0b0b0

def w97 : Nat := 0xbb00bb00bb00bb00

def w98 : Nat := 0xbbaabbaabbaabbaa

def w99 : Nat := 0xbbb0bbb0bbb0bbb0

def w100 : Nat := 0xbbbabbbabbbabbba

def w101 : Nat := 0xc0c0c0c0c0c0c0c0

def w102 : Nat := 0xc8ccc8ccc8ccc8cc

def w103 : Nat := 0xc8fac8fac8fac8fa

def w104 : Nat := 0xcc00cc00cc00cc00

def w105 : Nat := 0xcc44cc44cc44cc44

def w106 : Nat := 0xcccccccccccccccc

def w107 : Nat := 0xcceecceecceeccee

def w108 : Nat := 0xcd00cd00cd00cd00

def w109 : Nat := 0xcdcccdcccdcccdcc

def w110 : Nat := 0xce00ce00ce00ce00

def w111 : Nat := 0xce0ace0ace0ace0a

def w112 : Nat := 0xcececececececece

def w113 : Nat := 0xcfcccfcccfcccfcc

def w114 : Nat := 0xdcdcdcdcdcdcdcdc

def w115 : Nat := 0xdd00dd00dd00dd00

def w116 : Nat := 0xdd88dd88dd88dd88

def w117 : Nat := 0xddccddccddccddcc

def w118 : Nat := 0xddd0ddd0ddd0ddd0

def w119 : Nat := 0xe0e0e0e0e0e0e0e0

def w120 : Nat := 0xe0eee0eee0eee0ee

def w121 : Nat := 0xe2e2e2e2e2e2e2e2

def w122 : Nat := 0xe8e8e8e8e8e8e8e8

def w123 : Nat := 0xeaeaeaeaeaeaeaea

def w124 : Nat := 0xeceeeceeeceeecee

def w125 : Nat := 0xee00ee00ee00ee00

def w126 : Nat := 0xee44ee44ee44ee44

def w127 : Nat := 0xeeaaeeaaeeaaeeaa

def w128 : Nat := 0xeecceecceecceecc

def w129 : Nat := 0xeee0eee0eee0eee0

def w130 : Nat := 0xeeeeeeeeeeeeeeee

def w131 : Nat := 0xf000f000f000f000

def w132 : Nat := 0xf050f050f050f050

def w133 : Nat := 0xf0a0f0a0f0a0f0a0

def w134 : Nat := 0xf0f0f0f000000000

def w135 : Nat := 0xf0f0f0f0f0f0f0f0

def w136 : Nat := 0xf0faf0faf0faf0fa

def w137 : Nat := 0xf0fef0fef0fef0fe

def w138 : Nat := 0xf1f0f1f0f1f0f1f0

def w139 : Nat := 0xf2f2f2f2f2f2f2f2

def w140 : Nat := 0xf300f300f300f300

def w141 : Nat := 0xf3a2f3a2f3a2f3a2

def w142 : Nat := 0xf3f0f3f0f3f0f3f0

def w143 : Nat := 0xf500f500f500f500

def w144 : Nat := 0xf5c4f5c4f5c4f5c4

def w145 : Nat := 0xf5f0f5f0f5f0f5f0

def w146 : Nat := 0xf8f8f8f8f8f8f8f8

def w147 : Nat := 0xf8faf8faf8faf8fa

def w148 : Nat := 0xfa00fa00fa00fa00

def w149 : Nat := 0xfa32fa32fa32fa32

def w150 : Nat := 0xfaaafaaafaaafaaa

def w151 : Nat := 0xfac8fac8fac8fac8

def w152 : Nat := 0xfaf0faf0faf0faf0

def w153 : Nat := 0xfafafafaaaaaaaaa

def w154 : Nat := 0xfafafafafafafafa

def w155 : Nat := 0xfbaafbaafbaafbaa

def w156 : Nat := 0xfbf0fbf0fbf0fbf0

def w157 : Nat := 0xfc00fc00fc00fc00

def w158 : Nat := 0xfc54fc54fc54fc54

def w159 : Nat := 0xfca8fca8fca8fca8

def w160 : Nat := 0xfcfcfcfcfcfcfcfc

def w161 : Nat := 0xfeaafeaafeaafeaa

def w162 : Nat := 0xff000000ff000000

def w163 : Nat := 0xff00ff0000000000

def w164 : Nat := 0xff00ff00ff00ff00

def w165 : Nat := 0xff0eff0eff0eff0e

def w166 : Nat := 0xff22ff22ff22ff22

def w167 : Nat := 0xff44ff44ff44ff44

def w168 : Nat := 0xff50ff50ff50ff50

def w169 : Nat := 0xffa0ffa0ffa0ffa0

def w170 : Nat := 0xffaaaaaaffaaaaaa

def w171 : Nat := 0xffaaffaa00000000

def w172 : Nat := 0xffaaffaaaaaaaaaa

def w173 : Nat := 0xffaaffaaff00ff00

def w174 : Nat := 0xffaaffaaffaaffaa

def w175 : Nat := 0xffccffccffccffcc

def w176 : Nat := 0xffeeffeeffeeffee

def w177 : Nat := 0xfff0fff0ff00ff00

def w178 : Nat := 0xfff0fff0fff0fff0

def w179 : Nat := 0xffff000000000000

def w180 : Nat := 0xffff0000ffff0000

def w181 : Nat := 0xffffaaaaaaaaaaaa

def w182 : Nat := 0xffffff00ff00ff00

def w183 : Nat := 0xffffffaaffaaffaa

def w184 : Nat := 0xffffffff00000000

def n2_T : Nat := 0x6a6a6a6a6a6a6a6a
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,32,64]
def n2_QM : List Nat := [1,4,16,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_d1_0 : List (List Nat) := [[w87,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1_0 : LevelN true n2_T 1 n2_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_d1 : List (List Nat) := n2_d1_0
theorem n2_l1 : LevelN true n2_T 1 n2_d1 := n2_l1_0
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 1 = n2_d1.length := by decide +kernel
def n2_d2_0 : List (List Nat) := [[w87,w101,w106],[w87,w101],[w16,w87,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_0 : LevelN true n2_T 2 n2_d2_0 :=
  levelStep_fast (nl := 1) (nx := n2_x1) (hintWords 2 64 [0]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_d2 : List (List Nat) := n2_d2_0
theorem n2_l2 : LevelN true n2_T 2 n2_d2 := n2_l2_0
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 3 = n2_d2.length := by decide +kernel
def n2_d3_0 : List (List Nat) := [[w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 :=
  levelStep_fast (nl := 3) (nx := n2_x2) (hintWords 8 21 [0x5458]) n2_cfg n2_l2 n2_len2 rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
def n2_x3 := toC16 n2_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len3 : 1 = n2_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 :=
  lowSearch n2_B n2_l3 (by decide +kernel)

def n9_T : Nat := 0xbcbcbcbcbcbcbcbc
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,16,32,0x80]
def n9_QM : List Nat := [1,2,64]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 7 5 3 8 0x1249 0x7fff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d1_0 : List (List Nat) := [[w46,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l1_0 : LevelN true n9_T 1 n9_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 0) rfl rfl (by decide +kernel)
def n9_d1 : List (List Nat) := n9_d1_0
theorem n9_l1 : LevelN true n9_T 1 n9_d1 := n9_l1_0
def n9_x1 := toC16 n9_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len1 : 1 = n9_d1.length := by decide +kernel
def n9_d2_0 : List (List Nat) := [[w70,w106,w135],[w42,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 1) (nx := n9_x1) (hintWords 2 64 [1]) n9_cfg n9_l1 n9_len1 rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 2 = n9_d2.length := by decide +kernel
def n9_d3_0 : List (List Nat) := [[w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 2) (nx := n9_x2) (hintWords 4 32 [0xe4]) n9_cfg n9_l2 n9_len2 rfl (by decide +kernel)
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

def n10_T : Nat := 0xbcccbcccbcccbccc
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n10_B n9_B n9_L (by decide +kernel)
def n10_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n10_s0
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[2,3,6,7,10,11,12,13,15],[0,1,4,5,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n10_QM : List Nat := [1,2,16,32,0x100,0x200,0x4000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d4_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23011]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 :=
  lowSearch n10_B n10_l4 (by decide +kernel)

def n11_T : Nat := 0xbebebebebebebebe
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,16,32,0x80]
def n11_QM : List Nat := [1,64]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 3 6 2 4 0x555 0xfff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d1_0 : List (List Nat) := [[w42,w154]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l1_0 : LevelN true n11_T 1 n11_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n11_cfg (LevelN_nil true n11_T 0) rfl rfl (by decide +kernel)
def n11_d1 : List (List Nat) := n11_d1_0
theorem n11_l1 : LevelN true n11_T 1 n11_d1 := n11_l1_0
def n11_x1 := toC16 n11_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len1 : 1 = n11_d1.length := by decide +kernel
def n11_d2_0 : List (List Nat) := [[w87,w106,w154],[w42,w87,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2_0 : LevelN true n11_T 2 n11_d2_0 :=
  levelStep_fast (nl := 1) (nx := n11_x1) (hintWords 2 64 [0]) n11_cfg n11_l1 n11_len1 rfl (by decide +kernel)
def n11_d2 : List (List Nat) := n11_d2_0
theorem n11_l2 : LevelN true n11_T 2 n11_d2 := n11_l2_0
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 2 = n11_d2.length := by decide +kernel
def n11_d3_0 : List (List Nat) := [[w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 :=
  levelStep_fast (nl := 2) (nx := n11_x2) (hintWords 4 32 [0xc6]) n11_cfg n11_l2 n11_len2 rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)

def n12_T : Nat := 0xbeeebeeebeeebeee
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n12_B n2_B n2_L (by decide +kernel)
def n12_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n12_s0
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,15],[0,4,8,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def n12_QM : List Nat := [1,16,0x100,0x4000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 4 4 15 12 4 16 0x111111111111 0xffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d4_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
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

def n14_T : Nat := 0xaff8aff8aff8aff8
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n14_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n14_B n11_B n11_L (by decide +kernel)
def n14_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n14_s0
  · exact n14_s1
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2),(2,1,3)]),(0,[(0,0,1)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[2]],[3,4,5,6,7,8,9,10,11,13,15],[0,1,2,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def n14_QM : List Nat := [1,2,4,0x1000,0x4000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 7 7 31 11 5 32 0x4210842108421 0x7fffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d3_0 : List (List Nat) := [[w87,w106,w135,w169],[w49,w87,w106,w164],[w87,w106,w131,w178],[w89,w106,w135,w164],[w77,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [2]) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 5 = n14_d3.length := by decide +kernel
def n14_d4_0 : List (List Nat) := [[w76,w87,w106,w135,w164],[w87,w106,w135,w154,w164],[w3,w87,w106,w135,w164],[w48,w87,w106,w135,w164],[w87,w106,w131,w135,w164],[w87,w106,w135,w164,w178],[w6,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 :=
  levelStep_fast (nl := 5) (nx := n14_x3) (hintWords 32 12 [0x4200808369c01,0x60a48029004c5]) n14_cfg n14_l3 n14_len3 rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 7 = n14_d4.length := by decide +kernel
def n14_d5_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 :=
  levelStep_fast (nl := 7) (nx := n14_x4) (hintWords 32 12 [0x7b95041c0100000,0x4000000100229,0x28d62c00]) n14_cfg n14_l4 n14_len4 rfl (by decide +kernel)
def n14_d5 : List (List Nat) := n14_d5_0
theorem n14_l5 : LevelN true n14_T 5 n14_d5 := n14_l5_0
def n14_x5 := toC16 n14_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len5 : 1 = n14_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 :=
  lowSearch n14_B n14_l5 (by decide +kernel)

def n15_T : Nat := 0xaff8f8f8aff8f8f8
def n15_R : List Nat := [0,1,2,3,4]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n15_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n15_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n15_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s3 : SliceProp true n15_R n15_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n15_B n14_B n14_L (by decide +kernel)
def n15_Z : List SliceD := [(0x11111111,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xff00ff00,6,[0,1,2,4],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
  · exact n15_s3
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[]),(3,[(0,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[(3,2,3)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[3,4,5,6,7,11,12,13,14,15,19,20,21,22,23,24,25,26,27,29,31],[0,1,2,8,9,10,16,17,18,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000]
def n15_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x10000000,0x40000000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 8 8 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d6_0 : List (List Nat) := [[w87,w106,w135,w164,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l6_0 : LevelN true n15_T 6 n15_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1012492492481000,0x37f58db600000000,0xdb6db]) n15_cfg (LevelN_nil true n15_T 5) rfl rfl (by decide +kernel)
def n15_d6 : List (List Nat) := n15_d6_0
theorem n15_l6 : LevelN true n15_T 6 n15_d6 := n15_l6_0
def n15_x6 := toC16 n15_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len6 : 1 = n15_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 7 :=
  lowSearch n15_B n15_l6 (by decide +kernel)

def n18_T : Nat := 0xeac8eac8eac8eac8
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n18_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d3_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)

def n20_T : Nat := 0xe8e8e8e8e8e8e8e8
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [8,32,64,0x80]
def n20_QM : List Nat := [1,2,4,16]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 15 4 4 16 0x1111 0xffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d3_0 : List (List Nat) := [[w87,w106,w135]]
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

def n21_T : Nat := 0xe8a8e8a8e8a8e8a8
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n21_B n20_B n20_L (by decide +kernel)
def n21_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [8,32,0x80,0x800,0x2000,0x4000,0x8000]
def n21_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d4_0 : List (List Nat) := [[w87,w106,w135,w164]]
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

def n22_T : Nat := 0xe8a8c800e8a8c800
def n22_R : List Nat := [0,1,2,3,4]
def n22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xaaaaaaaa,4,[1,4,2,3],false) :=
  mkSlice (w := 1) n22_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0xcccccccc,4,[0,3,2,4],false) :=
  mkSlice (w := 2) n22_B n18_B n18_L (by decide +kernel)
def n22_Z : List SliceD := [(0xaaaaaaaa,4,[1,4,2,3],false),(0xcccccccc,4,[0,3,2,4],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n22_s0
  · exact n22_s1
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[11,14,15,19,21,23,27,29,30,31],[0,1,2,3,4,5,6,7,8,9,10,12,13,16,17,18,20,22,24,25,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [0x800,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x40000000,0x80000000]
def n22_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x1000,0x2000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 2 2 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d5_0 : List (List Nat) := [[w87,w106,w135,w164,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5_0 : LevelN true n22_T 5 n22_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [12]) n22_cfg (LevelN_nil true n22_T 4) rfl rfl (by decide +kernel)
def n22_d5 : List (List Nat) := n22_d5_0
theorem n22_l5 : LevelN true n22_T 5 n22_d5 := n22_l5_0
def n22_x5 := toC16 n22_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len5 : 1 = n22_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 6 :=
  lowSearch n22_B n22_l5 (by decide +kernel)

def n23_T : Nat := 0x3e3e3e3e3e3e3e3e
def n23_R : List Nat := [0,1,2]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,4,8,16,32]
def n23_QM : List Nat := [1,64,0x80]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 7 5 3 8 0x1249 0x7fff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d1_0 : List (List Nat) := [[w106,w139]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l1_0 : LevelN true n23_T 1 n23_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n23_cfg (LevelN_nil true n23_T 0) rfl rfl (by decide +kernel)
def n23_d1 : List (List Nat) := n23_d1_0
theorem n23_l1 : LevelN true n23_T 1 n23_d1 := n23_l1_0
def n23_x1 := toC16 n23_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len1 : 1 = n23_d1.length := by decide +kernel
def n23_d2_0 : List (List Nat) := [[w106,w130,w135],[w13,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_0 : LevelN true n23_T 2 n23_d2_0 :=
  levelStep_fast (nl := 1) (nx := n23_x1) (hintWords 2 64 [1]) n23_cfg n23_l1 n23_len1 rfl (by decide +kernel)
def n23_d2 : List (List Nat) := n23_d2_0
theorem n23_l2 : LevelN true n23_T 2 n23_d2 := n23_l2_0
def n23_x2 := toC16 n23_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len2 : 2 = n23_d2.length := by decide +kernel
def n23_d3_0 : List (List Nat) := [[w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 :=
  levelStep_fast (nl := 2) (nx := n23_x2) (hintWords 4 32 [0x6c]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 :=
  lowSearch n23_B n23_l3 (by decide +kernel)

def n24_T : Nat := 0x3eee3eee3eee3eee
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n24_B n23_B n23_L (by decide +kernel)
def n24_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n24_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d4_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_d4 : List (List Nat) := n24_d4_0
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := n24_l4_0
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)

def n25_T : Nat := 0x6e6e6e6e6e6e6e6e
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,32,64]
def n25_QM : List Nat := [1,16,0x80]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 7 5 3 8 0x1249 0x7fff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d1_0 : List (List Nat) := [[w78,w106]]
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
def n25_d2_0 : List (List Nat) := [[w76,w87,w106],[w13,w87,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2_0 : LevelN true n25_T 2 n25_d2_0 :=
  levelStep_fast (nl := 1) (nx := n25_x1) (hintWords 2 64 [1]) n25_cfg n25_l1 n25_len1 rfl (by decide +kernel)
def n25_d2 : List (List Nat) := n25_d2_0
theorem n25_l2 : LevelN true n25_T 2 n25_d2 := n25_l2_0
def n25_x2 := toC16 n25_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len2 : 2 = n25_d2.length := by decide +kernel
def n25_d3_0 : List (List Nat) := [[w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 2) (nx := n25_x2) (hintWords 4 32 [0xe4]) n25_cfg n25_l2 n25_len2 rfl (by decide +kernel)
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

def n26_T : Nat := 0x6aea6aea6aea6aea
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n26_B n25_B n25_L (by decide +kernel)
def n26_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n26_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x118000011]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)

def n29_T : Nat := 0xacacacacacacacac
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,8,32,0x80]
def n29_QM : List Nat := [1,2,16,64]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 15 4 4 16 0x1111 0xffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d2_0 : List (List Nat) := [[w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 1) rfl rfl (by decide +kernel)
def n29_d2 : List (List Nat) := n29_d2_0
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := n29_l2_0
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 1 = n29_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 3 :=
  lowSearch n29_B n29_l2 (by decide +kernel)

def n30_T : Nat := 0x1bfc1bfc1bfc1bfc
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n30_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n30_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n30_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s3 : SliceProp true n30_R n30_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n30_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s4 : SliceProp true n30_R n30_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n30_B n29_B n29_L (by decide +kernel)
def n30_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,3,0],false),(0xf0f,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
  · exact n30_s3
  · exact n30_s4
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(0,[]),(1,[]),(3,[]),(2,[(0,1,2)]),(3,[(0,0,2)]),(2,[(2,1,2)]),(3,[(3,0,2)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(2,[(2,0,2)]),(2,[(0,0,2)]),(1,[(1,0,2)]),(0,[(1,0,2)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12],[0,1,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x800,0x1000]
def n30_QM : List Nat := [1,2,0x400,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 15 15 63 10 6 64 0x41041041041041 0xfffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d3_0 : List (List Nat) := [[w53,w106,w135,w164],[w80,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 2 = n30_d3.length := by decide +kernel
def n30_d4_0 : List (List Nat) := [[w81,w106,w135,w160,w164],[w35,w81,w106,w135,w164],[w21,w81,w106,w135,w164],[w54,w106,w135,w160,w164],[w35,w54,w106,w135,w164],[w21,w54,w106,w135,w164],[w79,w106,w135,w160,w164],[w52,w106,w135,w160,w164],[w35,w87,w135,w160,w164],[w21,w87,w106,w160,w164],[w87,w106,w135,w157,w164],[w10,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 :=
  levelStep_fast (nl := 2) (nx := n30_x3) (hintWords 32 12 [0x10c620018b80de2]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4_1 : List (List Nat) := [[w24,w87,w106,w135,w164],[w87,w106,w135,w142,w164],[w37,w87,w106,w135,w164],[w87,w106,w113,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_1 : LevelN true n30_T 4 n30_d4_1 :=
  levelStep_fast (nl := 2) (nx := n30_x3) (hintWords 2 64 []) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4 : List (List Nat) := (n30_d4_0 ++ n30_d4_1)
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := (LevelN_append n30_l4_0 n30_l4_1)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 16 = n30_d4.length := by decide +kernel
def n30_d5_0 : List (List Nat) := [[w81,w106,w135,w164],[w54,w106,w135,w164],[w87,w106,w135,w160,w164],[w87,w106,w135,w164,w175],[w35,w87,w106,w135,w164],[w87,w106,w135,w164,w178],[w21,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_0 : LevelN true n30_T 5 n30_d5_0 :=
  levelStep_fast (nl := 16) (nx := n30_x4) (hintWords 32 12 [0x108421084510845,0xd0000a62bca3,0x10c6318c6718cf1,0x226001d0791c42,0x18862a894a0a680,0xb84812042193c76,0x2dd0019c1021,0x11806000802,0x10c620036001001,0xde700849ae1000,0x802001ce00401,0x4e800118060,0xebc110c6200004,0x10042629121000]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_d5 : List (List Nat) := n30_d5_0
theorem n30_l5 : LevelN true n30_T 5 n30_d5 := n30_l5_0
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 7 = n30_d5.length := by decide +kernel
def n30_d6_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 :=
  levelStep_fast (nl := 7) (nx := n30_x5) (hintWords 32 12 [0x10de21886208861,0xa12619048188603,0x2a4]) n30_cfg n30_l5 n30_len5 rfl (by decide +kernel)
def n30_d6 : List (List Nat) := n30_d6_0
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := n30_l6_0
def n30_x6 := toC16 n30_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len6 : 1 = n30_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 :=
  lowSearch n30_B n30_l6 (by decide +kernel)

def n31_T : Nat := 0x1bfcfcfc1bfcfcfc
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,26,27),(1,0,2),(2,0,4),(3,16,24),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x55555555,5,[2,1,3,4],false) :=
  mkSlice (w := 0) n31_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n31_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0x33333333,5,[2,3,4,0],false) :=
  mkSlice (w := 0) n31_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n31_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s4 : SliceProp true n31_R n31_T (0xff00ff00,7,[0,1,2,4],false) :=
  mkSlice (w := 8) n31_B n30_B n30_L (by decide +kernel)
def n31_Z : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[2,3,4,0],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff00,7,[0,1,2,4],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
  · exact n31_s4
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(0,0,3)]),(4,[(3,0,3)]),(4,[(1,1,2)]),(4,[(1,1,3)]),(4,[(3,1,3)]),(4,[(1,2,3)]),(4,[(3,2,3)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[2,3,4,5,6,7,10,11,12,13,14,15,18,19,20,21,22,23,24,25,27,28],[0,1,8,9,16,17,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x10000000]
def n31_QM : List Nat := [1,2,0x100,0x200,0x10000,0x20000,0x4000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 12 12 1023 22 10 1024 0x40100401004010040100401004010040100401004010040100401 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d7_0 : List (List Nat) := [[w87,w106,w135,w164,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l7_0 : LevelN true n31_T 7 n31_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x5041014010101010,0x9282424232726101,0x44444444b3a34343,4]) n31_cfg (LevelN_nil true n31_T 6) rfl rfl (by decide +kernel)
def n31_d7 : List (List Nat) := n31_d7_0
theorem n31_l7 : LevelN true n31_T 7 n31_d7 := n31_l7_0
def n31_x7 := toC16 n31_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len7 : 1 = n31_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 8 :=
  lowSearch n31_B n31_l7 (by decide +kernel)

def n32_T : Nat := 0x7e7e7e7e7e7e7e7e
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,16,32,64]
def n32_QM : List Nat := [1,0x80]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 3 6 2 4 0x555 0xfff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d2_0 : List (List Nat) := [[w70,w130,w135],[w87,w106,w139],[w73,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 1) rfl rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 3 = n32_d2.length := by decide +kernel
def n32_d3_0 : List (List Nat) := [[w70,w87,w106,w135],[w87,w106,w130,w135],[w13,w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 3) (nx := n32_x2) (hintWords 16 16 [0xb400]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 3 = n32_d3.length := by decide +kernel
def n32_d4_0 : List (List Nat) := [[w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 :=
  levelStep_fast (nl := 3) (nx := n32_x3) (hintWords 32 12 [0x8a1497088359420]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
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

def n33_T : Nat := 0x1ffa1ffa1ffa1ffa
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n33_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n33_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n33_B n23_B n23_L (by decide +kernel)
def n33_Z : List SliceD := [(0x5555,4,[2,3,1],false),(0x3333,5,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000]
def n33_QM : List Nat := [1,4,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 7 7 31 11 5 32 0x4210842108421 0x7fffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d5_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1249440000000000,0x6b1924a]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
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

def n35_T : Nat := 0x3efc3efc3efc3efc
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n35_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n35_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n35_B n23_B n23_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n35_QM : List Nat := [1,2,0x100,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 7 7 31 11 5 32 0x4210842108421 0x7fffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d5_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x58d0000001000040,0x2492496]) n35_cfg (LevelN_nil true n35_T 4) rfl rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)

def n36_T : Nat := 0xaac0aac0aac0aac0
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n36_B n29_B n29_L (by decide +kernel)
def n36_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n36_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d3_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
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

def n37_T : Nat := 0x7f607f607f607f6
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n37_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n37_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n37_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xcccc,3,[3,0,2],true) :=
  mkSlice (w := 2) n37_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s4 : SliceProp true n37_R n37_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n37_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s5 : SliceProp true n37_R n37_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n37_B n11_B n11_L (by decide +kernel)
def n37_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,3,[3,1,2],true),(0x3333,4,[0,2,3],false),(0xcccc,3,[3,0,2],true),(0xf0f,4,[3,0,1],false),(0xff,4,[2,0,1],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
  · exact n37_s4
  · exact n37_s5
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(0,[(2,0,1)]),(4,[]),(2,[]),(0,[(2,0,1),(1,2,3)]),(5,[]),(0,[(2,0,2)]),(0,[(1,0,1)]),(5,[(1,0,2)]),(2,[(2,0,1)]),(5,[(3,0,1)]),(4,[(1,0,1)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[],[0]],[1,2,4,5,6,7,8,9,10],[0,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,4,16,32,64,0x80,0x100,0x200,0x400]
def n37_QM : List Nat := [1,8,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 14 14 127 9 7 128 0x102040810204081 0x7fffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w87,w106,w135,w165],[w22,w87,w160,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [6]) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 2 = n37_d3.length := by decide +kernel
def n37_d4_0 : List (List Nat) := [[w20,w87,w106,w135,w164],[w5,w87,w106,w135,w164],[w7,w87,w106,w135,w164],[w33,w106,w135,w154,w164],[w87,w135,w160,w164,w174],[w7,w106,w135,w154,w164],[w13,w106,w135,w164,w175],[w22,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 :=
  levelStep_fast (nl := 2) (nx := n37_x3) (hintWords 16 16 [0xf011f4082037e31]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 8 = n37_d4.length := by decide +kernel
def n37_d5_0 : List (List Nat) := [[w87,w106,w130,w135,w164],[w87,w106,w135,w154,w164],[w87,w135,w160,w164],[w13,w106,w135,w164],[w87,w106,w135,w164,w174],[w87,w106,w135,w164,w178]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 :=
  levelStep_fast (nl := 8) (nx := n37_x4) (hintWords 32 12 [0x100410000000440,0x8020780e070085,0x80200002100400,0x800e00880029080,0x4e4424908921120,0x12884210a52a932,0x8424084210845b,0x5d16422c8458421,0x401000242108c,0x235a2000bc90000,0x20020090800d400,0x21c8721082288a4,4]) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 6 = n37_d5.length := by decide +kernel
def n37_d6_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_0 : LevelN true n37_T 6 n37_d6_0 :=
  levelStep_fast (nl := 6) (nx := n37_x5) (hintWords 32 12 [0x904910d9e1285c1,0x3970525cb0a94e1,0x39264]) n37_cfg n37_l5 n37_len5 rfl (by decide +kernel)
def n37_d6 : List (List Nat) := n37_d6_0
theorem n37_l6 : LevelN true n37_T 6 n37_d6 := n37_l6_0
def n37_x6 := toC16 n37_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len6 : 1 = n37_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 7 :=
  lowSearch n37_B n37_l6 (by decide +kernel)

def n39_T : Nat := 0x1e1e1e1e1e1e1e1e
def n39_R : List Nat := [0,1,2]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,4,8,16]
def n39_QM : List Nat := [1,32,64,0x80]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 15 4 4 16 0x1111 0xffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d1_0 : List (List Nat) := [[w130,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l1_0 : LevelN true n39_T 1 n39_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 0) rfl rfl (by decide +kernel)
def n39_d1 : List (List Nat) := n39_d1_0
theorem n39_l1 : LevelN true n39_T 1 n39_d1 := n39_l1_0
def n39_x1 := toC16 n39_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len1 : 1 = n39_d1.length := by decide +kernel
def n39_d2_0 : List (List Nat) := [[w87,w130,w135],[w130,w135],[w28,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2_0 : LevelN true n39_T 2 n39_d2_0 :=
  levelStep_fast (nl := 1) (nx := n39_x1) (hintWords 2 64 [0]) n39_cfg n39_l1 n39_len1 rfl (by decide +kernel)
def n39_d2 : List (List Nat) := n39_d2_0
theorem n39_l2 : LevelN true n39_T 2 n39_d2 := n39_l2_0
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 3 = n39_d2.length := by decide +kernel
def n39_d3_0 : List (List Nat) := [[w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 3) (nx := n39_x2) (hintWords 8 21 [0x5458]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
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

def n40_T : Nat := 0x1efa1efa1efa1efa
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n40_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n40_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s3 : SliceProp true n40_R n40_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n40_B n39_B n39_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
  · exact n40_s3
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n40_QM : List Nat := [1,4,0x100,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d5_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff40000ffaa010]) n40_cfg (LevelN_nil true n40_T 4) rfl rfl (by decide +kernel)
def n40_d5 : List (List Nat) := n40_d5_0
theorem n40_l5 : LevelN true n40_T 5 n40_d5 := n40_l5_0
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 1 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 6 :=
  lowSearch n40_B n40_l5 (by decide +kernel)

def n42_T : Nat := 0x7fe07fe07fe07fe
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n42_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n42_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xf0f,5,[0,1,3],false) :=
  mkSlice (w := 0) n42_B n32_B n32_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,5,[0,1,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(2,[(1,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2),(1,1,3)]),(0,[(2,0,2)]),(1,[(1,0,2)]),(2,[(1,0,2)]),(2,[(3,0,2),(1,1,3)]),(2,[(3,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[],[0]],[1,2,3,4,5,6,7,8,9,10],[0,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200,0x400]
def n42_QM : List Nat := [1,0x800,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 11 11 63 10 6 64 0x41041041041041 0xfffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d3_0 : List (List Nat) := [[w87,w106,w137,w164],[w35,w106,w147,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [37]) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_d3 : List (List Nat) := n42_d3_0
theorem n42_l3 : LevelN true n42_T 3 n42_d3 := n42_l3_0
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 2 = n42_d3.length := by decide +kernel
def n42_d4_0 : List (List Nat) := [[w35,w87,w130,w135,w164],[w87,w106,w125,w135,w164],[w87,w106,w135,w164,w176],[w5,w87,w106,w135,w164],[w25,w87,w106,w135,w164],[w35,w87,w135,w164,w175],[w36,w87,w106,w135,w164],[w35,w98,w106,w135,w164],[w87,w98,w106,w135,w164],[w87,w117,w135,w164],[w35,w71,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 2) (nx := n42_x3) (hintWords 16 16 [0x4907044761b02400,0xc4799]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 11 = n42_d4.length := by decide +kernel
def n42_d5_0 : List (List Nat) := [[w87,w106,w130,w135,w164],[w87,w106,w135,w164,w174],[w35,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 11) (nx := n42_x4) (hintWords 32 12 [0x58001880200000,0x7358118c2b10860,0x46c1b0000041c0f,0x80a03113448,0x52822800157fe72,0x140425294258841,2]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_d5 : List (List Nat) := n42_d5_0
theorem n42_l5 : LevelN true n42_T 5 n42_d5 := n42_l5_0
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 3 = n42_d5.length := by decide +kernel
def n42_d6_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6_0 : LevelN true n42_T 6 n42_d6_0 :=
  levelStep_fast (nl := 3) (nx := n42_x5) (hintWords 32 12 [0x600210042010160,0x689e20844108a00,0x8421]) n42_cfg n42_l5 n42_len5 rfl (by decide +kernel)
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

def n43_T : Nat := 0x3fe03fe03fe03fe
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n43_B n23_B n23_L (by decide +kernel)
def n43_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200]
def n43_QM : List Nat := [1,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d4_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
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

def n46_T : Nat := 0xa8cca8cca8cca8cc
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
def n46_Z : List SliceD := []
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by simp [n46_Z]
def n46_C : List (Nat × List (Nat × Nat × Nat)) := []
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [4,8,64,0x80,0x800,0x2000,0x8000]
def n46_QM : List Nat := [1,2,16,32,0x100,0x200,0x400,0x1000,0x4000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d3_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3_0 : LevelN true n46_T 3 n46_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n46_cfg (LevelN_nil true n46_T 2) rfl rfl (by decide +kernel)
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

def n48_T : Nat := 0x7eee7eee7eee7eee
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xf0f0,5,[0,1,3],false) :=
  mkSlice (w := 4) n48_B n32_B n32_L (by decide +kernel)
def n48_Z : List SliceD := [(0xf0f0,5,[0,1,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,14],[0,4,8,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n48_QM : List Nat := [1,16,0x100,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 13 13 15 12 4 16 0x111111111111 0xffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d5_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_0 : LevelN true n48_T 5 n48_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x876500004321,0xcba9]) n48_cfg (LevelN_nil true n48_T 4) rfl rfl (by decide +kernel)
def n48_d5 : List (List Nat) := n48_d5_0
theorem n48_l5 : LevelN true n48_T 5 n48_d5 := n48_l5_0
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 1 = n48_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 6 :=
  lowSearch n48_B n48_l5 (by decide +kernel)

def n53_T : Nat := 0x2e2e2e2e2e2e2e2e
def n53_R : List Nat := [0,1,2]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
def n53_Z : List SliceD := []
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by simp [n53_Z]
def n53_C : List (Nat × List (Nat × Nat × Nat)) := []
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,4,8,32]
def n53_QM : List Nat := [1,16,64,0x80]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 0 0 15 4 4 16 0x1111 0xffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d2_0 : List (List Nat) := [[w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l2_0 : LevelN true n53_T 2 n53_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n53_cfg (LevelN_nil true n53_T 1) rfl rfl (by decide +kernel)
def n53_d2 : List (List Nat) := n53_d2_0
theorem n53_l2 : LevelN true n53_T 2 n53_d2 := n53_l2_0
def n53_x2 := toC16 n53_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len2 : 1 = n53_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 3 :=
  lowSearch n53_B n53_l2 (by decide +kernel)

def n54_T : Nat := 0x1a1a1a1a1a1a1a1a
def n54_R : List Nat := [0,1,2]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
def n54_Z : List SliceD := []
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by simp [n54_Z]
def n54_C : List (Nat × List (Nat × Nat × Nat)) := []
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,8,16]
def n54_QM : List Nat := [1,4,32,64,0x80]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 0 0 31 3 5 32 0x421 0x7fff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d1_0 : List (List Nat) := [[w87,w96],[w123,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l1_0 : LevelN true n54_T 1 n54_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n54_cfg (LevelN_nil true n54_T 0) rfl rfl (by decide +kernel)
def n54_d1 : List (List Nat) := n54_d1_0
theorem n54_l1 : LevelN true n54_T 1 n54_d1 := n54_l1_0
def n54_x1 := toC16 n54_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len1 : 2 = n54_d1.length := by decide +kernel
def n54_d2_0 : List (List Nat) := [[w87,w130,w135],[w42,w87,w135],[w87,w101,w135],[w32,w87,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_0 : LevelN true n54_T 2 n54_d2_0 :=
  levelStep_fast (nl := 2) (nx := n54_x1) (hintWords 2 64 [2]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2 : List (List Nat) := n54_d2_0
theorem n54_l2 : LevelN true n54_T 2 n54_d2 := n54_l2_0
def n54_x2 := toC16 n54_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len2 : 4 = n54_d2.length := by decide +kernel
def n54_d3_0 : List (List Nat) := [[w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_0 : LevelN true n54_T 3 n54_d3_0 :=
  levelStep_fast (nl := 4) (nx := n54_x2) (hintWords 4 32 [0xe4]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3 : List (List Nat) := n54_d3_0
theorem n54_l3 : LevelN true n54_T 3 n54_d3 := n54_l3_0
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 1 = n54_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 4 :=
  lowSearch n54_B n54_l3 (by decide +kernel)

def n57_T : Nat := 0x2c2c2c2c2c2c2c2c
def n57_R : List Nat := [0,1,2]
def n57_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
def n57_Z : List SliceD := []
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by simp [n57_Z]
def n57_C : List (Nat × List (Nat × Nat × Nat)) := []
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [4,8,32]
def n57_QM : List Nat := [1,2,16,64,0x80]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 0 0 31 3 5 32 0x421 0x7fff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d1_0 : List (List Nat) := [[w106,w119],[w114,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l1_0 : LevelN true n57_T 1 n57_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n57_cfg (LevelN_nil true n57_T 0) rfl rfl (by decide +kernel)
def n57_d1 : List (List Nat) := n57_d1_0
theorem n57_l1 : LevelN true n57_T 1 n57_d1 := n57_l1_0
def n57_x1 := toC16 n57_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len1 : 2 = n57_d1.length := by decide +kernel
def n57_d2_0 : List (List Nat) := [[w106,w130,w135],[w28,w106,w135],[w76,w106,w135],[w48,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l2_0 : LevelN true n57_T 2 n57_d2_0 :=
  levelStep_fast (nl := 2) (nx := n57_x1) (hintWords 2 64 [2]) n57_cfg n57_l1 n57_len1 rfl (by decide +kernel)
def n57_d2 : List (List Nat) := n57_d2_0
theorem n57_l2 : LevelN true n57_T 2 n57_d2 := n57_l2_0
def n57_x2 := toC16 n57_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len2 : 4 = n57_d2.length := by decide +kernel
def n57_d3_0 : List (List Nat) := [[w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3_0 : LevelN true n57_T 3 n57_d3_0 :=
  levelStep_fast (nl := 4) (nx := n57_x2) (hintWords 4 32 [0xe4]) n57_cfg n57_l2 n57_len2 rfl (by decide +kernel)
def n57_d3 : List (List Nat) := n57_d3_0
theorem n57_l3 : LevelN true n57_T 3 n57_d3 := n57_l3_0
def n57_x3 := toC16 n57_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len3 : 1 = n57_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 4 :=
  lowSearch n57_B n57_l3 (by decide +kernel)

def n71_T : Nat := 0x7f807f807f807f8
def n71_R : List Nat := [0,1,2,3]
def n71_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n71_B n39_B n39_L (by decide +kernel)
def n71_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n71_s0
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400]
def n71_QM : List Nat := [1,2,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d4_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_0 : LevelN true n71_T 4 n71_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x24000]) n71_cfg (LevelN_nil true n71_T 3) rfl rfl (by decide +kernel)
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

def n72_T : Nat := 0x777f8880777f888
def n72_R : List Nat := [0,1,2,3,4]
def n72_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s0 : SliceProp true n72_R n72_T (0xaaaaaaaa,5,[2,3,1,4],false) :=
  mkSlice (w := 1) n72_B n71_B n71_L (by decide +kernel)
def n72_Z : List SliceD := [(0xaaaaaaaa,5,[2,3,1,4],false)]
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by
  simp only [n72_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n72_s0
def n72_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[],[3,7,11,12,13,14,15,16,17,18,20,21,22,24,25,26],[0,1,2,4,5,6,8,9,10,19,23,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [8,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000]
def n72_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x80000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 4 4 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d5_0 : List (List Nat) := [[w87,w106,w135,w164,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_0 : LevelN true n72_T 5 n72_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe5400]) n72_cfg (LevelN_nil true n72_T 4) rfl rfl (by decide +kernel)
def n72_d5 : List (List Nat) := n72_d5_0
theorem n72_l5 : LevelN true n72_T 5 n72_d5 := n72_l5_0
def n72_x5 := toC16 n72_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len5 : 1 = n72_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 6 :=
  lowSearch n72_B n72_l5 (by decide +kernel)

def n73_T : Nat := 0x17ee17ee17ee17ee
def n73_R : List Nat := [0,1,2,3]
def n73_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n73_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s1 : SliceProp true n73_R n73_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n73_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s2 : SliceProp true n73_R n73_T (0xf0f,5,[0,1,3],false) :=
  mkSlice (w := 0) n73_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s3 : SliceProp true n73_R n73_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n73_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s4 : SliceProp true n73_R n73_T (0xff00,4,[0,1,2],true) :=
  mkSlice (w := 8) n73_B n20_B n20_L (by decide +kernel)
def n73_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,4,[0,3,2],false),(0xf0f,5,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],true)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n73_s0
  · exact n73_s1
  · exact n73_s2
  · exact n73_s3
  · exact n73_s4
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(1,[]),(2,[(1,0,1)]),(2,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(3,[]),(0,[(2,1,2),(2,0,3)]),(0,[(2,1,2)]),(2,[(3,1,2)]),(1,[(2,1,2)])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[[],[0]],[1,2,3,5,6,7,8,9,10,12],[0,4,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x400,0x1000]
def n73_QM : List Nat := [1,16,0x800,0x2000,0x4000,0x8000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 12 12 63 10 6 64 0x41041041041041 0xfffffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d3_0 : List (List Nat) := [[w87,w106,w120,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_0 : LevelN true n73_T 3 n73_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [8]) n73_cfg (LevelN_nil true n73_T 2) rfl rfl (by decide +kernel)
def n73_d3 : List (List Nat) := n73_d3_0
theorem n73_l3 : LevelN true n73_T 3 n73_d3 := n73_l3_0
def n73_x3 := toC16 n73_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len3 : 1 = n73_d3.length := by decide +kernel
def n73_d4_0 : List (List Nat) := [[w35,w87,w130,w135,w164],[w20,w87,w106,w130,w164],[w87,w106,w125,w135,w164],[w25,w87,w106,w135,w164],[w21,w87,w106,w130,w164],[w87,w98,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_0 : LevelN true n73_T 4 n73_d4_0 :=
  levelStep_fast (nl := 1) (nx := n73_x3) (hintWords 16 16 [0x9c747746501]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4 : List (List Nat) := n73_d4_0
theorem n73_l4 : LevelN true n73_T 4 n73_d4 := n73_l4_0
def n73_x4 := toC16 n73_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len4 : 6 = n73_d4.length := by decide +kernel
def n73_d5_0 : List (List Nat) := [[w87,w106,w130,w135,w164],[w35,w87,w106,w135,w164],[w21,w87,w106,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_0 : LevelN true n73_T 5 n73_d5_0 :=
  levelStep_fast (nl := 6) (nx := n73_x4) (hintWords 32 12 [0xc8211882208421,0x38da32106c10861,0x5f10c06f001c4,0x426004452880,0x2ce75a4e748000,0x16982404,0]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5 : List (List Nat) := n73_d5_0
theorem n73_l5 : LevelN true n73_T 5 n73_d5 := n73_l5_0
def n73_x5 := toC16 n73_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len5 : 3 = n73_d5.length := by decide +kernel
def n73_d6_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_0 : LevelN true n73_T 6 n73_d6_0 :=
  levelStep_fast (nl := 3) (nx := n73_x5) (hintWords 32 12 [0x800012048110581,0x846800220882,0x1c4]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6 : List (List Nat) := n73_d6_0
theorem n73_l6 : LevelN true n73_T 6 n73_d6 := n73_l6_0
def n73_x6 := toC16 n73_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len6 : 1 = n73_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_L : LowN true n73_R n73_T 7 :=
  lowSearch n73_B n73_l6 (by decide +kernel)

def n89_T : Nat := 0x7ffff8807ffff88
def n89_R : List Nat := [0,1,2,3,4]
def n89_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_B : baseOK n89_T n89_R n89_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s0 : SliceProp true n89_R n89_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n89_B n33_B n33_L (by decide +kernel)
def n89_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,3,4],false)]
theorem n89_Z_ok : ∀ s ∈ n89_Z, SliceProp true n89_R n89_T s := by
  simp only [n89_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n89_s0
def n89_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n89_t : Tabs := (n89_C.map (mkCut true n89_Z),[],[],[3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[0,1,2,4,5,6,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_tp : TabsP true n89_R n89_T n89_t :=
  mkTabsP (cutsGood n89_Z_ok (by decide +kernel)) (by decide +kernel)
def n89_PM : List Nat := [8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def n89_QM : List Nat := [1,2,4,16,32,64,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n89_C16 := toC16 n89_t.cuts
def n89_K16 := toC16 (n89_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_cfg : DagCfg true n89_R n89_T n89_E n89_t 25 25 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n89_PM n89_QM n89_C16 n89_K16 := mkDagCfg n89_B n89_tp (by decide +kernel)
def n89_d6_0 : List (List Nat) := [[w87,w106,w135,w164,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_l6_0 : LevelN true n89_T 6 n89_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0,0x398a00000000000,0x884307b9ac5a928,0xbdaa42526318852,24]) n89_cfg (LevelN_nil true n89_T 5) rfl rfl (by decide +kernel)
def n89_d6 : List (List Nat) := n89_d6_0
theorem n89_l6 : LevelN true n89_T 6 n89_d6 := n89_l6_0
def n89_x6 := toC16 n89_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_len6 : 1 = n89_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_L : LowN true n89_R n89_T 7 :=
  lowSearch n89_B n89_l6 (by decide +kernel)

def n91_T : Nat := 0x7feffaa07feffaa
def n91_R : List Nat := [0,1,2,3,4]
def n91_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,16,20),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_B : baseOK n91_T n91_R n91_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s0 : SliceProp true n91_R n91_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n91_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s1 : SliceProp true n91_R n91_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n91_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s2 : SliceProp true n91_R n91_T (0xf0f0f0f,6,[0,3,1,4],false) :=
  mkSlice (w := 0) n91_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s3 : SliceProp true n91_R n91_T (0x30303030,4,[0,3,4],false) :=
  mkSlice (w := 4) n91_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s4 : SliceProp true n91_R n91_T (0xffff0000,7,[0,1,2,3],false) :=
  mkSlice (w := 16) n91_B n42_B n42_L (by decide +kernel)
def n91_Z : List SliceD := [(0x33333333,5,[0,3,2,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,6,[0,3,1,4],false),(0x30303030,4,[0,3,4],false),(0xffff0000,7,[0,1,2,3],false)]
theorem n91_Z_ok : ∀ s ∈ n91_Z, SliceProp true n91_R n91_T s := by
  simp only [n91_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n91_s0
  · exact n91_s1
  · exact n91_s2
  · exact n91_s3
  · exact n91_s4
def n91_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,0,3)]),(4,[(1,0,3)]),(4,[(2,0,3)]),(4,[(3,0,3)]),(4,[])]
def n91_t : Tabs := (n91_C.map (mkCut true n91_Z),[],[],[1,3,5,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26],[0,2,4,6,16,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_tp : TabsP true n91_R n91_T n91_t :=
  mkTabsP (cutsGood n91_Z_ok (by decide +kernel)) (by decide +kernel)
def n91_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def n91_QM : List Nat := [1,4,16,64,0x10000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n91_C16 := toC16 n91_t.cuts
def n91_K16 := toC16 (n91_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_cfg : DagCfg true n91_R n91_T n91_E n91_t 9 9 1023 22 10 1024 0x40100401004010040100401004010040100401004010040100401 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n91_PM n91_QM n91_C16 n91_K16 := mkDagCfg n91_B n91_tp (by decide +kernel)
def n91_d7_0 : List (List Nat) := [[w87,w106,w135,w164,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_l7_0 : LevelN true n91_T 7 n91_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x8888765423320110,0x1101801010120110,0x88888323223232]) n91_cfg (LevelN_nil true n91_T 6) rfl rfl (by decide +kernel)
def n91_d7 : List (List Nat) := n91_d7_0
theorem n91_l7 : LevelN true n91_T 7 n91_d7 := n91_l7_0
def n91_x7 := toC16 n91_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_len7 : 1 = n91_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_L : LowN true n91_R n91_T 8 :=
  lowSearch n91_B n91_l7 (by decide +kernel)

def n96_T : Nat := 0x17ae17ae17ae17ae
def n96_R : List Nat := [0,1,2,3]
def n96_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_B : baseOK n96_T n96_R n96_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s0 : SliceProp true n96_R n96_T (0x5555,3,[3,1,2],false) :=
  mkSlice (w := 0) n96_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s1 : SliceProp true n96_R n96_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n96_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s2 : SliceProp true n96_R n96_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n96_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s3 : SliceProp true n96_R n96_T (0xf0f,5,[0,1,3],false) :=
  mkSlice (w := 0) n96_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s4 : SliceProp true n96_R n96_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n96_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s5 : SliceProp true n96_R n96_T (0xff00,4,[0,1,2],true) :=
  mkSlice (w := 8) n96_B n20_B n20_L (by decide +kernel)
def n96_Z : List SliceD := [(0x5555,3,[3,1,2],false),(0x3333,4,[0,3,2],false),(0xcccc,3,[3,2,0],true),(0xf0f,5,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],true)]
theorem n96_Z_ok : ∀ s ∈ n96_Z, SliceProp true n96_R n96_T s := by
  simp only [n96_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n96_s0
  · exact n96_s1
  · exact n96_s2
  · exact n96_s3
  · exact n96_s4
  · exact n96_s5
def n96_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(5,[]),(3,[(1,0,1)]),(4,[]),(3,[(2,0,1)]),(3,[(0,0,2)]),(3,[(3,0,2)]),(3,[(3,1,2)]),(3,[(1,0,1),(0,0,1)]),(4,[(1,0,1)]),(3,[(0,0,1)]),(3,[(0,0,1),(1,0,1)]),(3,[(1,0,2)]),(4,[(3,0,1)]),(3,[(3,0,1)]),(1,[(2,0,2)]),(3,[(2,0,2)]),(3,[(3,0,2),(1,1,3)]),(4,[(0,1,2)]),(4,[(3,1,2)]),(1,[(0,0,2)]),(3,[(2,0,1),(2,2,3)]),(3,[(3,0,1),(1,2,3)]),(3,[(3,0,1),(2,2,3)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,1,2)]),(4,[(3,0,1),(2,2,3)]),(4,[(0,1,2),(1,0,3)]),(1,[(2,0,2),(2,1,3)]),(3,[(0,0,2),(1,0,2)]),(3,[(2,0,2),(1,1,3)]),(3,[(2,0,2),(2,1,3)]),(3,[(3,0,2),(2,1,3)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(3,[(3,1,2),(1,0,3)]),(1,[(0,1,2)]),(3,[(1,1,2)]),(3,[(2,1,2),(1,0,3)]),(3,[(2,1,2),(2,0,3)]),(3,[(3,1,2),(2,0,3)])]
def n96_t : Tabs := (n96_C.map (mkCut true n96_Z),[],[[]],[1,2,3,5,7,8,9,10,12],[0,4,6,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_tp : TabsP true n96_R n96_T n96_t :=
  mkTabsP (cutsGood n96_Z_ok (by decide +kernel)) (by decide +kernel)
def n96_PM : List Nat := [2,4,8,32,0x80,0x100,0x200,0x400,0x1000]
def n96_QM : List Nat := [1,16,64,0x800,0x2000,0x4000,0x8000]
def n96_C16 := toC16 n96_t.cuts
def n96_K16 := toC16 (n96_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_cfg : DagCfg true n96_R n96_T n96_E n96_t 44 44 127 9 7 128 0x102040810204081 0x7fffffffffffffff n96_PM n96_QM n96_C16 n96_K16 := mkDagCfg n96_B n96_tp (by decide +kernel)
def n96_d3_0 : List (List Nat) := [[w81,w98,w106,w135],[w130,w146,w164,w174],[w87,w122,w130,w164],[w65,w87,w119,w164],[w20,w65,w87,w164],[w64,w65,w87,w164],[w12,w65,w87,w164],[w35,w44,w87,w135],[w20,w35,w81,w87],[w26,w87,w106,w135],[w35,w87,w126,w135],[w3,w20,w35,w87]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l3_0 : LevelN true n96_T 3 n96_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n96_cfg (LevelN_nil true n96_T 2) rfl rfl (by decide +kernel)
def n96_d3_1 : List (List Nat) := [[w30,w87,w119,w164],[w33,w87,w135,w167],[w87,w97,w107,w135],[w87,w97,w106,w136],[w87,w97,w117,w135],[w95,w97,w106,w135],[w77,w97,w106,w135],[w87,w97,w106,w138],[w91,w97,w106,w135],[w19,w35,w81,w87],[w81,w98,w135,w160],[w35,w81,w94,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l3_1 : LevelN true n96_T 3 n96_d3_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [27]) n96_cfg (LevelN_nil true n96_T 2) rfl rfl (by decide +kernel)
def n96_d3_2 : List (List Nat) := [[w16,w81,w98,w135],[w26,w81,w106,w135],[w26,w98,w106,w135],[w35,w87,w135,w158],[w3,w35,w52,w135],[w75,w87,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l3_2 : LevelN true n96_T 3 n96_d3_2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n96_cfg (LevelN_nil true n96_T 2) rfl rfl (by decide +kernel)
def n96_d3 : List (List Nat) := (n96_d3_0 ++ (n96_d3_1 ++ n96_d3_2))
theorem n96_l3 : LevelN true n96_T 3 n96_d3 := (LevelN_append n96_l3_0 (LevelN_append n96_l3_1 n96_l3_2))
def n96_x3 := toC16 n96_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len3 : 30 = n96_d3.length := by decide +kernel
def n96_d4_0 : List (List Nat) := [[w87,w106,w125,w135,w164],[w87,w106,w115,w135,w164],[w35,w81,w87,w106,w135],[w87,w98,w106,w135,w164],[w87,w130,w146,w164],[w87,w106,w146,w164,w174],[w54,w87,w106,w146,w164],[w66,w87,w130,w135,w164],[w65,w87,w130,w135,w164],[w65,w87,w135,w164],[w70,w130,w135,w164,w174],[w70,w87,w119,w130,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_0 : LevelN true n96_T 4 n96_d4_0 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 64 10 [0x2d2c00800acb02,0xb72c70bcc02d32e,0xbee]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_1 : List (List Nat) := [[w20,w70,w87,w130,w164],[w67,w87,w106,w135,w164],[w87,w106,w116,w135,w164],[w69,w87,w106,w135,w164],[w74,w87,w106,w135,w164],[w70,w95,w106,w135,w164],[w70,w87,w113,w135,w164],[w87,w115,w130,w135,w164],[w44,w87,w106,w135,w164],[w35,w81,w87,w130,w135],[w20,w81,w87,w106,w164],[w25,w81,w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_1 : LevelN true n96_T 4 n96_d4_1 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 64 10 [0xcc2006406000c0c,0x2c0b4d33]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_2 : List (List Nat) := [[w20,w87,w106,w164,w174],[w87,w106,w125,w135,w174],[w87,w106,w126,w135,w164],[w87,w106,w130,w136,w164],[w3,w35,w87,w130,w135],[w3,w20,w87,w106,w164],[w3,w25,w87,w106,w135],[w20,w54,w87,w106,w164],[w54,w87,w106,w125,w135],[w79,w130,w135,w164],[w87,w125,w135,w160,w164],[w87,w130,w135,w157,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_2 : LevelN true n96_T 4 n96_d4_2 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 64 10 [0x1931060f6035052,0xd77481185df6,0x1040001]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_3 : List (List Nat) := [[w87,w121,w130,w135,w164],[w87,w130,w135,w140,w164],[w16,w87,w125,w135,w164],[w16,w25,w87,w135,w164],[w30,w87,w130,w135,w164],[w87,w104,w119,w130,w164],[w20,w87,w104,w130,w164],[w20,w87,w104,w164],[w71,w130,w135,w164],[w20,w35,w87,w164],[w87,w106,w119,w125,w164],[w5,w87,w106,w119,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_3 : LevelN true n96_T 4 n96_d4_3 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 64 10 [0x5554b8e0350300c,0x481041000040041,0x1df4]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_4 : List (List Nat) := [[w20,w87,w106,w125,w164],[w5,w20,w87,w106,w164],[w84,w106,w130,w135,w164],[w56,w106,w130,w135,w164],[w87,w106,w129,w135,w164],[w87,w106,w120,w135,w164],[w42,w87,w115,w135,w164],[w87,w106,w118,w135,w164],[w28,w56,w106,w135,w164],[w31,w87,w106,w135,w164],[w87,w106,w135,w154,w167],[w13,w87,w106,w135,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_4 : LevelN true n96_T 4 n96_d4_4 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 64 10 [0x300044181481052,0x39081]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_5 : List (List Nat) := [[w81,w87,w97,w106,w135],[w87,w97,w106,w135,w174],[w3,w87,w97,w106,w135],[w54,w87,w97,w106,w135],[w87,w97,w135,w160,w164],[w87,w97,w106,w135,w178],[w21,w87,w97,w106,w135],[w87,w97,w98,w106,w135],[w25,w87,w97,w106,w135],[w87,w97,w106,w135,w154],[w13,w87,w97,w106,w135],[w87,w97,w106,w135,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_5 : LevelN true n96_T 4 n96_d4_5 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 64 10 [0xfbd0fc01aec2eac,0x1d49d6bff2c702]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_6 : List (List Nat) := [[w15,w87,w97,w106,w135],[w87,w97,w135,w160],[w33,w42,w87,w135,w164],[w42,w81,w106,w135,w174],[w35,w42,w81,w87,w135],[w36,w42,w87,w135,w164],[w42,w87,w107,w135,w164],[w42,w87,w106,w136,w164],[w3,w35,w42,w87,w135],[w42,w87,w117,w135,w164],[w42,w87,w135,w157,w164],[w35,w68,w87,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_6 : LevelN true n96_T 4 n96_d4_6 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 128 9 [0x20468e9a3a71f40,0x337611d0408d9639,0x10b3c]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_7 : List (List Nat) := [[w87,w99,w106,w135,w164],[w37,w42,w87,w135,w164],[w47,w87,w106,w135,w164],[w42,w95,w106,w135,w164],[w42,w77,w106,w135,w164],[w87,w106,w135,w148,w174],[w87,w107,w135,w154,w164],[w87,w105,w135,w154,w164],[w3,w54,w106,w135,w154],[w54,w87,w106,w135,w148],[w87,w106,w108,w135,w164],[w4,w33,w87,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_7 : LevelN true n96_T 4 n96_d4_7 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 64 10 [0x7e6fd044100102,0x54101b]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_8 : List (List Nat) := [[w106,w127,w135,w154,w164],[w29,w106,w135,w154,w164],[w34,w87,w106,w135,w164],[w87,w106,w135,w148,w175],[w87,w106,w135,w151,w164],[w87,w106,w135,w149,w164],[w87,w103,w106,w135,w164],[w35,w87,w106,w135,w148],[w87,w104,w112,w135,w164],[w87,w106,w110,w135,w164],[w87,w104,w106,w135,w143],[w4,w87,w106,w135,w143]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_8 : LevelN true n96_T 4 n96_d4_8 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 32 12 [0xf8242b00213105e]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_9 : List (List Nat) := [[w87,w106,w111,w135,w164],[w13,w106,w127,w135,w164],[w87,w106,w135,w144,w164],[w14,w87,w106,w135,w164],[w39,w87,w106,w135,w164],[w35,w81,w87,w128,w135],[w19,w81,w87,w106,w164],[w16,w87,w128,w135,w164],[w87,w104,w128,w135,w164],[w35,w43,w81,w87,w135],[w81,w87,w106,w117,w135],[w59,w87,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_9 : LevelN true n96_T 4 n96_d4_9 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 128 9 [0xa838304092]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_10 : List (List Nat) := [[w36,w81,w87,w106,w135],[w53,w87,w106,w135,w164],[w35,w81,w87,w135,w160],[w87,w93,w106,w135,w164],[w81,w94,w106,w135,w164],[w81,w87,w106,w135,w140],[w16,w35,w81,w87,w135],[w81,w106,w127,w135,w164],[w60,w81,w87,w106,w135],[w55,w81,w87,w106,w135],[w81,w98,w106,w135,w164],[w35,w81,w98,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_10 : LevelN true n96_T 4 n96_d4_10 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 128 9 [0x44050c143030812c,4]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_11 : List (List Nat) := [[w81,w87,w98,w106,w135],[w81,w98,w106,w135],[w35,w71,w81,w106,w135],[w81,w95,w106,w135,w164],[w79,w106,w135,w164,w174],[w52,w106,w135,w164,w174],[w87,w106,w135,w157,w174],[w87,w106,w135,w159,w164],[w87,w106,w135,w141,w164],[w16,w36,w87,w135,w164],[w16,w87,w107,w135,w164],[w17,w87,w107,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_11 : LevelN true n96_T 4 n96_d4_11 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 128 9 [0x5644851a2b5]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_12 : List (List Nat) := [[w54,w59,w87,w106,w135],[w3,w87,w106,w117,w135],[w87,w106,w135,w158,w164],[w3,w52,w106,w135,w164],[w3,w35,w87,w135,w160],[w18,w87,w106,w135,w164],[w3,w87,w106,w135,w140],[w3,w16,w35,w87,w135],[w35,w38,w87,w106,w135],[w3,w87,w98,w106,w135],[w54,w106,w127,w135,w164],[w41,w87,w117,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_12 : LevelN true n96_T 4 n96_d4_12 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 128 9 [0x911e4060202380,0x49000812c0818100,60]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_13 : List (List Nat) := [[w87,w104,w117,w135,w164],[w54,w98,w106,w135,w164],[w54,w87,w106,w138,w164],[w25,w72,w87,w135,w164],[w54,w95,w106,w135,w164],[w54,w87,w109,w135,w164],[w54,w87,w102,w135,w164],[w51,w87,w106,w135,w164],[w80,w87,w106,w135,w164],[w54,w87,w106,w135,w157],[w63,w87,w106,w135,w164],[w50,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_13 : LevelN true n96_T 4 n96_d4_13 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 128 9 [0x28c3004725600,0x82]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_14 : List (List Nat) := [[w54,w94,w106,w135,w164],[w54,w78,w106,w135,w164],[w29,w54,w106,w135,w164],[w54,w71,w106,w135,w164],[w54,w77,w106,w135,w164],[w61,w87,w106,w135,w164],[w87,w90,w106,w135,w164],[w52,w87,w104,w135,w164],[w35,w52,w87,w135,w164],[w87,w127,w135,w160,w164],[w87,w98,w135,w160,w164],[w87,w106,w135,w161,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_14 : LevelN true n96_T 4 n96_d4_14 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 128 9 [0x38498f480804004,2]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4_15 : List (List Nat) := [[w87,w92,w106,w135,w164],[w35,w87,w94,w135,w164],[w62,w87,w106,w135,w164],[w87,w106,w135,w155,w164],[w35,w40,w87,w135,w164],[w16,w87,w98,w135,w164],[w87,w104,w113,w135,w164],[w35,w87,w106,w147,w164],[w87,w100,w106,w135,w164],[w87,w124,w135,w164],[w45,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_15 : LevelN true n96_T 4 n96_d4_15 :=
  levelStep_fast (nl := 30) (nx := n96_x3) (hintWords 128 9 [0x2889808202080c3,0x102040000200104,4]) n96_cfg n96_l3 n96_len3 rfl (by decide +kernel)
def n96_d4 : List (List Nat) := ((((n96_d4_0 ++ n96_d4_1) ++ (n96_d4_2 ++ n96_d4_3)) ++ ((n96_d4_4 ++ n96_d4_5) ++ (n96_d4_6 ++ n96_d4_7))) ++ (((n96_d4_8 ++ n96_d4_9) ++ (n96_d4_10 ++ n96_d4_11)) ++ ((n96_d4_12 ++ n96_d4_13) ++ (n96_d4_14 ++ n96_d4_15))))
theorem n96_l4 : LevelN true n96_T 4 n96_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n96_l4_0 n96_l4_1) (LevelN_append n96_l4_2 n96_l4_3)) (LevelN_append (LevelN_append n96_l4_4 n96_l4_5) (LevelN_append n96_l4_6 n96_l4_7))) (LevelN_append (LevelN_append (LevelN_append n96_l4_8 n96_l4_9) (LevelN_append n96_l4_10 n96_l4_11)) (LevelN_append (LevelN_append n96_l4_12 n96_l4_13) (LevelN_append n96_l4_14 n96_l4_15))))
def n96_x4 := toC16 n96_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len4 : 191 = n96_d4.length := by decide +kernel
def n96_d5_0 : List (List Nat) := [[w87,w106,w130,w135,w164],[w28,w87,w106,w135,w164],[w81,w87,w106,w135,w164],[w54,w87,w106,w135,w164],[w35,w87,w106,w135,w164],[w87,w106,w146,w164],[w66,w87,w106,w135,w164],[w70,w87,w130,w135,w164],[w70,w87,w106,w135,w154,w164],[w70,w87,w106,w135,w164,w174],[w54,w70,w87,w106,w135,w164],[w70,w87,w106,w135,w164,w178]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_0 : LevelN true n96_T 5 n96_d5_0 :=
  levelStep_fast (nl := 191) (nx := n96_x4) (hintWords 64 10 [0x81000042040040,0x461410430c1042,0x1c004000004406c,0x40000b401000c0,0xc0200080040000,0x104b84000100100,0xc9243081042,0x41001bc0100100,0x12e0811010c1281,0x30080101041081,0xc80c40340180082,0x186082082082082,0x81042004100186,0xb30000c6183,0xc0c035d00000082,0x36380080cc0000,0x36e4fc470c6e37,0x3b004003189cba]) n96_cfg n96_l4 n96_len4 rfl (by decide +kernel)
def n96_d5_1 : List (List Nat) := [[w21,w70,w87,w106,w135,w164],[w28,w87,w130,w135,w164],[w87,w106,w130,w135,w154,w164],[w13,w87,w106,w130,w135,w164],[w81,w87,w106,w130,w135,w164],[w87,w106,w130,w135,w164,w174],[w3,w87,w106,w130,w135,w164],[w54,w87,w106,w130,w135,w164],[w87,w130,w135,w160,w164],[w16,w87,w130,w135,w164],[w87,w104,w130,w135,w164],[w35,w87,w130,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_1 : LevelN true n96_T 5 n96_d5_1 :=
  levelStep_fast (nl := 191) (nx := n96_x4) (hintWords 128 9 [0x604f803d0019e00,0x302010000003,0x30208601020403f,0xc22000010404106,0x484220c00000303,0x2091620f0209b43,0xb1e3020204201,0x104080ca09249c8,0xc020824c9624201,0x106040809a04005,0x203380800604081,0x103401000006781,0x30614605040a882,0x20000605a74818c,0x15aa040821950102,0x204004095cad6,0x102302010204058,0x1602040c88204102,0x402040d9]) n96_cfg n96_l4 n96_len4 rfl (by decide +kernel)
def n96_d5_2 : List (List Nat) := [[w87,w106,w119,w130,w164],[w20,w87,w106,w130,w135,w164],[w20,w87,w106,w130,w164],[w20,w87,w106,w164],[w87,w106,w125,w130,w135,w164],[w87,w106,w125,w135,w164],[w5,w87,w106,w130,w135,w164],[w25,w87,w106,w135,w164],[w87,w106,w130,w135,w164,w178],[w21,w87,w106,w130,w135,w164],[w28,w87,w106,w135,w139,w164],[w27,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_2 : LevelN true n96_T 5 n96_d5_2 :=
  levelStep_fast (nl := 191) (nx := n96_x4) (hintWords 128 9 [0x10a0409702040b7,0x5b03683010a06a81,0x102146010600101,0x10205c03021408c,0x5d03700d60204092,0x1202049052418301,0x4224040920c18306,0x5902480d7252e4c4,0x206e5a0804002,0x80424c8a08002,0x10618303020694e,0x10376d815808081,0x10c180810205781,0x53032a1ac020c181,0x40380303020afde,0x319840810c04101,0x100000030000606,0x16800600300]) n96_cfg n96_l4 n96_len4 rfl (by decide +kernel)
def n96_d5_3 : List (List Nat) := [[w28,w87,w106,w135,w164,w166],[w28,w87,w106,w115,w135,w164],[w87,w106,w115,w135,w164],[w28,w42,w87,w135,w164],[w28,w87,w106,w135,w154,w164],[w28,w87,w106,w135,w164,w174],[w28,w54,w87,w106,w135,w164],[w28,w87,w106,w135,w164,w178],[w21,w28,w87,w106,w135,w164],[w87,w106,w135,w167],[w87,w97,w106,w135,w164],[w87,w97,w106,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_3 : LevelN true n96_T 5 n96_d5_3 :=
  levelStep_fast (nl := 191) (nx := n96_x4) (hintWords 128 9 [0x627e000047eb4000,0x402100000800200,0xc3060604081,0x20000350400c18,0xd00001020007100,0xc8031800801cba,0x2040c3020200365,0x40810ce7cc64102,0x408102020408104,0x8102040810204,0x101af569d00402f,0x6c04081860c0c101,0x6e35b4d020408102,0x1a0408102e1ab7e8,0x733408102046b971,0x4081750408d74]) n96_cfg n96_l4 n96_len4 rfl (by decide +kernel)
def n96_d5_4 : List (List Nat) := [[w42,w87,w106,w135,w154,w164],[w13,w42,w87,w106,w135,w164],[w42,w81,w87,w106,w135,w164],[w42,w87,w106,w135,w164,w174],[w3,w42,w87,w106,w135,w164],[w42,w54,w87,w106,w135,w164],[w42,w87,w135,w160,w164],[w35,w42,w87,w135,w164],[w42,w87,w106,w135,w164,w178],[w21,w42,w87,w106,w135,w164],[w81,w87,w106,w135,w154,w164],[w87,w106,w135,w154,w164,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_4 : LevelN true n96_T 5 n96_d5_4 :=
  levelStep_fast (nl := 191) (nx := n96_x4) (hintWords 256 8 [0x7166030201020306,0x1212000005760210,0x680446127267,0x2f04010269047877,0x117b027a40790277,0x4010404027c6a04,0x202020101027d6b,0x756c0202020d0203,0x107e020200001110,0x20210100000027f,0x404040202160101,0x404026d047c7802,0x8302068202810280,0x1c6e041c1c100284,0x48506030f130000,0x9040403]) n96_cfg n96_l4 n96_len4 rfl (by decide +kernel)
def n96_d5_5 : List (List Nat) := [[w3,w87,w106,w135,w154,w164],[w54,w87,w106,w135,w154,w164],[w33,w87,w106,w135,w164],[w87,w104,w106,w135,w154,w164],[w87,w106,w135,w154,w164,w175],[w4,w87,w106,w135,w154,w164],[w35,w87,w106,w135,w154,w164],[w87,w106,w135,w148,w164],[w87,w106,w112,w135,w164],[w87,w106,w135,w143,w164],[w13,w87,w106,w135,w164,w174],[w13,w54,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_5 : LevelN true n96_T 5 n96_d5_5 :=
  levelStep_fast (nl := 191) (nx := n96_x4) (hintWords 256 8 [0x688000803068786,0x489880409040303,0x701010100010300,0x76018a0104010200,0x3068d8c8b010701,0x20215158e020602,0x10190048f060301,0x291040604030606,0x169201060106038b,0x300030004930201,0x938f010201028985,0x906080800040804,0x506020001000000,0x194050101010000,0x9501060501010201,0x4000906010401,0x201020609000004,0x909040904979601,0xf09000009]) n96_cfg n96_l4 n96_len4 rfl (by decide +kernel)
def n96_d5_6 : List (List Nat) := [[w13,w87,w104,w106,w135,w164],[w13,w87,w106,w135,w164,w175],[w4,w13,w87,w106,w135,w164],[w13,w35,w87,w106,w135,w164],[w81,w87,w106,w128,w135,w164],[w87,w106,w128,w135,w164],[w43,w81,w87,w106,w135,w164],[w81,w87,w106,w135,w152,w164],[w54,w81,w87,w106,w135,w164],[w54,w81,w87,w106,w135],[w81,w87,w106,w135,w174],[w81,w87,w106,w135,w160,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_6 : LevelN true n96_T 5 n96_d5_6 :=
  levelStep_fast (nl := 191) (nx := n96_x4) (hintWords 256 8 [0x9604029402009800,0x39a000100120099,0x970400049b0006,0x160306020101009c,0x43049e089d020000,0x20001000000,0x103030101a09f01,0x104012c01060601,0xa10000680401,0x400040004040403,0x43a20004,0x20007700a30400,0x3060201a40404,0xa6a50001]) n96_cfg n96_l4 n96_len4 rfl (by decide +kernel)
def n96_d5_7 : List (List Nat) := [[w16,w81,w87,w106,w135,w164],[w81,w87,w104,w106,w135,w164],[w81,w87,w106,w135,w175],[w35,w81,w87,w106,w135,w164],[w35,w81,w87,w106,w135],[w21,w81,w87,w106,w135,w164],[w87,w106,w135,w160,w164,w174],[w16,w87,w106,w135,w164,w174],[w36,w87,w106,w135,w164],[w87,w106,w107,w135,w164],[w87,w107,w135,w164],[w87,w105,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_7 : LevelN true n96_T 5 n96_d5_7 :=
  levelStep_fast (nl := 191) (nx := n96_x4) (hintWords 256 8 [0xa90400a80002a700,0x2c00aa0603029f,0x42e0400ab02a002,0x2ead0404ac020204,0xae00010200040404,0x268020404020100,0x4b243b1b0af0243,0x4102a19d02040404,0xb300090300aaa678,0xb60102b5b4030600,0x40402010401b704,0x12f000603b902b8,0x103010601010100,0x104a47901040004,0x7a0001000401b9,0xba01210000020001,0x601030104010401,0x1000104010401,0x400210086007a,0x4010401bb012104,0x2000404040401,0x4002200870002,0x404040202020204,0x4040404020404]) n96_cfg n96_l4 n96_len4 rfl (by decide +kernel)
def n96_d5_8 : List (List Nat) := [[w87,w106,w136,w164],[w3,w54,w87,w106,w135],[w3,w87,w106,w135,w160,w164],[w3,w16,w87,w106,w135,w164],[w3,w35,w87,w106,w135],[w41,w54,w87,w106,w135,w164],[w54,w87,w106,w117,w135,w164],[w87,w106,w117,w135,w164],[w25,w54,w87,w106,w135,w164],[w54,w72,w87,w106,w135,w164],[w54,w87,w106,w135,w145,w164],[w11,w54,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_8 : LevelN true n96_T 5 n96_d5_8 :=
  levelStep_fast (nl := 191) (nx := n96_x4) (hintWords 256 8 [0x130006007b004700,0x606060604000400,0x404040404040404,0xa3bc00,0x100884abd000400,0xbe000100030602,0x2ba0200c100c0bf,0x4c404c3c2040306,0x40402020404042e,0xc3c07c4804044ac5,0x201c702c76bc601,0xa2040001007d01a2,0x301c801140101bd,0x20004012d010601,0x143cb014c09cac9,0xcdcc03030609cb02,0x90689ce]) n96_cfg n96_l4 n96_len4 rfl (by decide +kernel)
def n96_d5_9 : List (List Nat) := [[w54,w87,w106,w135,w160,w164],[w16,w54,w87,w106,w135,w164],[w54,w87,w104,w106,w135,w164],[w35,w54,w87,w106,w135,w164],[w21,w54,w87,w106,w135,w164],[w79,w87,w106,w135,w164],[w52,w87,w106,w135,w164],[w87,w104,w135,w160,w164],[w35,w87,w135,w160,w164],[w87,w106,w135,w157,w164],[w87,w94,w106,w135,w164],[w78,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_9 : LevelN true n96_T 5 n96_d5_9 :=
  levelStep_fast (nl := 191) (nx := n96_x4) (hintWords 256 8 [0x4d1d00101cf0102,0x5302d5d4d302d202,0x2c800012d020306,0xd7c902000201d6c6,0xcc030003092e0201,0x40306d8,0x200000200000301,0xd900040003000002,0xd0000004d0100,0x20101171700b400,0xcf00020203000101,0xb511110101da0404,0x15241502dddcdbbf,0x2010125020302db,0x1010101de040402,0x104010101010303,0x2c0a6dc010a1602,0x67e4f0401010101,0x27d1b6cf00df0024,0x401010104010427,0x201012424020402,0xa805060505020202,0x1000502000102d4,0xd30404e003060506,0x605e1020202,0x2020000010000,0xe2000400030007,0xd5000007020000]) n96_cfg n96_l4 n96_len4 rfl (by decide +kernel)
def n96_d5_10 : List (List Nat) := [[w87,w106,w135,w140,w164],[w16,w35,w87,w135,w164],[w87,w106,w127,w135,w164],[w29,w87,w106,w135,w164],[w21,w87,w104,w106,w135,w164],[w83,w87,w106,w135,w164],[w55,w87,w106,w135,w164],[w24,w87,w106,w164],[w87,w88,w106,w135,w164],[w82,w87,w106,w135,w164],[w35,w87,w98,w106,w135,w164],[w87,w98,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_10 : LevelN true n96_T 5 n96_d5_10 :=
  levelStep_fast (nl := 191) (nx := n96_x4) (hintWords 256 8 [0xc2a9d300e3000251,0xa04020201020102,0xe40202020a0a0104,0x53e50404010102e1,0x160a020203010301,0x2020202160ac3aa,0x40104c6ab998c,0x42c0306060302dd,0x1000000000100,0x3000600040400,0x8d020000002d0004,0x103020202d60000,0x1c030602e602,0x300060002000100,0x4000104000400,0x603000101020101,0xad04040404040306,0x4040404ad010100,0x1011c0606060604,0x1011c040404041c,0x10404040404041c,0x2902020404040104,0x302000102040429,0x404040100030606,0x2000100000004,0x4000400030006,0x1020400042a0002,0x4020201af010001,0xaeb0262601010101,0x302010100c9c5b1,0xc50402026f030606,0xe5de0200]) n96_cfg n96_l4 n96_len4 rfl (by decide +kernel)
def n96_d5_11 : List (List Nat) := [[w35,w71,w87,w106,w135,w164],[w71,w87,w106,w135,w164],[w35,w87,w106,w135,w142,w164],[w21,w35,w87,w106,w135,w164],[w84,w87,w106,w135,w164],[w56,w87,w106,w135,w164],[w37,w87,w106,w135,w164],[w87,w95,w106,w135,w164],[w77,w87,w106,w135,w164],[w87,w106,w113,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_11 : LevelN true n96_T 5 n96_d5_11 :=
  levelStep_fast (nl := 191) (nx := n96_x4) (hintWords 256 8 [0x20ae7020101002f,0x100000000b20104,0x606000002000004,0x200040003030000,0x2b000000580100,0x1020101030101d7,0x1603060201010202,0x800020001000000,0x5e040004000300,0x102040400040008,0x404000909030201,0x4040909645f0004,0x1010001e8000404,0x401040102010a01,0x60904010a018101,0x102ccb30f0f833d,0x403030404000201,0xe901000000000300,0x404000002020000,0x3000400030000,0xd800000006130084,0xea000100013e0613,0x2801010101012806,0x4040101020101e6,0x104010301]) n96_cfg n96_l4 n96_len4 rfl (by decide +kernel)
def n96_d5 : List (List Nat) := (((n96_d5_0 ++ (n96_d5_1 ++ n96_d5_2)) ++ (n96_d5_3 ++ (n96_d5_4 ++ n96_d5_5))) ++ ((n96_d5_6 ++ (n96_d5_7 ++ n96_d5_8)) ++ (n96_d5_9 ++ (n96_d5_10 ++ n96_d5_11))))
theorem n96_l5 : LevelN true n96_T 5 n96_d5 := (LevelN_append (LevelN_append (LevelN_append n96_l5_0 (LevelN_append n96_l5_1 n96_l5_2)) (LevelN_append n96_l5_3 (LevelN_append n96_l5_4 n96_l5_5))) (LevelN_append (LevelN_append n96_l5_6 (LevelN_append n96_l5_7 n96_l5_8)) (LevelN_append n96_l5_9 (LevelN_append n96_l5_10 n96_l5_11))))
def n96_x5 := toC16 n96_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len5 : 142 = n96_d5.length := by decide +kernel
def n96_d6_0 : List (List Nat) := [[w70,w87,w106,w135,w164],[w87,w106,w130,w135,w164],[w28,w87,w106,w135,w164],[w42,w87,w106,w135,w164],[w87,w106,w135,w154,w164],[w13,w87,w106,w135,w164],[w81,w87,w106,w135,w164],[w87,w106,w135,w164,w174],[w3,w87,w106,w135,w164],[w54,w87,w106,w135,w164],[w87,w106,w135,w160,w164],[w16,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l6_0 : LevelN true n96_T 6 n96_d6_0 :=
  levelStep_fast (nl := 142) (nx := n96_x5) (hintWords 256 8 [0x2000202022d0200,0x202020031060202,0x400040202000303,0x202000233023202,0x35000d00340002,0x202020202020236,0x23302380d370d02,0x502020202023901,0x13f3e3d3c053b3a,0x14102400102392d,0x4405430102014202,0x4706464506010303,0x44a040149480301,0x2004d054c054b01,0x64e03002c390102,0x4504f0003070600,0x3901020052510400,0x7005400025302,0x201020102560055,0x258075707010201,0x202020202022c02,0x202020302020206,0x5a02020402590402,0x25302020202025b,0x61605f5e115d5c11,0x202020202620202,0x6511641163020202,0x30303035c543a34,0x6766030303030306,0x303030603036968,0x6a06020606060206,0x30603036e6d6c6b,0x66f060603030303,0x303000606040604,0x206060070060200,0x4060600030603,0x5d003b00710604,0x7200030303060303,0x306030303037300,0x303030377767574,0x79780200040400,0x67b0300027a4f,0x3c002f7d7c030806,0x7e04080066005e00,0x807f087d7c040004,0x884830482048108,0xf5f553d35850404,0x404047e040f7267,0x87860f042f040404,0x40204040404040f,0x404048804040404,0x404040404030404,0x2e040004040406,0x404008a89040404,0x6040404008b0204,0x40303040404008c,0x680060003e000404,0x8d04040404001300,0x40404138f8e1304,0x404040404900404,0x4b94939202910404,0x697069603090295,0x563f362e7d7c0309,0x47d7c0973690961,0x9999809048d0404,0x9c0404099b04049a,0x303620201400102,0x6019d0603030306,0x988e867f9e060601,0x103010202030202,0xa00102019f020303,0x603030303020202,0x2060104060401a1,0x2a3020202a20202,0x202020302020202,0x410202a402040204,0x603030303020202,0x20202998f878003,0x202020203020202,0x60303030303a502]) n96_cfg n96_l5 n96_len5 rfl (by decide +kernel)
def n96_d6_1 : List (List Nat) := [[w87,w104,w106,w135,w164],[w87,w106,w135,w164,w175],[w4,w87,w106,w135,w164],[w35,w87,w106,w135,w164],[w87,w106,w135,w164,w178],[w21,w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l6_1 : LevelN true n96_T 6 n96_d6_1 :=
  levelStep_fast (nl := 142) (nx := n96_x5) (hintWords 256 8 [0x202a702a6020202,0x6b24020202420202,0x4049a0404812474,0x202020602020204,0x29f020230020203,0x204040402040202,0x10102a804042402,0x4820428756c2802,0x10401a904040404,0x401020102aa0404,0x3001040104040402,0x403040404040404,0x406040401040103,0xac040404040404ab,0x4020404ad040404,0x403040404060404,0x6d25020202020404,0x202040404042576,0x204040404040202,0xae4f010404040404,0x40401b1b04b01af,0x30a060106b20301,0x201430102020202,0x484830a776e0a63,0xa502a001029b9004,0x402040401020201,0x64574c37b304040a,0x404040403030303,0xb50404040404b404,0x404040403030303,0xb604040404040204,0x404040404040304,0x606060404040403,0x60206b8060606b7,0x4040402060606b9,0x365584d38030303,0x404850303030603,0xa80306030303039c,0x404040303b30404,0x403]) n96_cfg n96_l5 n96_len5 rfl (by decide +kernel)
def n96_d6 : List (List Nat) := (n96_d6_0 ++ n96_d6_1)
theorem n96_l6 : LevelN true n96_T 6 n96_d6 := (LevelN_append n96_l6_0 n96_l6_1)
def n96_x6 := toC16 n96_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len6 : 18 = n96_d6.length := by decide +kernel
def n96_d7_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l7_0 : LevelN true n96_T 7 n96_d7_0 :=
  levelStep_fast (nl := 18) (nx := n96_x6) (hintWords 64 10 [0xcf20f1c03beeb6c,0xefae780f7d83d74,0xf43f03]) n96_cfg n96_l6 n96_len6 rfl (by decide +kernel)
def n96_d7 : List (List Nat) := n96_d7_0
theorem n96_l7 : LevelN true n96_T 7 n96_d7 := n96_l7_0
def n96_x7 := toC16 n96_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len7 : 1 = n96_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_L : LowN true n96_R n96_T 8 :=
  lowSearch n96_B n96_l7 (by decide +kernel)

def n97_T : Nat := 0x7a807a807a807a8
def n97_R : List Nat := [0,1,2,3]
def n97_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_B : baseOK n97_T n97_R n97_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s0 : SliceProp true n97_R n97_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n97_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s1 : SliceProp true n97_R n97_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n97_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s2 : SliceProp true n97_R n97_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n97_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s3 : SliceProp true n97_R n97_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n97_B n2_B n2_L (by decide +kernel)
def n97_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false)]
theorem n97_Z_ok : ∀ s ∈ n97_Z, SliceProp true n97_R n97_T s := by
  simp only [n97_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n97_s0
  · exact n97_s1
  · exact n97_s2
  · exact n97_s3
def n97_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def n97_t : Tabs := (n97_C.map (mkCut true n97_Z),[],[],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_tp : TabsP true n97_R n97_T n97_t :=
  mkTabsP (cutsGood n97_Z_ok (by decide +kernel)) (by decide +kernel)
def n97_PM : List Nat := [8,32,0x80,0x100,0x200,0x400]
def n97_QM : List Nat := [1,2,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n97_C16 := toC16 n97_t.cuts
def n97_K16 := toC16 (n97_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_cfg : DagCfg true n97_R n97_T n97_E n97_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n97_PM n97_QM n97_C16 n97_K16 := mkDagCfg n97_B n97_tp (by decide +kernel)
def n97_d5_0 : List (List Nat) := [[w87,w106,w135,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_l5_0 : LevelN true n97_T 5 n97_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff002005555004]) n97_cfg (LevelN_nil true n97_T 4) rfl rfl (by decide +kernel)
def n97_d5 : List (List Nat) := n97_d5_0
theorem n97_l5 : LevelN true n97_T 5 n97_d5 := n97_l5_0
def n97_x5 := toC16 n97_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_len5 : 1 = n97_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_L : LowN true n97_R n97_T 6 :=
  lowSearch n97_B n97_l5 (by decide +kernel)

def n99_T : Nat := 0x77fa8f8077fa8f8
def n99_R : List Nat := [0,1,2,3,4]
def n99_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_B : baseOK n99_T n99_R n99_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_s0 : SliceProp true n99_R n99_T (0xaaaaaaaa,7,[1,2,3,4],false) :=
  mkSlice (w := 1) n99_B n73_B n73_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_s1 : SliceProp true n99_R n99_T (0xcccccccc,8,[0,2,3,4],false) :=
  mkSlice (w := 2) n99_B n96_B n96_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_s2 : SliceProp true n99_R n99_T (0xff00ff,6,[2,4,0,1],false) :=
  mkSlice (w := 0) n99_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_s3 : SliceProp true n99_R n99_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n99_B n97_B n97_L (by decide +kernel)
def n99_Z : List SliceD := [(0xaaaaaaaa,7,[1,2,3,4],false),(0xcccccccc,8,[0,2,3,4],false),(0xff00ff,6,[2,4,0,1],false),(0xff00ff00,6,[0,1,2,4],false)]
theorem n99_Z_ok : ∀ s ∈ n99_Z, SliceProp true n99_R n99_T s := by
  simp only [n99_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n99_s0
  · exact n99_s1
  · exact n99_s2
  · exact n99_s3
def n99_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)])]
def n99_t : Tabs := (n99_C.map (mkCut true n99_Z),[],[],[3,4,5,6,7,11,13,15,16,17,18,19,20,21,22,24,25,26],[0,1,2,8,9,10,12,14,23,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_tp : TabsP true n99_R n99_T n99_t :=
  mkTabsP (cutsGood n99_Z_ok (by decide +kernel)) (by decide +kernel)
def n99_PM : List Nat := [8,16,32,64,0x80,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000]
def n99_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x4000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n99_C16 := toC16 n99_t.cuts
def n99_K16 := toC16 (n99_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_cfg : DagCfg true n99_R n99_T n99_E n99_t 8 8 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n99_PM n99_QM n99_C16 n99_K16 := mkDagCfg n99_B n99_tp (by decide +kernel)
def n99_d8_0 : List (List Nat) := [[w87,w106,w135,w164,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_l8_0 : LevelN true n99_T 8 n99_d8_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2489248049249249,0x61fd6301a49301a]) n99_cfg (LevelN_nil true n99_T 7) rfl rfl (by decide +kernel)
def n99_d8 : List (List Nat) := n99_d8_0
theorem n99_l8 : LevelN true n99_T 8 n99_d8 := n99_l8_0
def n99_x8 := toC16 n99_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_len8 : 1 = n99_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_L : LowN true n99_R n99_T 9 :=
  lowSearch n99_B n99_l8 (by decide +kernel)

def n103_T : Nat := 0x505f7f6a7fea7fea
def n103_R : List Nat := [0,1,2,3,4,5]
def n103_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,32,48),(5,7,39)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_B : baseOK n103_T n103_R n103_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s0 : SliceProp true n103_R n103_T (0x5555555555555555,7,[2,1,3,4,5],false) :=
  mkSlice (w := 0) n103_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s1 : SliceProp true n103_R n103_T (0xaaaaaaaaaaaaaaaa,6,[2,5,3,4,1],true) :=
  mkSlice (w := 1) n103_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s2 : SliceProp true n103_R n103_T (0x3333333333333333,8,[2,3,0,4,5],false) :=
  mkSlice (w := 0) n103_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s3 : SliceProp true n103_R n103_T (0x303030303030303,5,[0,3,4,5],false) :=
  mkSlice (w := 0) n103_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s4 : SliceProp true n103_R n103_T (0x1111111111111111,5,[2,3,4,5],false) :=
  mkSlice (w := 0) n103_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s5 : SliceProp true n103_R n103_T (0x4444444444444444,5,[2,3,4,5],false) :=
  mkSlice (w := 2) n103_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s6 : SliceProp true n103_R n103_T (0x8888888888888888,5,[2,3,5,4],true) :=
  mkSlice (w := 3) n103_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s7 : SliceProp true n103_R n103_T (0x101010101010101,4,[3,4,5],false) :=
  mkSlice (w := 0) n103_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s8 : SliceProp true n103_R n103_T (0xa0a0a0a0a0a0a0a0,4,[1,5,4,3],true) :=
  mkSlice (w := 5) n103_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s9 : SliceProp true n103_R n103_T (0xaa55aa55aa55aa55,6,[1,2,4,5,0],false) :=
  mkEqSlice (src := 0) (dst := 3) n103_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s10 : SliceProp true n103_R n103_T (0x5555000055550000,6,[2,1,3,5],false) :=
  mkSlice (w := 16) n103_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s11 : SliceProp true n103_R n103_T (0xaaaa0000aaaa0000,5,[5,2,3,1],true) :=
  mkSlice (w := 17) n103_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s12 : SliceProp true n103_R n103_T (0x5555555500000000,6,[2,1,3,4],false) :=
  mkSlice (w := 32) n103_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s13 : SliceProp true n103_R n103_T (0xaaaaaaaa00000000,4,[2,4,3,1],true) :=
  mkSlice (w := 33) n103_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s14 : SliceProp true n103_R n103_T (0xc0c0c0c0c0c0c0c,5,[0,3,4,5],false) :=
  mkSlice (w := 2) n103_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s15 : SliceProp true n103_R n103_T (0x3030303030303030,5,[3,0,4,5],false) :=
  mkSlice (w := 4) n103_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s16 : SliceProp true n103_R n103_T (0x33003300330033,5,[0,4,5,2],false) :=
  mkSlice (w := 0) n103_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s17 : SliceProp true n103_R n103_T (0xcc00cc00cc00cc,6,[4,0,2,5],false) :=
  mkSlice (w := 2) n103_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s18 : SliceProp true n103_R n103_T (0xcc00cc00cc00cc00,4,[0,4,5,2],true) :=
  mkSlice (w := 10) n103_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s19 : SliceProp true n103_R n103_T (0xcccc0000cccc,6,[3,5,0,2],false) :=
  mkSlice (w := 2) n103_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s20 : SliceProp true n103_R n103_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n103_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s21 : SliceProp true n103_R n103_T (0x3333333300000000,7,[2,3,0,4],false) :=
  mkSlice (w := 32) n103_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s22 : SliceProp true n103_R n103_T (0xcccccccc00000000,7,[3,4,2,0],false) :=
  mkSlice (w := 34) n103_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s23 : SliceProp true n103_R n103_T (0xf00ff00ff00ff00f,7,[4,5,1,0,2],false) :=
  mkEqSlice (src := 2) (dst := 3) n103_B n89_B n89_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s24 : SliceProp true n103_R n103_T (0xf000f000f000f0,6,[1,4,0,5],false) :=
  mkSlice (w := 4) n103_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s25 : SliceProp true n103_R n103_T (0xf0f00f0ff0f00f0f,8,[3,1,5,0,2],false) :=
  mkEqSlice (src := 2) (dst := 4) n103_B n91_B n91_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s26 : SliceProp true n103_R n103_T (0xf0f00000f0f0,6,[3,5,0,1],false) :=
  mkSlice (w := 4) n103_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s27 : SliceProp true n103_R n103_T (0x303000003030000,4,[0,3,5],false) :=
  mkSlice (w := 16) n103_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s28 : SliceProp true n103_R n103_T (0xf0f00000f0f00000,7,[1,3,5,0],false) :=
  mkSlice (w := 20) n103_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s29 : SliceProp true n103_R n103_T (0xf0f0,5,[0,1,3],false) :=
  mkSlice (w := 4) n103_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s30 : SliceProp true n103_R n103_T (0x303030300000000,4,[0,3,4],false) :=
  mkSlice (w := 32) n103_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s31 : SliceProp true n103_R n103_T (0xf0f0f0f000000000,5,[3,1,4,0],false) :=
  mkSlice (w := 36) n103_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s32 : SliceProp true n103_R n103_T (0xff0000ffff0000ff,9,[2,1,3,5,0],false) :=
  mkEqSlice (src := 3) (dst := 4) n103_B n99_B n99_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s33 : SliceProp true n103_R n103_T (0xff000000ff,5,[0,1,2,5],false) :=
  mkSlice (w := 0) n103_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s34 : SliceProp true n103_R n103_T (0xff000000ff0000,6,[1,0,5,2],false) :=
  mkSlice (w := 16) n103_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s35 : SliceProp true n103_R n103_T (0xff000000ff000000,4,[0,5,1,2],true) :=
  mkSlice (w := 24) n103_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s36 : SliceProp true n103_R n103_T (0xff00ff00000000,6,[4,1,0,2],false) :=
  mkSlice (w := 32) n103_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s37 : SliceProp true n103_R n103_T (0xff00ff0000000000,4,[0,4,1,2],true) :=
  mkSlice (w := 40) n103_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s38 : SliceProp true n103_R n103_T (0xffff0000,6,[0,3,1,2],false) :=
  mkSlice (w := 16) n103_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s39 : SliceProp true n103_R n103_T (0xffff00000000,5,[3,0,1,2],false) :=
  mkSlice (w := 32) n103_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s40 : SliceProp true n103_R n103_T (0x3333000000000000,3,[0,3,2],true) :=
  mkSlice (w := 48) n103_B n29_B n29_L (by decide +kernel)
def n103_Z : List SliceD := [(0x5555555555555555,7,[2,1,3,4,5],false),(0xaaaaaaaaaaaaaaaa,6,[2,5,3,4,1],true),(0x3333333333333333,8,[2,3,0,4,5],false),(0x303030303030303,5,[0,3,4,5],false),(0x1111111111111111,5,[2,3,4,5],false),(0x4444444444444444,5,[2,3,4,5],false),(0x8888888888888888,5,[2,3,5,4],true),(0x101010101010101,4,[3,4,5],false),(0xa0a0a0a0a0a0a0a0,4,[1,5,4,3],true),(0xaa55aa55aa55aa55,6,[1,2,4,5,0],false),(0x5555000055550000,6,[2,1,3,5],false),(0xaaaa0000aaaa0000,5,[5,2,3,1],true),(0x5555555500000000,6,[2,1,3,4],false),(0xaaaaaaaa00000000,4,[2,4,3,1],true),(0xc0c0c0c0c0c0c0c,5,[0,3,4,5],false),(0x3030303030303030,5,[3,0,4,5],false),(0x33003300330033,5,[0,4,5,2],false),(0xcc00cc00cc00cc,6,[4,0,2,5],false),(0xcc00cc00cc00cc00,4,[0,4,5,2],true),(0xcccc0000cccc,6,[3,5,0,2],false),(0xcccc,5,[0,2,3],false),(0x3333333300000000,7,[2,3,0,4],false),(0xcccccccc00000000,7,[3,4,2,0],false),(0xf00ff00ff00ff00f,7,[4,5,1,0,2],false),(0xf000f000f000f0,6,[1,4,0,5],false),(0xf0f00f0ff0f00f0f,8,[3,1,5,0,2],false),(0xf0f00000f0f0,6,[3,5,0,1],false),(0x303000003030000,4,[0,3,5],false),(0xf0f00000f0f00000,7,[1,3,5,0],false),(0xf0f0,5,[0,1,3],false),(0x303030300000000,4,[0,3,4],false),(0xf0f0f0f000000000,5,[3,1,4,0],false),(0xff0000ffff0000ff,9,[2,1,3,5,0],false),(0xff000000ff,5,[0,1,2,5],false),(0xff000000ff0000,6,[1,0,5,2],false),(0xff000000ff000000,4,[0,5,1,2],true),(0xff00ff00000000,6,[4,1,0,2],false),(0xff00ff0000000000,4,[0,4,1,2],true),(0xffff0000,6,[0,3,1,2],false),(0xffff00000000,5,[3,0,1,2],false),(0x3333000000000000,3,[0,3,2],true)]
theorem n103_Z_ok : ∀ s ∈ n103_Z, SliceProp true n103_R n103_T s := by
  simp only [n103_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n103_s0
  · exact n103_s1
  · exact n103_s2
  · exact n103_s3
  · exact n103_s4
  · exact n103_s5
  · exact n103_s6
  · exact n103_s7
  · exact n103_s8
  · exact n103_s9
  · exact n103_s10
  · exact n103_s11
  · exact n103_s12
  · exact n103_s13
  · exact n103_s14
  · exact n103_s15
  · exact n103_s16
  · exact n103_s17
  · exact n103_s18
  · exact n103_s19
  · exact n103_s20
  · exact n103_s21
  · exact n103_s22
  · exact n103_s23
  · exact n103_s24
  · exact n103_s25
  · exact n103_s26
  · exact n103_s27
  · exact n103_s28
  · exact n103_s29
  · exact n103_s30
  · exact n103_s31
  · exact n103_s32
  · exact n103_s33
  · exact n103_s34
  · exact n103_s35
  · exact n103_s36
  · exact n103_s37
  · exact n103_s38
  · exact n103_s39
  · exact n103_s40
def n103_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(13,[]),(40,[]),(18,[]),(1,[]),(3,[]),(11,[]),(16,[]),(31,[]),(4,[]),(26,[]),(19,[]),(5,[]),(15,[]),(33,[]),(24,[]),(36,[]),(0,[]),(22,[]),(28,[]),(6,[]),(38,[]),(20,[]),(17,[]),(2,[]),(35,[]),(37,[]),(30,[]),(26,[(1,0,2)]),(12,[]),(28,[(1,1,3)]),(27,[]),(3,[(1,0,1)]),(29,[(1,0,2)]),(36,[(0,2,3)]),(29,[]),(26,[(3,0,2)]),(0,[(1,0,2)]),(23,[]),(4,[(0,2,3)]),(0,[(1,0,2),(0,3,4)]),(6,[(0,2,3)]),(5,[(0,2,3)]),(3,[(0,2,3)]),(15,[(0,2,3)]),(18,[(0,1,2)]),(28,[(3,1,3)]),(25,[]),(16,[(0,1,2)]),(3,[(1,0,1),(0,2,3)]),(24,[(0,1,3)]),(3,[(2,0,1)]),(36,[(3,2,3)]),(9,[]),(30,[(2,0,1)]),(19,[(3,2,3)]),(0,[(0,3,4)]),(2,[(1,1,2)]),(11,[(0,1,3)]),(36,[(0,1,3)]),(16,[(0,0,3)]),(7,[]),(20,[(1,0,2)]),(4,[(0,0,1)]),(36,[(0,1,3),(0,2,3)]),(21,[(1,1,2),(0,0,4)]),(33,[(0,1,2)]),(21,[(1,1,2)]),(19,[(1,0,2)]),(11,[(2,1,3)]),(22,[(1,0,3)]),(0,[(0,0,4)]),(14,[]),(31,[(1,0,3)]),(31,[(2,0,3)]),(26,[(1,0,2),(1,0,1)]),(26,[(1,0,1),(1,0,2)]),(21,[(1,1,2),(3,0,4)]),(39,[]),(33,[(0,2,3)]),(0,[(0,0,4),(0,3,4)]),(14,[(0,2,3)]),(34,[]),(24,[(0,2,3)]),(33,[(0,0,3)]),(26,[(1,0,2),(0,1,4)]),(0,[(0,3,4),(2,2,5)]),(6,[(2,2,3)]),(24,[(3,1,3)]),(12,[(0,0,1)]),(29,[(2,0,2)]),(19,[(3,0,2)]),(12,[(2,0,1)]),(36,[(3,1,3)]),(20,[(2,0,2)]),(10,[]),(32,[]),(26,[(0,1,2),(1,0,4)]),(19,[(0,1,2),(1,0,4)]),(26,[(0,1,2)]),(19,[(0,1,2)]),(21,[]),(26,[(1,0,1)]),(7,[(0,1,2)]),(19,[(0,1,3)]),(19,[(3,0,1)]),(26,[(3,0,1)]),(32,[(3,2,4)]),(36,[(1,0,2)]),(0,[(0,3,4),(3,2,5)])]
def n103_t : Tabs := (n103_C.map (mkCut true n103_Z),[],[[]],[1,3,5,6,7,8,9,10,11,12,13,14,17,19,21,22,23,24,25,26,27,28,29,30,33,35,37,38,40,41,42,43,44,45,46,48,49,50,51,52,54,60,62],[0,2,4,15,16,18,20,31,32,34,36,39,47,53,55,56,57,58,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_tp : TabsP true n103_R n103_T n103_t :=
  mkTabsP (cutsGood n103_Z_ok (by decide +kernel)) (by decide +kernel)
def n103_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x20000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x200000000,0x800000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x40000000000000,0x1000000000000000,0x4000000000000000]
def n103_QM : List Nat := [1,4,16,0x8000,0x10000,0x40000,0x100000,0x80000000,0x100000000,0x400000000,0x1000000000,0x8000000000,0x800000000000,0x20000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n103_C16 := toC16 n103_t.cuts
def n103_K16 := toC16 (n103_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_cfg : DagCfg true n103_R n103_T n103_E n103_t 110 110 2097151 43 21 2097152 0x40000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n103_PM n103_QM n103_C16 n103_K16 := mkDagCfg n103_B n103_tp (by decide +kernel)
def n103_d6_0 : List (List Nat) := [[w87,w106,w135,w174,w177,w179],[w23,w87,w106,w135,w164,w174,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_0 : LevelN true n103_T 6 n103_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 9 [0x495ab56a75b298b1,0x2d5ab55cb5ab56ad,0x9aad6cc5ab56ab]) n103_cfg (LevelN_nil true n103_T 5) rfl rfl (by decide +kernel)
def n103_d6 : List (List Nat) := n103_d6_0
theorem n103_l6 : LevelN true n103_T 6 n103_d6 := n103_l6_0
def n103_x6 := toC16 n103_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len6 : 2 = n103_d6.length := by decide +kernel
def n103_d7_0 : List (List Nat) := [[w87,w106,w135,w164,w168,w179,w184],[w48,w106,w135,w164,w174,w179,w184],[w87,w101,w133,w164,w174,w180,w184],[w87,w101,w133,w164,w180,w184],[w87,w106,w133,w135,w164,w174,w179,w184],[w87,w106,w135,w174,w177,w180,w184],[w23,w87,w106,w135,w164,w174,w180,w184],[w87,w106,w134,w135,w164,w174,w179],[w87,w106,w135,w164,w171,w174,w179],[w0,w87,w106,w135,w164,w180,w184],[w87,w106,w135,w164,w179,w183,w184],[w0,w87,w106,w135,w164,w174,w179,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_0 : LevelN true n103_T 7 n103_d7_0 :=
  levelStep_fast (nl := 2) (nx := n103_x6) (hintWords 128 9 [0x2434a00a7029c081,0x2448a812a04a54a4,0x2b58ad62b56ad5ab,0x21cb56a434040ab,0x1a5a044015a68702,0x30020409c0218316,0x2938040880204081,0x3102b008102c4e29,0x102700b20205201,0x1e000000086,0x3d74f40000a0c000,0x7e01f007434000,0x41010002100e803a,0xa002ba,0x3f00fc03f00fc03f,0x50a002800a01f80,0x50a142850a14285,0xa002850a14285,0xa161000a00285,0xf7871d3a786c005,0x1c3ee8e3a36707bc,0x2102040be5904081,0x3060c4839481022,0x5060c185060c1c9,0x6e92641c9320c183,0x274fbe685061e4c9,0x279f3e7d09ec98b1,0x2ba2ace1c8671f27,0x2ddcb64810270e51,0x8de2158856f95c9,0x24387162b58ac306,0x5402050cf38727d0,0x2752840810204081,0x17cf94a90205481,0x10269681aa040a1,0x202f80d40c04401,0x4081830424000,0x2043830608280,0x1c04040021008102,0xe04381440404086,0x202040810270102,0x104080810408129,0x1023809c58040ab,0x12c04081040412d,0x1020430e0220081,0x13e]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_1 : List (List Nat) := [[w0,w87,w106,w135,w164,w179,w184],[w87,w106,w135,w164,w173,w179],[w87,w106,w135,w164,w177,w179],[w8,w87,w106,w135,w164,w179,w181,w184],[w8,w87,w106,w135,w164,w179,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_1 : LevelN true n103_T 7 n103_d7_1 :=
  levelStep_fast (nl := 2) (nx := n103_x6) (hintWords 128 9 [0x204081024e04082,0x102c010e04ac12c,0x1c04200820218102,0x20510102ac0409c,0x21c087020470102,0x14e053815a05382,0x14e040a75a053a7,0x234e053814e05381,0x2d5ab56ad2cb53ad,0x272cb53ad56040ab,0x23c3516e15b51696,0x54c386a6156040ab,0x625b516e2a89d3ad,0x2d5aac0962c580d4,0x2ddcb67ab10215ab,0x4f109d6ad4e2194f,0x85aad688573f366,0x2d56b68ad5b456ad,0x2dccaf32d56b55ad,0x2d56ac42b5ab55ab,0x2b5a2158856215ad,0x2d10b734fccb67ab,0x1bc04b305b98408,0x2a049c0814e6af01,0xe02055ac58ac12a,0x15a04b1a5ac0102,0x2435b40814890d27,0x2046921ab63875b,0xc196ad]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7 : List (List Nat) := (n103_d7_0 ++ n103_d7_1)
theorem n103_l7 : LevelN true n103_T 7 n103_d7 := (LevelN_append n103_l7_0 n103_l7_1)
def n103_x7 := toC16 n103_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len7 : 17 = n103_d7.length := by decide +kernel
def n103_d8_0 : List (List Nat) := [[w87,w106,w135,w164,w174,w180,w184],[w87,w106,w135,w164,w169,w180,w184],[w76,w106,w135,w164,w174,w180,w184],[w48,w87,w106,w135,w164,w168,w180,w184],[w87,w106,w135,w164,w168,w180,w184],[w2,w87,w106,w135,w164,w180,w184],[w48,w106,w135,w164,w174,w180,w184],[w3,w48,w106,w135,w164,w180,w184],[w48,w87,w106,w135,w164,w179,w184],[w87,w101,w135,w164,w174,w180,w184],[w32,w87,w135,w164,w174,w180,w184],[w87,w106,w133,w135,w164,w174,w180,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_0 : LevelN true n103_T 8 n103_d8_0 :=
  levelStep_fast (nl := 17) (nx := n103_x7) (hintWords 128 9 [0x780000c004,0x8002030e10204,0x100040040010204,0x30650180003c480,0x308002000a0c183,0x30204483120c48c,0x800280000c007,0x1e003000c34004,0x30c0c304120c001,0x408003040604087,0x802100100210006,0x50c180812018200,0x912000000000180,0x8004800024180,0x12004801210009,0x31e0c0001e14009,0xc00141830a0c185,0x50614185180c280,0xa0c0050a0c283,0x51a002001a00280,0x506002800a00280,0x1a360cd03320cc85,0xc643001c6418f,0x160020d080058d0e,0x200080f193464e9c,0x40003a00810000,0x2000800201e3c007,0xf400000f4001000,0x2018000201880620,0x403100c403100c,0x201a0000d0000020,0x912010004001000,0xf1e3c79c0c18e09,0x1c00880210018006,0x3081021e0c7031d,0x300102000a10283,0x608182071e10784,0xa102043610d04,0x40810004003c204,0x50a142850a0078f,0x140050a14285,0x1b0204d860c18300,0x240814203061431b,0x91e10203080c784,0x60818204120c203,0x5063c2843411284,0x3280c194060c783,0x30a301850630185,0x30a141850614185,0x506341850a98283,0x534152050c146a6,0x1a061819908101a4,0x60c1818e320cd03,0x310684032c68703,0x400b831a0db9216,0x506100050610004,0x408007840614200,0x802100060810006,0xc0043604200,0x8001800800000,0xa140010004004,0x30a0c1830614180,0x300141810214185,0x2002800a00280,0x6060409a0618186,0x400100060c0409b,0x40010204003c200,0x400002000800384,0x2002000800504,0x144051000003d001,0x2028802000010a20,0x40010140205014,0x2008340000800200,0xf08000804001000,0xf02047860c18304,0x600040010010004,0x331e3c7860c040ef,0x331a246a466cc489,0x3412904861210204,0x912cd9846610889,0x40c1038f083da84,0x33663d9b608d0206,0x3318cc63318cc7b3,0x24669198c663198c,0x2448cd23348cc333,0x1d483c78f1e90306,0x1b02204015c19206,0xa36acdab16045ab,0x11cc8d81dc6c701,0x1b0239b8a022850e,0x1b36044012020d81,0x8026d5815205596,0x13ae37816420508,0x1700408a14280b7,0xa56ad58a5604d81,0xa56294ab52ad4ab,0x856a558102ad5a9,0x156ac42b10ac42b,0x164dc50a6e21581,0x121830646d009b,0x91e000001e00009,0x70e003801224389,0x1400240090024009,0xa243890e24a14,0x93ce84b97214039,0xf001d0897625c9c,0x50034071e014000,0x7400f1c143c680,0x9123c00f010c78f,0xf0e3c39c74e8389,0x211600fba3e005ba,0x4338580087620016,0x1418000033ce8e3a,0x3280c194060c794,0x1406501850050005,0x1e00a03280ca03,0x180c78c1850000,0xc003000c2850014,0x500001801e00600,0x4501106800a00a00,0x4418301801e00780,0xb280c7831e0e283,0x2c50a003e50a00,0x448b1a2140020a14,0xf0000f45,0x1e002000000004,0x280c0001200000,0x500000a00070,0xc34000000c007,0x60000100f8006,0x6003c0040000200,0x6e4011004200300]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_1 : List (List Nat) := [[w87,w106,w133,w135,w164,w180,w184],[w87,w106,w134,w135,w164,w174,w180,w184],[w87,w106,w135,w164,w171,w174,w180,w184],[w87,w106,w135,w164,w174,w179,w180,w184],[w87,w106,w135,w164,w174,w179,w184],[w1,w87,w106,w135,w164,w174,w184],[w87,w106,w132,w135,w164,w180,w184],[w3,w87,w101,w135,w164,w180,w184],[w3,w32,w87,w135,w164,w180,w184],[w87,w106,w135,w164,w173,w180,w184],[w86,w87,w106,w135,w164,w179],[w87,w106,w135,w150,w164,w180,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_1 : LevelN true n103_T 8 n103_d8_1 :=
  levelStep_fast (nl := 17) (nx := n103_x7) (hintWords 128 9 [0x8002800014005,0x400002000010009,0x1b0018006003c00f,0x500140050a01100,0x500038850a14285,0x50a142850a14285,0x508100050a14285,0x50a340050a3c005,0xa147000a14300,0x51e0029b0014288,0x500140050014005,0xf1e3c79c0c18e00,0x90024f863818d9c,0xf1e3e38f1e81000,0xf1f0c7be0624189,0x3921c0819016405,0x80af828f0f241f3,0xe11d04040014200,0xd0a342800038306,0x1f3f3a38f0004080,0x1cea40e10102084e,0x20409a0205090,0x928840000204001,0x7c50081280c081,0x1021e9810284001,0x610040830204d03,0x10c043000004301,0x10c100800210080,0x60c3830638040f6,0x602180090024306,0xb04181443818301,0xe06e47092838189,0x80c18e4488a4329,0x1c1c1830e007000e,0x61c0c3830e1871c,0x200387061c38706,0x60c10300ee08304,0x602541062a0808e,0x69c083022c4030e,0x60c040860c18081,0x1c0275c015205486,0xe02e0d0e203b781,0x380205c011c38701,0x2938a61c60240081,0xb026d4a934a4746,0x43891948e16a4d81,0x1a1ca48010318829,0x1c360440137c871a,0x103d480e3870708,0xe1c387382068e10,0x11c3881a024008e,0x1621d808e03ebcf8,0x620048082004401,0x57ae183010218306,0x60c183060c18306,0x60c043010c18306,0x6035c0d72018306,0x6b018306021809e,0x102043060218086,0x57b07abd8ae78f01,0x570c043013f5eb99,0x583266c57020480b,0x1010183010c04f86,0x102683100d60081,0x602200860240099,0x508142850a14285,0x512142850a10289,0x94824f891e24789,0x50a142850a6c4b4,0x50a142850a14285,0x50a142850a14285,0xf0a142850a14285,0x50c142851a14205,0x50a202850a38285,0x50a1428f0a14d85,0xf0a142850a14285,0x241e3c78f483c7a4,0x9122449f3e91a1b,0x512144891224485,0xf12242891224689,0x916244893e24489,0x912584891220489,0x91e244891224489,0x912243891224489,0x918244891224489,0x912244891224489,0xf481c4891224489,0x3d1e3d22448f5207,0x7481c7871e907a4,0x2eb491dd9483c38f,0x90a0c603180c283,0xc180c68c0a0c60c,0x33e306032830185,0xc062060c062c60c,0x91224483180cb0c,0x3180c603060c183,0xf182460c123018c,0xc123c60c180c609,0x3063c6091824609,0x241e907db4892da4,0x5b063c18f063c1db,0x106044aebd6eedc,0x906044890224089,0x402240840224081,0x902040810224089,0x3060c19606241a3,0x9180c2811804283,0x3a60c081120c483,0x11a042a3214c1a3,0x1214cc992c36985,0x190640c89120e981,0x19200c0812068b03,0x100238086321808e,0x102c402010e04401,0x10209c81920040fb,0x63709cb274e9dc27,0x10709fdb84e8dc27,0x274e9f2384e59c27,0x104ee13b84f8d3a7,0x2a469f2384e59c27,0x2a4ea93aa4e59527,0x64c68f1905459396,0x990816c9931e3,0x8000000a00004,0x408002000e10204,0xf0a000800200200,0x8002842814000,0x140a502940a30204,0xa00a010214a05,0xa002890010004,0x400040050014005,0x608100090810007,0x20042000c10200,0x60c183040020084,0x602048061e04087,6]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_2 : List (List Nat) := [[w6,w87,w106,w135,w164,w179,w184],[w87,w106,w135,w153,w164,w180,w184],[w87,w106,w135,w164,w177,w180,w184],[w87,w106,w134,w135,w164,w179],[w87,w106,w135,w164,w170,w180,w184],[w87,w106,w135,w164,w172,w180,w184],[w9,w87,w106,w135,w164,w179],[w87,w106,w135,w164,w180,w181,w184],[w87,w106,w135,w164,w179,w181,w184],[w87,w106,w135,w164,w179,w182,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_2 : LevelN true n103_T 8 n103_d8_2 :=
  levelStep_fast (nl := 17) (nx := n103_x7) (hintWords 128 9 [0x2b64c8dab64c8dab,0xe56c958b562d59b,0x2b142872b102040e,0x8105882b563870a,0x51a2ad91a20215ab,0xe346872b10215ab,0x1010211901c2850e,0x5156295ab5629590,0x2ba22958aa2ae8ab,0x810395d156ae8ab,0x2b56215885638408,0xe1c3870e10ad588,0x4b0285323421908,0x400000050000200,0x8002000810200,0x508000801004004,0x400142140a00008,0x52814a051810200,0x500500810a50294,0x500144800800200,0x2002800a00280,0x40801e840800384,0x802100060810006,0x60c182001204200,0x102203080204406,0x810142830614306,0x9103c783e60c785,0x193398208120c203,0x506202881020466,0x3900c1c8060c403,0x30a301850630185,0x30a141850614185,0x506341850a20283,0x510144051014688,0xf327c1990a14188,0xe10201880620403,0x310204030c20303,0x7c119840d061c408,0x2ba3455881020408,0x810ad5b81021c2b,0x68142b432cfd592b,0xa2cad59656acb2b,0x2ba2ac52b14ad5e5,0x10574452b15455d1,0x85620b2bf82158a,0x2b10ac42b102958a,0x68142b40814ac508,0x5000010004,0x40010004001c204,0x2100040018204,0x1428500001450001,0x400100050850a14,0x10250a142850604,0x400140003200394,0xa00180061a00200,0x400100070800080,0x1021c3060c18484,0x400242040018219,0x608004010800801,0x8002060c0408b,0xe102000000780,0x400102040010004,0xf28100010040080,0x42850a142850000,0x1428302040010005,0x1a001ca010250a14,0xd00100040014000,0x4000400f0018006,0x60c242040010007,0xc10d01021c306,0x400400840018204,0x602048060800481,0x16204081020e0806,0x10d5a8b1020434e9,0x16204080e2040810,0x23d5a9196d3a4b0e,0x161c58b0e1c4080e,0xe21a4716d3ab4a3,0x32d438716d25b48e,0xe2c3870ed5a870e,0x14000040008710,0x408002000810000,0x408002000808006,0x208002010058201,0x140450114280000a,0x8002820408102,0x1c080810430104,0xa00002001800a,0x20050d0010004,0x8003840c08106,0x605b00811dac204,0x412082000800584,0x1608043020204582,0x208004840210016,0xa022808a1405481,0x38043858e02e008e,0x162ce008e1c04701,0x2522811602e0081,0xb040948252085a9,0xb022c08b0408582,0xe042c0811608582,0xa14381021c3850a,0x1142840a1404401,0xe1c381021c28501,0x1d023bf7d1c07c01,0x60c09c0b045b601,0x870044012c58b01,0xa140858b0458090,0x2043870e1c3850a,0xe1ce0178043870e,0xb14088100408b10,0x2043810e042c582,0x21608702043810e,0x2160810b043810b,0x2043870e1c2870e,0x81c28108043870e,0xe1c3850a040850a,0xe1c3870e1c38702,0xe045880e1c08702,0x81c08702203810e,0x5880e0420110]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8 : List (List Nat) := (n103_d8_0 ++ (n103_d8_1 ++ n103_d8_2))
theorem n103_l8 : LevelN true n103_T 8 n103_d8 := (LevelN_append n103_l8_0 (LevelN_append n103_l8_1 n103_l8_2))
def n103_x8 := toC16 n103_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len8 : 34 = n103_d8.length := by decide +kernel
def n103_d9_0 : List (List Nat) := [[w76,w87,w106,w135,w164,w180,w184],[w48,w87,w106,w135,w164,w180,w184],[w81,w87,w106,w135,w164,w180,w184],[w87,w106,w135,w164,w174,w180,w184],[w3,w87,w106,w135,w164,w180,w184],[w54,w87,w106,w135,w164,w180,w184],[w85,w87,w106,w135,w164,w180,w184],[w57,w87,w106,w135,w164,w180,w184],[w86,w87,w106,w135,w164,w180,w184],[w58,w87,w106,w135,w164,w180,w184],[w87,w101,w135,w164,w180,w184],[w32,w87,w135,w164,w180,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l9_0 : LevelN true n103_T 9 n103_d9_0 :=
  levelStep_fast (nl := 34) (nx := n103_x8) (hintWords 256 8 [0x50b0511050a0a09,0xf0513110518050b,0xb050f0f11056f11,0x11050b0a1105151f,0x905161b1005101b,0x50a090a110a0509,0x90f110970110911,0x511091b090a091f,0x50c051305050513,0x50c050c050c050c,0x50a050a050a050c,0xf1f0a0a050a050a,0x1f1d0a230f1b0f0a,0x18040a0a04131f0a,0x110518050b040b05,0xf730472710f0411,0x62f0415060b040f,0x1b1004101b16040b,0x411050414040516,0x1174040f0a110a0a,0x411040604060475,0x130505051305041b,0x1405140514051405,0xa050a0514051405,0xa050a050a050605,0x230f1b0f0a06060a,0xf0913060a06760a,0x90b090b090f0911,0xf0a090a0f0f0917,0x150e0b090f0f070f,0x100f0f090b0e0f09,0x9090909100f0f09,0x90f110f0f090f09,0x90e0911090f070f,0xc090c0f09100910,0x90c090c090c090f,0xf0f070c090c090c,0xf0f0f0e0f0f0e07,0x70f070e070e070f,0x1410100e10100e0f,0x40f047011041404,0xf0411110f110f74,0x11040604060f0f04,0x140f147739041004,0x418141417140f78,0x614390b1418040b,0xf0f0f1410144614,0xf73040a047a790f,0x100f7b0f06061e0a,0x5206060f1111110f,0x15040b06100f100f,0x1004167c0b041506,0x10067e7d16041010,0x911090f0f097f06,0xf110918090b090b,0x6e111180110a090a,0xb11110915110b09,0x1611100910101109,0x90f110909090909,0x110f11110f097511,0x91009110911090f,0x9820c090c810911,0x90c090c090c090c,0x3d0f0f0f0f0c090c,0xf0f100f3d0f3d0f,0x5f100f100f5f0f2e,0x6e0f045f2e10101d,0xb04120b0f140f04,0xa0f0f0418170f14,0x40f0f070f0f0a04,0x40b060f0415060b,0x14100f0f04100f0f,0x7040f040f041404,0x4060f110f0f040f,0xf07041004100406,0x140714070f140714,0x1407140714061407,0xe06060e070f0f07,0xe0606070f0f0f0f,0xe06100e0f070f07,0x90b09110b091006,0x60b090b090b090b,0x60b090a060b090a,0xb0b060f060b0960,0x16060b0910060b09,0x609060909090909,0x90b110606090609,0x9060906090b060b,0x90c090b0c090c0a,0x90c090c090c090c,0x6060e0e0a0a0e0c,0x6060e0a4e4e0a0e,0x60b0e160e4e0e0e,0xb04150b0416060e,0xb040b140b040b14,0xb040a0b0b040a0b,0xb060f0e0b045f0e,0x4e0b04104e0b040b,0xa040a0414041416,0x40b060411040e04,0x44e04110b11060b,0x140e0b140b140a0b,0x140b1406140e140b,0x60e0e0a0a0e144e,0x60e0a4e4e0a0e06,0xb0e160e4e0e0e06,0x910100916060e06,0x916090b090b0911,0x923110a090a1111,0x90f10110983110f,0x110b11110916110b,0x1109090909091611,0x1109100911091109,0x1110091011101109,0x9160c090c230911,0x90c090c090c090c,0x16102323100c090c,0x1016101016161616,0x1610101010161016,0x1616161010841616,0x40b141604101004,0x40a16160416140b,0x41d160f0423160a,0x416060b040f1016,0x4141111110b0616,0x410041104110414,0x1111040604060411,0x1423161011101004,0x1614161410161416,0x1014101416140614,0x1616060616102323,0x1016060610161010,0x610061616101010,0xa0a131818181816,0x13130a0f81770f13,0x131213231212230a,0x1313130a0f18180f,0xa0f23121223180a,0x130a0a0a130a0a0f,0x130a130a230a6523,0x650a230f120f0a0f,0x120b120b13230a23,0xb0f0b170b131213,0x13160b160b0b0b0b,0xb0f82780f130a0a,0xf161212160b1313,0x160b0a0a0b0a0f0a,0xf0b0f130b0a230a,0x160b16120b160f12,19]) n103_cfg n103_l8 n103_len8 rfl (by decide +kernel)
def n103_d9_1 : List (List Nat) := [[w87,w106,w131,w135,w164,w180,w184],[w6,w87,w106,w135,w164,w180,w184],[w87,w106,w134,w135,w164,w180,w184],[w87,w106,w135,w162,w164,w180,w184],[w87,w106,w135,w163,w164,w180,w184],[w9,w87,w106,w135,w164,w180,w184],[w87,w106,w135,w164,w179,w180,w184],[w87,w106,w135,w164,w179,w184],[w1,w87,w106,w135,w164,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l9_1 : LevelN true n103_T 9 n103_d9_1 :=
  levelStep_fast (nl := 34) (nx := n103_x8) (hintWords 256 8 [0x850f0f0505484805,0x50a0a050f05110f,0xe1f1f0e070f0f07,0xb050f0510101010,0x5050f050b051705,0x4805480548050f05,0xf05480548054805,0x150e0b050a0a070f,0x100f0f050b0e0f05,0x50f0a0a100f0f05,0x50e050a050a070f,0x70e070e070a050a,0x100e10100e0f070f,0xf73050f0f110510,0x50b050b0518050f,0x50a0a0a0f0f050f,0x50b0a2f050f0f0b,0x50f0f10050f0f16,0xf050a0a05054848,0x230a1f1f0a0f0f0f,0x505050f05231010,0x54805480548050f,0xa0f054805480548,0xa050a052626260a,0xa0f0f0a0a050a05,0xa10860a0f0f0f0f,0x110505484805131f,0x805160511088708,0x1f0a0f3d7b0f0508,0x1605160808160a1f,0x16050b0516050b05,0x516051605056523,0x548054805480548,0xf05101005480548,0xb050f0816058808,0xa080b0816051608,0x50805080508050a,0xa081005100a0808,0x1008080f0a0f1f0a,0x1f0a080889160a0a,0xa0a0a070b0b0716,0x7110b8a0b0b070a,0xb0b0e070f0f070b,0xb0a07104e4e100e,0x70b070b070b0b07,0x7070707070b070b,0x70b074e070e070b,0x70b070a0b0a0b0b,0xa0e0b0b0e070a0a,0xb0e0f0b070a4e4e,0x4e0b07104e0b070b,0xb0e0b070b0f0e10,0xe4e0b0e0f074e07,0xf0f07161607104e,0x110f8b0f0f070f0f,0x160e070f0f070f07,0xf07101010100e16,0xb070f070f0f070f,0x70707070b071607,0x100710070e071607,0xa070f0f0a0f0f07,0xe0f0f0e070f0f07,0x70f0f070f0f0f0f,0xf0b0e0f07160e0b,0xf0f0e070e07100f,0x10100e0f0f0f0710,0x101010111010100e,0x100b101610101016,0xf0a0f161010100b,0xb1010101010100a,0xf0f0b1016101010,0xf0f23161616160f,0x1616160f10100f23,0xf23161010101016,0x160f10100f16160f,0xf10101010161616,0x100f160f160f0f0f,0xf100f100f0f100f,0x1610100f0f10100f,0xb10101010108c10,0xe0a0a0a0a0b0b0b,0xb8d0b0b0e0e5f7d,0xb150b0b0e0b0e11,0x5f4e4e16160b0e15,0xe0b0b0b0b0a0b16,0xb0b0b0b0e0e0b0b,0xe0b0e180b0b0b12,0xb0b0e0b0b0b0b0b,0xa0a0e0b0b4e4e0b,0xe0a0b0a0b0b0e0e,0xe0a0b0a0b0b0e0b,0xe0a0a4e4e0a0a0b,0xe0b0e0f0e600e0b,0xe0b0e100e150e0b,0xb0b0e16100e124e,0xb0e100b4e160b4e,0x120b0b1d13160b4e,0x101d7e10760a0a1d,0x101084160b1d8e0b,0x120b0a0b65121612,0xb120b0b0b120b10,0xb12100b12160b65,0xb0a0a0b0a860a10,0x8f0b0a12100a8916,0x8c10101210100b10,0x1613161316131316,0x1023162316161616,0x165f121316101613,0x7f10132323131216,0x131316101016105f,0x1012161013162316,0x1013231016101016,0x1010101016101016]) n103_cfg n103_l8 n103_len8 rfl (by decide +kernel)
def n103_d9 : List (List Nat) := (n103_d9_0 ++ n103_d9_1)
theorem n103_l9 : LevelN true n103_T 9 n103_d9 := (LevelN_append n103_l9_0 n103_l9_1)
def n103_x9 := toC16 n103_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len9 : 21 = n103_d9.length := by decide +kernel
def n103_d10_0 : List (List Nat) := [[w87,w106,w135,w164,w180,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l10_0 : LevelN true n103_T 10 n103_d10_0 :=
  levelStep_fast (nl := 21) (nx := n103_x9) (hintWords 256 8 [0x6f13136e18121218,0x7513137473727170,0x1313781877121276,0x1318121812187912,0x137a121212121213,0x137c13131313137b,0x127e6013137d1312,0x8213121381807f12]) n103_cfg n103_l9 n103_len9 rfl (by decide +kernel)
def n103_d10 : List (List Nat) := n103_d10_0
theorem n103_l10 : LevelN true n103_T 10 n103_d10 := n103_l10_0
def n103_x10 := toC16 n103_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len10 : 1 = n103_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_L : LowN true n103_R n103_T 11 :=
  lowSearch n103_B n103_l10 (by decide +kernel)


def raw : Nat := 5791487741211082730
def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [0]⟩, ⟨.and, [13, 2]⟩, ⟨.not, [12]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n103_T) (V := 13) (p0 := 8) (p1 := 56) (p2 := 60) (p3 := 61)
    (by decide +kernel) (by decide +kernel) n103_B n103_L h hlt

end PEqualNP.Outside.V_meta_127842__k13

theorem PEqualNP.Outside.V_meta_127842__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5791487741211082730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5791487741211082730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127842__k13.upper, PEqualNP.Outside.V_meta_127842__k13.lower⟩
