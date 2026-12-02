import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127282__k13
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
def w0:=0xf0f0f0f0f0f0f0f0
def w1:=0xffff0000ffff0000
def w2:=0xaaaaaaaaaaaaaaaa
def w3:=0xcccccccccccccccc
def w4:=0xff00ff00ff00ff00
def w5:=0xffffffff00000000
def w6:=0xeeaaeeaaeeaaeeaa
def w7:=0xcc00cc00cc00cc00
def w8:=0xffffffffffff0000
def w9:=0xffffaaaaffffaaaa
def w10:=0x5500550055005500
def w11:=0xcccc0000cccc
def w12:=0x8888888888888888
def w13:=0xfffff0f0fffff0f0
def w14:=0x5050505050505050
def w15:=0xff000000ff0000
def w16:=0x5555000055550000
def w17:=0xffff00000000
def w18:=0xffccffccffccffcc
def w19:=0xccccc0c0ccccc0c0
def w20:=0x5555505055555050
def w21:=0xa0a0a0a0a0a0a0a0
def w22:=0xeeaa0000eeaa
def w23:=0xcccc8888cccc8888
def w24:=0xffffff00ffffff00
def w25:=0x4444444444444444
def w26:=0xaaaa0000aaaa
def w27:=0xfafafafafafafafa
def w28:=0xffaaffaaffaaffaa
def w29:=0xafafafafafaf0000
def w30:=0xf0f00000f0f0000
def w31:=0xeeaa0000eeaa0000
def w32:=0xf0f00000f0f0
def w33:=0xa0a0a0a0a0a0a0a
def w34:=0xcccc0000cccc0000
def w35:=0xf5f5f0f0f5f5f0f0
def w36:=0xffff5050ffff5050
def w37:=0xfcf0fcf0fcf0fcf0
def w38:=0xfefafefafefafefa
def w39:=0xffffa0a0ffffa0a0
def w40:=0xe0a0e0a0e0a0e0a
def w41:=0xafafaaaaafafaaaa
def w42:=0xf0f0a0a0f0f0a0a
def w43:=0x8888cccc8888cccc
def w44:=0xa0a0f0f0a0a0f0f0
def w45:=0xaaffaaaaaaffaaaa
def w46:=0x55000000550000
def w47:=0x88888c8c88888c8c
def w48:=0xffffeeaaffffeeaa
def w49:=0xc0c0c0c0c0c0c0c0
def w50:=0xffffcc00ffffcc00
def w51:=0xaaaa0000aaaa0000
def w52:=0xff55ff00ff55ff00
def w53:=0xff00aa00ff00aa
def w54:=0x4400440044004400
def w55:=0xfefaf0f0fefaf0f0
def w56:=0x444400004444
def w57:=0xffaa0000ffaa
def w58:=0xc0c0c0c0c0c0c0c
def w59:=0x2222222222222222
def w60:=0xafafafaf00000000
def w61:=0xfff0fff0fff0fff0
def w62:=0xffff8888ffff8888
def w63:=0x4444404044444040
def w64:=0x5555555500000000
def w65:=0x8c8c8c8c8c8c8c8c
def w66:=0xaaaaaaaa00000000
def w67:=0xffaa0000ffaa0000
def w68:=0xffffafafffff0000
def w69:=0xffffffaaffffffaa
def w70:=0x88cc88cc88cc88cc
def w71:=0xf0f0f0f00000000
def w72:=0x1155000011550000
def w73:=0x7700770077007700
def w74:=0xcccc8080cccc8080
def w75:=0xf0f0f0f000000000
def w76:=0x5555550055555500
def w77:=0x5555aaaa5555aaaa
def w78:=0xddddccccddddcccc
def w79:=0xeeeeeeeeeeeeeeee
def w80:=0xf0f00000f0f00000
def w81:=0xfcfcfcfcfcfcfcfc
def w82:=0xff00ffaaff00ffaa
def w83:=0x7777000077770000
def w84:=0x7777707077777070
def w85:=0x8c8c88888c8c8888
def w86:=0xaa88ffccaa88ffcc
def w87:=0xaaaaafaf00000000
def w88:=0xaaaaeeeeaaaaeeee
def w89:=0xcc88cc88cc88cc88
def w90:=0xffff5555ffff0000
def w91:=0xffffaaaaffff0000
def w92:=0xfffffafafffffafa
def w93:=0xc0c00000c0c
def w94:=0x5555440055554400
def w95:=0x5e5a5e5a5e5a5e5a
def w96:=0xaa00aa00aa00aa00
def w97:=0xafaf0000afaf0000
def w98:=0xce0ace0ace0ace0a
def w99:=0xf5f5f5f500000000
def w100:=0xff00fff0ff00fff0
def w101:=0xffff0a0affff0a0a
def w102:=0xffffffff55555050
def w103:=0xcc00cc00cc00cc
def w104:=0x33ff000033ff0000
def w105:=0xcccc4444cccc4444
def w106:=0xcccccccc00000000
def w107:=0xf0f05050f0f05050
def w108:=0xf500f500f500f500
def w109:=0xff005500ff005500
def w110:=0xff88ffccff88ffcc
def w111:=0xfff00000fff00000
def w112:=0xff000000ff00
def w113:=0xfff00000fff0
def w114:=0x22aa22aa22aa22aa
def w115:=0xaaaaaeaeaaaaaeae
def w116:=0xafafa0a0afafa0a0
def w117:=0xeaeaeaeaeaeaeaea
def w118:=0xffffaa00ffffaa00
def w119:=0x2a2a2a2a2a2a2a2a
def w120:=0x5550555055505550
def w121:=0x5f5f00005f5f0000
def w122:=0xaaaa0a0aaaaa0a0a
def w123:=0xaaaaa0a0aaaaa0a0
def w124:=0xbbffaaaabbffaaaa
def w125:=0xc8c8c8c8c8c8c8c8
def w126:=0xcccc4040cccc4040
def w127:=0xeeaae0a0eeaae0a0
def w128:=0xf0a0f0f0f0a0f0f0
def w129:=0xf5f5f5f5f5f50000
def w130:=0xff50ff50ff50ff50
def w131:=0xffa0ffa0ffa0ffa0
def w132:=0xffff30f0ffff30f0
def w133:=0xffffc0c0ffffc0c0
def w134:=0xfffff0f0ffff0000
def w135:=0xfffff5f5ffff0000
def w136:=0x888800008888
def w137:=0x30f030f030f030f0
def w138:=0x33ff22aa33ff22aa
def w139:=0x33ff30f033ff30f0
def w140:=0x4e0a4e0a4e0a4e0a
def w141:=0x5050f0f05050f0f0
def w142:=0x5555404055554040
def w143:=0x5f005f005f005f00
def w144:=0x8c8c8c8c8c8c0000
def w145:=0xa2a2a2a2a2a2a2a2
def w146:=0xaa00aaaaaa00aaaa
def w147:=0xaaaa0000aaaaaaaa
def w148:=0xaaaaffffaaaaaaaa
def w149:=0xaf8caf8caf8caf8c
def w150:=0xc4c4c4c4c4c4c4c4
def w151:=0xccc8c0c0ccc8c0c0
def w152:=0xcccc0c0ccccc0c0c
def w153:=0xcccc8888cccc0000
def w154:=0xdd55cc00dd55cc00
def w155:=0xeeeeaaaaeeeeaaaa
def w156:=0xfafaf0f0fafaf0f0
def w157:=0xfcfcf0f0fcfcf0f0
def w158:=0xff44ff44ff44ff44
def w159:=0xff550000ff550000
def w160:=0xffa00000ffa00000
def w161:=0xffff0f0fffff0000
def w162:=0xffffffff0e0a0e0a
def w163:=0xfcfc0000fcfc
def w164:=0x55aaaa0055aaaa
def w165:=0xaa000000aa0000
def w166:=0xaa00aa00aa00aa
def w167:=0xdd00cc00dd00cc
def w168:=0xc0c08080c0c0808
def w169:=0xf0f0c000f0f0c00
def w170:=0xf0fffff00000000
def w171:=0x4040444440404444
def w172:=0x50f0505050f05050
def w173:=0x55005500ff00ff00
def w174:=0x5555ffff00000000
def w175:=0x55dd00cc55dd00cc
def w176:=0x5a5a5a5a5a5a5a5a
def w177:=0xaaaaa2a2aaaaa2a2
def w178:=0xaaaaffff00000000
def w179:=0xaeaeaeaeaeaeaeae
def w180:=0xafafaeaaafafaeaa
def w181:=0xc0c0c4c4c0c0c4c4
def w182:=0xc0c0ccccc0c0cccc
def w183:=0xcc00eeaacc00eeaa
def w184:=0xcc88cccccc88cccc
def w185:=0xccccc8c8ccccc8c8
def w186:=0xcf0fcc00cf0fcc00
def w187:=0xe0a0eeaae0a0eeaa
def w188:=0xefafeeaaefafeeaa
def w189:=0xf000f0f0f000f0f0
def w190:=0xf0f0a0a0f0f0a0a0
def w191:=0xf0f0ffff00000000
def w192:=0xf1f5f1f5f1f50000
def w193:=0xf3fff0f0f3fff0f0
def w194:=0xf5f50000f5f50000
def w195:=0xf5f5a0a0f5f5a0a0
def w196:=0xfcfcf8f8fcfcf8f8
def w197:=0xff00ffccff00ffcc
def w198:=0xff88ff88ff88ff88
def w199:=0xff8cff8cff8cff8c
def w200:=0xffaaff00ffaaff00
def w201:=0xffff000000000000
def w202:=0xffff4444ffff4444
def w203:=0xfffffcf0fffffcf0
def w204:=0xaa000000aa
def w205:=0xe0a00000e0a
def w206:=0x4c4c00004c4c
def w207:=0x505000005050
def w208:=0xc0c00000c0c0
def w209:=0xce0a0000ce0a
def w210:=0xfafa0000fafa
def w211:=0xfefa0000fefa
def w212:=0xff440000ff44
def w213:=0x5f0000005f0000
def w214:=0xf0000000f00000
def w215:=0xff005000ff0050
def w216:=0xff00a000ff00a0
def w217:=0xc0ccccc0c0ccccc
def w218:=0xf00ff000f00ff00
def w219:=0xf0f0e0a0f0f0e0a
def w220:=0xf0f0f0f0f0f0000
def w221:=0x1155105011551050
def w222:=0x1155aaaa1155aaaa
def w223:=0x1155eeaa1155eeaa
def w224:=0x22222222aaaaaaaa
def w225:=0x22222e2a22222e2a
def w226:=0x22226e2a22226e2a
def w227:=0x23af22aa23af22aa
def w228:=0x3030303030303030
def w229:=0x3333ffff00000000
def w230:=0x3f3f2a2a3f3f2a2a
def w231:=0x4444000044440000
def w232:=0x4c4c4c4c4c4c4c4c
def w233:=0x50ff505050ff5050
def w234:=0x5155505051555050
def w235:=0x5450505054505050
def w236:=0x5454505054545050
def w237:=0x5500ff005500ff00
def w238:=0x5555545055555450
def w239:=0x5f5f50505f5f5050
def w240:=0x88888888cccccccc
def w241:=0x888888cc888888cc
def w242:=0xa0a0aaaaa0a0aaaa
def w243:=0xa0f0a0f0a0f0a0f0
def w244:=0xa0ffa0a0a0ffa0a0
def w245:=0xa5a5a5a5a5a50000
def w246:=0xaaaaaa00aaaaaa00
def w247:=0xaaaafafaaaaafafa
def w248:=0xaeaaaeaaaeaaaeaa
def w249:=0xb0b0b0b0b0b0b0b0
def w250:=0xbbbb0000bbbb0000
def w251:=0xbbff8888bbff8888
def w252:=0xcc888080cc888080
def w253:=0xcc88c080cc88c080
def w254:=0xcccc0000cccccccc
def w255:=0xcccc8c8ccccc0000
def w256:=0xccccc0c0cccc0000
def w257:=0xccccc0c4ccccc0c4
def w258:=0xccddccccccddcccc
def w259:=0xd0d0d0d0d0d0d0d0
def w260:=0xeca0eca0eca0eca0
def w261:=0xececa0a0ececa0a0
def w262:=0xeeaaa0a0eeaaa0a0
def w263:=0xeeaaaaaaeeaaaaaa
def w264:=0xeeaacc00eeaacc00
def w265:=0xf0f0fafaf0f0fafa
def w266:=0xf0f0fcfcf0f0fcfc
def w267:=0xf0f0fefaf0f0fefa
def w268:=0xf0f5f0f0f0f5f0f0
def w269:=0xf1f5f0f0f1f5f0f0
def w270:=0xf5f0f5f0f5f0f5f0
def w271:=0xfafaf0f0fafafafa
def w272:=0xff880000ff880000
def w273:=0xffcc0f0cffcc0f0c
def w274:=0xffcc5544ffcc5544
def w275:=0xffccff00ffccff00
def w276:=0xffccff0cffccff0c
def w277:=0xffccff44ffccff44
def w278:=0xffccffeeffccffee
def w279:=0xffccfffcffccfffc
def w280:=0xfff0ff00fff0ff00
def w281:=0xffff0c0cffff0c0c
def w282:=0xffff0e0affff0e0a
def w283:=0xffff2222ffff2222
def w284:=0xffff5500ffff5500
def w285:=0xffffa0f0ffffa0f0
def w286:=0xffffa2a2ffffa2a2
def w287:=0xffffafaf00000000
def w288:=0xffffccccffff0000
def w289:=0xffffffff0a0a0a0a
def w290:=0xffffffff77777070
def w291:=0xffffffffffff5050
def w292:=0xcc000000cc
def w293:=0xf0000000f0
def w294:=0xa0a00000a0a
def w295:=0x44440000cccc
def w296:=0x555000005550
def w297:=0x555500000000
def w298:=0x88880000cccc
def w299:=0x8c8c00008c8c
def w300:=0xa0a00000a0a0
def w301:=0xaa000000aa00
def w302:=0xaaaaaaaaaaaa
def w303:=0xaeae0000aeae
def w304:=0xc0c00000cccc
def w305:=0xc4c40000c4c4
def w306:=0xcccc00000000
def w307:=0xcccccccccccc
def w308:=0xff500000ff50
def w309:=0xff880000ff88
def w310:=0xffa00000ffa0
def w311:=0x55ffaa0055ffaa
def w312:=0x77000000770000
def w313:=0x8800cc008800cc
def w314:=0xaf000000af0000
def w315:=0xcc000000cc0000
def w316:=0xf000f000f000f0
def w317:=0xfc00fc00fc00fc
def w318:=0xff004400ff0044
def w319:=0xff008800ff0088
def w320:=0x404040404040404
def w321:=0x505000005050000
def w322:=0x808080808080808
def w323:=0xa080f0c0a080f0c
def w324:=0xa0a0a0aaaaaaaaa
def w325:=0xa0aaaaa0a0aaaaa
def w326:=0xa0affff0a0a0a0a
def w327:=0xc0c0c0ccccccccc
def w328:=0xccc0c0c0ccc0c0c
def w329:=0xe0affff0e0a0e0a
def w330:=0xf005f000f005f00
def w331:=0xf080f0c0f080f0c
def w332:=0xf0f08080f0f0808
def w333:=0xf0f5a5a0f0f5a5a
def w334:=0xf0ff0f00f0ff0f0
def w335:=0xfcc0f0c0fcc0f0c
def w336:=0x222266222222eeaa
def w337:=0x2222aaaa2222aaaa
def w338:=0x31f530f031f530f0
def w339:=0x3322332233223322
def w340:=0x3333000033330000
def w341:=0x3333220033332200
def w342:=0x33ff33ff00000000
def w343:=0x404040404040cccc
def w344:=0x44004400eeaaeeaa
def w345:=0x44444444cccccccc
def w346:=0x4444cccc4444cccc
def w347:=0x44cc444444cc4444
def w348:=0x5050545450505454
def w349:=0x50505e5a50505e5a
def w350:=0x50f050f050f050f0
def w351:=0x55005f0055005f00
def w352:=0x5500ff0055005500
def w353:=0x5500ffff00000000
def w354:=0x5550000055500000
def w355:=0x5555444455550000
def w356:=0x5555505055550000
def w357:=0x555555aa555555aa
def w358:=0x55cc554455cc5544
def w359:=0x5f5f0a0a5f5f0a0a
def w360:=0x5f5f4e0a5f5f4e0a
def w361:=0x5f5f5a5a5f5f5a5a
def w362:=0x5f5f5f005f5f5f00
def w363:=0x7377707073777070
def w364:=0x7777222277772222
def w365:=0x7777440077774400
def w366:=0x7777662277776622
def w367:=0x7777747077777470
def w368:=0x7777770077777700
def w369:=0x888c888c888c888c
def w370:=0x88ff888888ff8888
def w371:=0x8f8f88888f8f8888
def w372:=0x99dd888899dd8888
def w373:=0xa080f0c0a080f0c0
def w374:=0xa080ffcca080ffcc
def w375:=0xa0a0a0a0aaaaaaaa
def w376:=0xa1a5a1a5a1a50000
def w377:=0xaa55aaaaaa55aaaa
def w378:=0xaaa0fff0aaa0fff0
def w379:=0xaaaa00aaaaaa00aa
def w380:=0xaaaa2222aaaa2222
def w381:=0xaaaa8888aaaa8888
def w382:=0xaaaafffaaaaafffa
def w383:=0xaaaf0000aaaf0000
def w384:=0xaaff0000aaff0000
def w385:=0xaaffaaff00000000
def w386:=0xababafaf00000000
def w387:=0xabafafaf00000000
def w388:=0xafafaf00afafaf00
def w389:=0xafafafafaaaaaaaa
def w390:=0xb1f5a0a0b1f5a0a0
def w391:=0xb1f5b1f5b1f50000
def w392:=0xbb00bb00bb00bb00
def w393:=0xbbbbbfbf00000000
def w394:=0xc0c0c0c0cccccccc
def w395:=0xc4c4c0c0c4c4c0c0
def w396:=0xcc00cccccc00cccc
def w397:=0xcc00ff00cc00ff00
def w398:=0xcc00ffff00000000
def w399:=0xcc888888cc880000
def w400:=0xcc888888cc888888
def w401:=0xccc8ccc8ccc8ccc8
def w402:=0xcccc000ccccc000c
def w403:=0xcccc0044cccc0044
def w404:=0xcccc00c0cccc00c0
def w405:=0xcccc4444cccc0000
def w406:=0xcccc8800cccc8800
def w407:=0xccccc4c4ccccc4c4
def w408:=0xcccccc00cccccc00
def w409:=0xcccccc0ccccccc0c
def w410:=0xcccccc44cccccc44
def w411:=0xccccffeeccccffee
def w412:=0xcececececececece
def w413:=0xcf0f0000cf0f0000
def w414:=0xcf0fce0acf0fce0a
def w415:=0xcf0fcf0f00000000
def w416:=0xcf0fcf0fcf0f0000
def w417:=0xd5d58080d5d58080
def w418:=0xd5d5c0c0d5d5c0c0
def w419:=0xd5d5d5d5d5d50000
def w420:=0xdcdc5050dcdc5050
def w421:=0xdcdcdcdcdcdcdcdc
def w422:=0xdd00dd00dd00dd00
def w423:=0xdd55dc50dd55dc50
def w424:=0xdd55dd5500000000
def w425:=0xdd55dd55dd550000
def w426:=0xdd88ccccdd88cccc
def w427:=0xdddd5555cccc0000
def w428:=0xdddd8888dddd8888
def w429:=0xddddddccddddddcc
def w430:=0xddddeeeeddddeeee
def w431:=0xdfdfccccdfdfcccc
def w432:=0xe0e0e0e0e0e0e0e0
def w433:=0xeeaa4400eeaa4400
def w434:=0xeeaaaaaaeeaa0000
def w435:=0xeeaaeeaacc00cc00
def w436:=0xeeeeaaaacccc0000
def w437:=0xeeeeeaeaeeeeeaea
def w438:=0xeeeeeeeeaaaaaaaa
def w439:=0xefafafafeeaa0000
def w440:=0xefefafafcccc0000
def w441:=0xf000f000f000f000
def w442:=0xf050f050f050f050
def w443:=0xf0f0a0a0ffffaaaa
def w444:=0xf0f0f000f0f0f000
def w445:=0xf0f0f050f0f0f050
def w446:=0xf0f0f4f4f0f0f4f4
def w447:=0xf0f0f5f500000000
def w448:=0xf1f5a0a0f1f5a0a0
def w449:=0xf1f5f1f500000000
def w450:=0xf2f2f2f2f2f2f2f2
def w451:=0xf2f2f2f2fafafafa
def w452:=0xf3f30000f3f30000
def w453:=0xf4f4f4f4f4f4f4f4
def w454:=0xf5a0f0f0f5a0f0f0
def w455:=0xf5f05500f5f05500
def w456:=0xf5f5fafaf5f5fafa
def w457:=0xf7f7f0f0f7f7f0f0
def w458:=0xf8f8f8f8f8f8f8f8
def w459:=0xfafaaaaafafaaaaa
def w460:=0xfafaf2f2fafaf2f2
def w461:=0xfafafafaaaaaaaaa
def w462:=0xfcf0cc00fcf0cc00
def w463:=0xfcfcccccfcfccccc
def w464:=0xfefa5050fefa5050
def w465:=0xff05ff00ff05ff00
def w466:=0xff440000ff440000
def w467:=0xff500000ff500000
def w468:=0xff55aa00ff55aa00
def w469:=0xff5fff00ff5fff00
def w470:=0xff77ff00ff77ff00
def w471:=0xffafff00ffafff00
def w472:=0xffbbff00ffbbff00
def w473:=0xffdcffdcffdcffdc
def w474:=0xffddccccffddcccc
def w475:=0xffddffccffddffcc
def w476:=0xfff05050fff05050
def w477:=0xfff0aaa0fff0aaa0
def w478:=0xfff5f0f0fff5f0f0
def w479:=0xfffaaaaafffaaaaa
def w480:=0xffff00aaffff00aa
def w481:=0xffff2222ffffaaaa
def w482:=0xffff22aaffff22aa
def w483:=0xffff2a2affff2a2a
def w484:=0xffff33ffffff0000
def w485:=0xffff5550ffff5550
def w486:=0xffffa0a0ffffaaaa
def w487:=0xffffaaaa00000000
def w488:=0xffffaaaaaaaaaaaa
def w489:=0xffffaaffffff0000
def w490:=0xffffafaf55550000
def w491:=0xffffafafffffaaaa
def w492:=0xffffc8c8ffffc8c8
def w493:=0xffffccccffffcccc
def w494:=0xffffce0affffce0a
def w495:=0xffffcf0fffff0000
def w496:=0xffffdd55ffff0000
def w497:=0xffffeaeaffffeaea
def w498:=0xfffffcfcfffffcfc
def w499:=0xfffffefafffffefa
def w500:=0xffffff50ffffff50
def w501:=0xffffff88ffffff88
def w502:=0xffffffa0ffffffa0
def w503:=0xffffffff44444040
def w504:=0xffffffff4e0a4e0a
def w505:=0xffffffff55554040
def w506:=0xffffffff5e5a5e5a
def w507:=0xffffffffcccc4040
def w508:=0xffffffffffff30f0

def s0_T : Nat := 1880844493789993498
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16]
def s0_QM : List Nat := [1,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w2,w249],[w117,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w228,w2,w0],[w25,w2,w0],[w2,w49,w0],[w2,w79,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [531]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64]
def s1_QM : List Nat := [1,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_1:=[[w2,w49]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2:=[[w58,w2,w3],[w228,w2,w0],[w2,w49],[w2,w49,w3],[w2,w49,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 2 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 5 = s1_d_2.length := rfl
def s1_d_3:=[[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 5) (nx := s1_x_2) (decHints s1_P 5 [0x10243]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 542692035921446792
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,128,256,512,1024]
def s2_QM : List Nat := [1,2,4,16,32,64,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x4e0]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2:=[[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 4485090715960753726
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32]
def s4_QM : List Nat := [1,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1:=[[w3,w450],[w412,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2:=[[w33,w3,w0],[w59,w3,w0],[w3,w79,w0],[w3,w0,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [1]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3:=[[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [786]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 274160810678158286
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,64,128,256,512]
def s5_QM : List Nat := [1,16,32,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x5e0]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 4534631067787607790
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s6_QM : List Nat := [1,16,256,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x4e0]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 2170205185142300190
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16]
def s7_QM : List Nat := [1,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_1:=[[w79,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2:=[[w59,w3,w0],[w25,w2,w0],[w2,w79,w0],[w3,w79,w0],[w79,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 2 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3:=[[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [0x10432]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 139050760241283566
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64,128,256]
def s8_QM : List Nat := [1,16,512,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x8e0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 16928163402653428460
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,64,128,512,2048,8192,16384,32768]
def s9_QM : List Nat := [1,2,16,256,1024,4096]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 3327647950551526958
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32]
def s10_QM : List Nat := [1,16,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_2:=[[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 170576438676554334
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(71777214294589695,4,[1,0,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,64,512]
def s11_QM : List Nat := [1,32,128,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s11_d_3:=[[w317,w2,w0,w81],[w33,w2,w81,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4:=[[w33,w2,w3,w0,w4],[w2,w3,w0,w27,w4],[w2,w0,w81,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 9 [0x542400323]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 15 [0x4e06001e125321e0,481]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 287671815721845758
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,256,512]
def s12_QM : List Nat := [1,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x8e0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 12948046500200494
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32]
def s13_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 3386195639074172670
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s14_B s10_B s10_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s14_QM : List Nat := [1,256,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_3:=[[w2,w3,w441,w0],[w3,w79,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 4 [0x1203]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 946670921800958
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,6,[2,0,4,3],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (12297829382473034410,5,[4,3,2,1],true) := mkSlice (w := 1) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (281470681808895,5,[1,2,0,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (723401728380766730,3,[4,3,1],true) := mkSlice (w := 1) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (56294136361779,3,[2,0,3],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (280375465148160,3,[1,2,0],false) := mkSlice (w := 8) s15_B s10_B s10_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,6,[2,0,4,3],false),(6148914691236517205,5,[1,2,3,4],false),(12297829382473034410,5,[4,3,2,1],true),(1085102592571150095,5,[0,1,3,4],false),(71777214294589695,5,[0,1,2,4],false),(281470681808895,5,[1,2,0,3],false),(1229782938247303441,4,[2,3,4],false),(361700864190383365,4,[1,3,4],false),(23925738098196565,4,[1,2,4],false),(14355442858917939,4,[0,2,4],false),(4222189076152335,4,[0,1,4],false),(723401728380766730,3,[4,3,1],true),(56294136361779,3,[2,0,3],false),(280375465148160,3,[1,2,0],false)]
set_option maxHeartbeats 0 in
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(5,[]),(0,[]),(1,[]),(6,[]),(2,[]),(7,[]),(4,[]),(9,[]),(10,[]),(5,[(1,0,1)]),(11,[]),(0,[(1,0,2)]),(8,[]),(13,[]),(0,[(1,1,2)]),(12,[]),(8,[(1,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,14,16,17],[0,8,9,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,1024,2048,4096,16384,65536,131072]
def s15_QM : List Nat := [1,256,512,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 18 18 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,0,4,3,2,5,6,9,8,7,10,18,19,11,12,20],[21,13,14,15,16,17,22]]
def s15_d_4:=[[w163,w2,w81,w4,w13],[w163,w0,w81,w4,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 2 = s15_d_4.length := rfl
def s15_d_5:=[[w163,w2,w0,w81,w4,w1],[w2,w0,w81,w4,w1,w498],[w2,w81,w4,w1,w13],[w0,w81,w4,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 2) (nx := s15_x_4) (decHints s15_P 31 [0x40ba226a9b0b1b41,0xa2b66aab62211884,0x222b2b1b]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 4 = s15_d_5.length := rfl
def s15_d_6:=[[w26,w3,w0,w4,w1],[w2,w3,w0,w4,w1,w13],[w2,w3,w0,w4,w1,w24],[w2,w0,w81,w4,w1],[w3,w0,w4,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 4) (nx := s15_x_5) (decHints s15_P 139 [0x61e04e26220309e3,0x114b13b53537e01e,0x9790101e173b43b4,0x4849887535300117,0xe191e09007171978,0x25b6262626262121,0xe14b1182e141166,0xb27878a0b1ba8778,0x1e06b27b268b25b8,0x1e51e06b67b65252,0x3003e51e0]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 5 = s15_d_6.length := rfl
def s15_d_7:=[[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 5) (nx := s15_x_6) (decHints s15_P 40 [0x3bb50535313511e4,0x4401e41445b4100b,0x94b0011b191710]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 7957419012188434030
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64]
def s16_QM : List Nat := [1,16,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 7 5 3 8 4681 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3]]
def s16_d_1:=[[w145,w3],[w2,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 2 = s16_d_1.length := rfl
def s16_d_2:=[[w33,w2,w3],[w58,w2,w3],[w21,w2,w3],[w2,w49,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 2 [1]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 4 = s16_d_2.length := rfl
def s16_d_3:=[[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 4) (nx := s16_x_2) (decHints s16_P 4 [0x1302]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 2232130624925867770
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s17_B s7_B s7_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096]
def s17_QM : List Nat := [1,4,256,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2]]
def s17_d_5:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 6 [0x2e26e1be0]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 4539134736135503614
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s18_QM : List Nat := [1,256,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 12 4 16 18764998447377 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x5e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 1152376138517843966
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s19_QM : List Nat := [1,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0xae0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 552262331160725418
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,128,256,512,1024]
def s20_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x5e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 3182967604875373612
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32]
def s21_QM : List Nat := [1,2,16,64,128]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 31 3 5 32 1057 32767 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2,3]]
def s21_d_1:=[[w3,w432],[w421,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_1 : LevelN true s21_T 1 s21_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 0) rfl rfl (by decide +kernel)
def s21_x_1 := toC16 s21_d_1
theorem s21_n_1 : 2 = s21_d_1.length := rfl
def s21_d_2:=[[w59,w3,w0],[w14,w3,w0],[w21,w3,w0],[w3,w79,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 2) (nx := s21_x_1) (decHints s21_P 2 [1]) s21_cfg s21_l_1 s21_n_1 rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 4 = s21_d_2.length := rfl
def s21_d_3:=[[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 4) (nx := s21_x_2) (decHints s21_P 4 [0x1203]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 201539158568338124
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,64,128,512]
def s22_QM : List Nat := [1,2,16,32,256,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0xae0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 3237011625050123500
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s16_B s16_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s23_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x5e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 1925881177268951738
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,128,512,2048,4096]
def s24_QM : List Nat := [1,4,64,256,1024,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x5e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 12163282290579646668
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s25_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 3093457196460944110
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s26_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 9404222468949967490
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,128]
def s27_QM : List Nat := [1,4,8,16,32,64]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 63 2 6 64 65 4095 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3]]
def s27_d_1:=[[w33,w12],[w59,w21]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_1 : LevelN true s27_T 1 s27_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 0) rfl rfl (by decide +kernel)
def s27_x_1 := toC16 s27_d_1
theorem s27_n_1 : 2 = s27_d_1.length := rfl
def s27_d_2:=[[w33,w2,w3],[w59,w2,w0],[w12,w2,w0],[w21,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 2) (nx := s27_x_1) (decHints s27_P 4 [0x1010]) s27_cfg s27_l_1 s27_n_1 rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 4 = s27_d_2.length := rfl
def s27_d_3:=[[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 4) (nx := s27_x_2) (decHints s27_P 4 [786]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 12166660041840568536
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (71777214294589695,3,[1,2,0],false) := mkSlice (w := 0) s28_B s3_B s3_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(17361641481138401520,4,[3,1,0],true),(71777214294589695,3,[1,2,0],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(3,1,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,4,6,7,11,13,15],[0,1,2,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,16,64,128,2048,8192,32768]
def s28_QM : List Nat := [1,2,4,32,256,512,1024,4096,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s28_d_3:=[[w339,w2,w0,w4],[w2,w3,w442,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 2 = s28_d_3.length := rfl
def s28_d_4:=[[w166,w2,w3,w0,w4],[w59,w2,w0,w4],[w2,w3,w0,w4,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 2) (nx := s28_x_3) (decHints s28_P 8 [0x40330051]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 3 = s28_d_4.length := rfl
def s28_d_5:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 3) (nx := s28_x_4) (decHints s28_P 14 [0x15e024621e1051e0,62]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 7997952027319496446
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s29_B s16_B s16_L (by decide +kernel)
def s29_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true),(18374966859414961920,4,[0,1,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,14],[0,8,12,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,16384]
def s29_QM : List Nat := [1,256,4096,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 2 2 15 12 4 16 18764998447377 281474976710655 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s29_d_3:=[[w12,w79,w0,w4],[w2,w249,w3,w4],[w2,w392,w3,w0],[w2,w3,w259,w4],[w2,w3,w422,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 5 = s29_d_3.length := rfl
def s29_d_4:=[[w59,w2,w3,w0,w4],[w25,w2,w3,w0,w4],[w12,w2,w3,w0,w4],[w2,w3,w79,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 5) (nx := s29_x_3) (decHints s29_P 10 [0x2241306150]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 4 = s29_d_4.length := rfl
def s29_d_5:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 4) (nx := s29_x_4) (decHints s29_P 14 [0x1e11e01e11e03254,992]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 35940483909791662
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (14757395258967641292,6,[4,3,2,0],true) := mkSlice (w := 2) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (6148914691236517205,5,[1,4,2,3],false) := mkSlice (w := 0) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (1229782938247303441,4,[4,2,3],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (57421771435671756,4,[2,0,4],true) := mkSlice (w := 2) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (67555025218437360,4,[0,4,1],false) := mkSlice (w := 4) s30_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (4919131752989213764,3,[3,2,4],true) := mkSlice (w := 2) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (3472328296227680304,3,[0,4,3],false) := mkSlice (w := 4) s30_B s10_B s10_L (by decide +kernel)
def s30_Z : List SliceD := [(14757395258967641292,6,[4,3,2,0],true),(71777214294589695,6,[0,4,1,2],false),(6148914691236517205,5,[1,4,2,3],false),(1085102592571150095,5,[0,1,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(1229782938247303441,4,[4,2,3],false),(361700864190383365,4,[1,3,4],false),(217020518514230019,4,[0,3,4],false),(13889313184910721216,4,[0,3,4],false),(57421771435671756,4,[2,0,4],true),(67555025218437360,4,[0,4,1],false),(4919131752989213764,3,[3,2,4],true),(3472328296227680304,3,[0,4,3],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(3,[]),(4,[]),(1,[]),(0,[]),(6,[]),(7,[]),(10,[]),(8,[]),(9,[]),(1,[(1,0,1)]),(1,[(3,0,1)]),(11,[]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(12,[]),(6,[(1,0,1)]),(1,[(0,0,1)]),(1,[(1,0,1),(0,0,1)]),(6,[(1,0,2)]),(7,[(1,0,2)]),(0,[(1,3,0),(3,1,4)]),(1,[(3,0,1),(3,4,2)]),(0,[(3,3,0),(3,4,2)]),(1,[(2,0,1),(3,0,1)]),(1,[(2,0,1),(3,4,3)]),(8,[(3,1,2)]),(10,[(0,0,2)]),(10,[(0,1,2)]),(1,[(2,0,1),(3,4,2)]),(5,[(1,0,1)]),(1,[(3,0,1),(3,4,3)]),(6,[(2,0,1)]),(6,[(2,0,2)]),(5,[(1,0,2)]),(1,[(0,0,1),(1,0,1),(3,4,5)]),(6,[(1,1,2)]),(8,[(1,1,2)]),(0,[(2,0,1),(2,0,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,7,8,10,13,15,16,19,21,22],[0,6,12,23,26,27,29,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,128,256,1024,8192,32768,65536,524288,2097152,4194304]
def s30_QM : List Nat := [1,64,4096,8388608,67108864,134217728,536870912,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 42 42 255 11 8 256 (ofL [72340172838076673,1052688]) (ofL [1152921504606846975,268435455]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[1,0,2,3,6,4,8,7,5,10,9,11,12,13,16,14],[17,15,18,19,20,23,21,22,90,99,43,68,45,48,55,67],[111,24,25,42,49,50,52,53,62,63,83,92,105,117,119,141],[26,27,28,44,46,47,54,61,65,73,76,84,86,89,91,93],[98,100,104,109,115,116,123,130,131,194,197,29,30,31,32,51],[56,58,59,60,64,66,69,70,71,72,74,79,80,81,87,94],[96,97,101,108,110,112,113,114,124,125,33,34,57,75,78,82],[85,88,102,106,118,120,121,138,144,156,167,183,188,189,196,306],[77,95,103,107,122,127,128,129,132,134,136,137,139,140,143,146],[151,152,153,155,160,161,168,169,171,178,181,184,192,193,195,199],[203,229,37,38,133,135,142,145,147,154,157,158,159,162,163,164],[165,166,170,173,175,176,177,179,180,186,191,200,202,207,210,216],[224,230,232,237,242,270,271,272,275,277,278,279,281,311,313,35],[36,39,40,126,148,149,150,172,174,182,185,187,190,198,204,206],[209,212,214,219,221,222,223,226,227,228,231,233,234,235,236,241],[243,247,248,250,251,254,262,263,266,273,274,280,283,284,285,297],[298,299,301,303,304,305,307,308,309,310,314]]
def s30_d_3:=[[w53,w149,w0,w1],[w0,w160,w18,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 2 = s30_d_3.length := rfl
def s30_d_4:=[[w26,w86,w0,w4,w1],[w212,w15,w2,w3,w0],[w164,w3,w0,w4,w67],[w164,w3,w0,w4,w1],[w164,w3,w0,w4,w9],[w311,w2,w3,w0,w4],[w213,w2,w0,w18,w1],[w167,w44,w2,w4,w1],[w167,w2,w0,w52,w1],[w15,w335,w2,w0,w1],[w15,w172,w2,w18,w1],[w15,w172,w3,w28,w1],[w15,w358,w2,w0,w1],[w15,w44,w2,w18,w1],[w15,w86,w2,w0,w1],[w15,w2,w149,w0,w1],[w15,w2,w97,w0,w18],[w15,w2,w3,w61,w36],[w15,w2,w128,w18,w1],[w15,w2,w107,w18,w1],[w15,w2,w0,w110,w1],[w15,w2,w0,w199,w1],[w15,w2,w0,w273,w1],[w15,w2,w0,w274,w1],[w15,w2,w0,w276,w1],[w15,w2,w0,w277,w1],[w15,w2,w0,w18,w36],[w15,w3,w107,w28,w1],[w15,w3,w0,w28,w36],[w215,w2,w0,w18,w1],[w216,w2,w0,w18,w1],[w53,w14,w3,w61,w1],[w53,w14,w0,w18,w1],[w53,w120,w3,w0,w1],[w53,w21,w0,w18,w1],[w323,w86,w2,w4,w1],[w331,w2,w4,w110,w1],[w14,w3,w4,w111,w9],[w233,w3,w0,w28,w1],[w76,w3,w0,w82,w1],[w357,w3,w0,w4,w1],[w77,w3,w35,w4,w1],[w77,w3,w456,w4,w1],[w77,w78,w0,w4,w1],[w77,w430,w0,w4,w1],[w77,w0,w4,w18,w1],[w175,w44,w2,w4,w1],[w175,w2,w35,w4,w1],[w239,w3,w4,w1,w9],[w361,w3,w4,w1,w9],[w43,w45,w0,w4,w1],[w43,w35,w4,w1,w9],[w65,w45,w0,w4,w1],[w373,w86,w2,w4,w1],[w374,w2,w0,w4,w1],[w44,w86,w2,w4,w1],[w44,w45,w3,w4,w1],[w44,w78,w4,w1,w9],[w44,w4,w18,w1,w9],[w244,w2,w0,w18,w1],[w377,w3,w0,w4,w1],[w86,w2,w35,w4,w1],[w86,w0,w4,w1,w9],[w2,w3,w0,w52,w67],[w2,w3,w454,w4,w1],[w2,w3,w4,w111,w36],[w2,w3,w4,w476,w1],[w2,w258,w128,w4,w1],[w2,w426,w0,w4,w1],[w2,w0,w52,w110,w1],[w2,w0,w160,w18,w1],[w2,w35,w4,w110,w1],[w45,w97,w3,w0,w4],[w45,w184,w0,w4,w1],[w45,w3,w128,w4,w1],[w45,w3,w0,w158,w1],[w45,w3,w0,w130,w1],[w45,w3,w0,w52,w1],[w149,w0,w4,w1,w9],[w3,w0,w4,w272,w9],[w3,w0,w4,w160,w9],[w0,w4,w110,w1,w9],[w0,w4,w199,w1,w9],[w0,w131,w18,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 2) (nx := s30_x_3) (decHints s30_P 12 [0xcafb086fcb8c01f0,0xfb8bfb8]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 84 = s30_d_4.length := rfl
def s30_d_5_0:=[[w204,w76,w3,w0,w4,w1],[w296,w2,w3,w0,w4,w1],[w26,w46,w3,w0,w4,w1],[w26,w15,w2,w0,w18,w1],[w26,w15,w3,w0,w28,w1],[w26,w16,w3,w35,w4,w1],[w26,w16,w78,w0,w4,w1],[w26,w16,w0,w4,w18,w1],[w26,w76,w3,w0,w4,w1],[w26,w3,w0,w4,w52,w1],[w26,w3,w0,w4,w67,w1],[w32,w15,w2,w3,w61,w1],[w32,w15,w2,w0,w18,w1],[w32,w2,w3,w4,w111,w1],[w212,w2,w3,w0,w4,w1],[w308,w2,w3,w0,w4,w1],[w309,w2,w3,w0,w4,w1],[w310,w2,w3,w0,w4,w1],[w57,w46,w2,w3,w0,w4],[w57,w15,w2,w3,w0,w28],[w57,w15,w2,w3,w0,w1],[w57,w14,w3,w0,w4,w1],[w57,w16,w2,w3,w0,w4],[w57,w21,w3,w0,w4,w1],[w57,w2,w403,w0,w4,w1],[w57,w2,w3,w0,w4,w9],[w57,w2,w3,w0,w4,w69],[w57,w2,w3,w0,w82,w1],[w57,w2,w411,w0,w4,w1],[w57,w3,w0,w4,w28,w9],[w113,w15,w2,w3,w0,w1],[w113,w16,w2,w3,w0,w4],[w113,w2,w402,w0,w4,w1],[w113,w2,w3,w0,w4,w9],[w113,w2,w3,w0,w100,w1],[w46,w15,w2,w0,w18,w1],[w46,w43,w2,w0,w4,w1],[w46,w44,w2,w3,w4,w1],[w46,w146,w3,w0,w4,w1],[w46,w2,w184,w0,w4,w1],[w46,w2,w3,w128,w4,w1],[w46,w2,w3,w0,w4,w67],[w46,w2,w3,w0,w52,w1],[w46,w2,w3,w268,w4,w1],[w46,w2,w3,w35,w4,w1],[w46,w2,w258,w0,w4,w1],[w46,w2,w78,w0,w4,w1],[w46,w45,w3,w0,w4,w1],[w46,w3,w0,w4,w1,w9],[w213,w2,w3,w0,w4,w1],[w312,w2,w3,w0,w4,w1],[w313,w2,w0,w4,w52,w1],[w165,w15,w2,w0,w18,w1],[w165,w45,w3,w0,w4,w1],[w314,w2,w3,w0,w4,w1],[w103,w16,w44,w2,w4,w1],[w103,w16,w2,w35,w4,w1],[w103,w16,w0,w4,w1,w9],[w167,w16,w2,w0,w4,w1],[w214,w15,w2,w0,w18,w1],[w15,w328,w2,w0,w4,w1],[w15,w347,w2,w0,w4,w1],[w15,w14,w2,w3,w61,w1],[w15,w14,w2,w0,w18,w1],[w15,w14,w3,w0,w28,w1],[w15,w172,w2,w3,w4,w1],[w15,w120,w2,w3,w0,w1],[w15,w16,w2,w0,w18,w1],[w15,w76,w2,w3,w0,w1],[w15,w83,w2,w3,w0,w4],[w15,w43,w2,w0,w4,w1],[w15,w65,w2,w0,w4,w1],[w15,w21,w2,w0,w18,w1],[w15,w21,w3,w0,w28,w1],[w15,w44,w2,w3,w4,w1],[w15,w146,w2,w0,w18,w1],[w15,w146,w3,w0,w28,w1],[w15,w51,w2,w0,w18,w1],[w15,w2,w45,w0,w18,w1],[w15,w2,w97,w3,w0,w4],[w15,w2,w184,w0,w4,w1],[w15,w2,w152,w0,w4,w1],[w15,w2,w105,w0,w4,w1],[w15,w2,w3,w189,w61,w1],[w15,w2,w3,w128,w4,w1],[w15,w2,w3,w107,w4,w1],[w15,w2,w3,w0,w4,w36],[w15,w2,w3,w0,w4,w62],[w15,w2,w3,w0,w82,w1],[w15,w2,w3,w0,w100,w1],[w15,w2,w3,w0,w158,w1],[w15,w2,w3,w0,w130,w1],[w15,w2,w3,w0,w52,w1],[w15,w2,w3,w0,w198,w1],[w15,w2,w3,w0,w131,w1],[w15,w2,w3,w0,w67,w28],[w15,w2,w3,w0,w200,w1],[w15,w2,w3,w0,w275,w1],[w15,w2,w3,w0,w280,w1],[w15,w2,w3,w0,w1,w69],[w15,w2,w189,w0,w18,w1],[w15,w2,w80,w0,w18,w1],[w15,w2,w0,w18,w1,w9],[w15,w45,w3,w0,w28,w1],[w15,w3,w0,w28,w1,w9],[w318,w2,w3,w0,w4,w1],[w215,w2,w3,w0,w4,w1],[w319,w2,w3,w0,w4,w1],[w216,w2,w3,w0,w4,w1],[w53,w14,w3,w0,w4,w1],[w53,w21,w3,w0,w4,w1],[w53,w2,w3,w0,w28,w1],[w53,w2,w3,w0,w61,w1],[w53,w2,w3,w0,w1,w24],[w53,w2,w3,w0,w1,w69],[w53,w2,w0,w18,w1],[w53,w2,w0,w18,w1,w9],[w53,w3,w0,w28,w1,w9],[w30,w14,w3,w4,w1,w9],[w30,w2,w3,w4,w1,w36],[w42,w14,w3,w4,w1,w9],[w334,w2,w3,w4,w1],[w25,w45,w3,w0,w4,w1],[w14,w2,w3,w4,w111,w1],[w14,w45,w3,w0,w4,w1],[w14,w3,w0,w4,w1,w69],[w14,w3,w4,w61,w1,w9],[w14,w0,w4,w18,w1,w9],[w233,w2,w3,w0,w4,w1],[w354,w2,w3,w0,w4,w1],[w120,w369,w2,w0,w4,w1],[w120,w3,w0,w4,w1,w9],[w16,w77,w3,w0,w4,w1],[w16,w175,w2,w0,w4,w1],[w16,w43,w44,w2,w4,w1],[w16,w43,w2,w35,w4,w1],[w16,w43,w0,w4,w1,w9],[w16,w44,w2,w78,w4,w1],[w16,w44,w2,w4,w18,w1],[w16,w44,w3,w4,w1,w9],[w16,w86,w2,w0,w4,w1],[w16,w2,w3,w0,w4,w67],[w16,w2,w3,w0,w4,w111],[w16,w2,w3,w0,w465,w1],[w16,w2,w3,w268,w4,w1],[w16,w2,w3,w194,w35,w4],[w16,w2,w3,w35,w4,w1],[w16,w2,w78,w35,w4,w1],[w16,w2,w0,w4,w110,w1],[w16,w2,w35,w4,w18,w1],[w16,w45,w3,w0,w4,w1],[w16,w41,w3,w0,w4,w1],[w16,w3,w0,w4,w1,w9],[w16,w3,w35,w4,w1,w9],[w16,w78,w0,w4,w1,w9],[w16,w0,w4,w18,w1,w9],[w20,w47,w2,w0,w4,w1],[w20,w3,w0,w4,w1,w9],[w76,w241,w2,w0,w4,w1],[w76,w2,w429,w0,w4,w1],[w76,w3,w0,w4,w1,w9],[w76,w3,w0,w4,w1,w69],[w77,w3,w0,w4,w1],[w77,w3,w0,w4,w1,w9],[w176,w3,w4,w1],[w121,w2,w3,w4,w1,w13],[w121,w2,w431,w0,w4,w1],[w121,w2,w0,w4,w18,w1],[w121,w3,w0,w4,w1,w9],[w359,w3,w0,w4,w1,w9],[w239,w2,w3,w4,w1],[w362,w2,w3,w0,w4,w1],[w83,w2,w3,w0,w4,w24],[w83,w2,w3,w457,w4,w1],[w83,w3,w0,w4,w1,w9],[w364,w3,w0,w4,w1,w9],[w368,w2,w3,w0,w4,w1],[w12,w45,w3,w0,w4,w1],[w241,w2,w0,w4,w1,w24],[w43,w2,w0,w4,w52,w1],[w43,w2,w0,w4,w1,w24],[w43,w2,w35,w4,w1],[w43,w0,w4,w1,w9],[w370,w2,w3,w0,w4,w1],[w65,w2,w0,w4,w1,w24],[w65,w0,w4,w1,w9],[w21,w45,w3,w0,w4,w1],[w21,w3,w0,w4,w1,w69],[w21,w3,w4,w1,w9,w13],[w21,w3,w4,w1,w9,w92],[w21,w0,w4,w18,w1,w9],[w44,w2,w3,w4,w52,w1],[w44,w2,w3,w4,w1,w24],[w44,w2,w78,w4,w1],[w44,w2,w4,w18,w1],[w44,w3,w4,w1,w9],[w244,w2,w3,w0,w4,w1],[w86,w2,w0,w4,w1],[w378,w2,w3,w0,w4,w1],[w51,w45,w3,w0,w4,w1],[w51,w0,w4,w18,w1,w9],[w246,w3,w0,w4,w1,w69],[w2,w382,w3,w0,w4,w1],[w2,w383,w3,w0,w4,w1],[w2,w149,w0,w4,w1],[w2,w97,w3,w0,w4,w24],[w2,w97,w0,w4,w18,w1],[w2,w388,w3,w0,w4,w1],[w2,w152,w0,w4,w1,w24],[w2,w105,w0,w4,w1,w24],[w2,w409,w0,w4,w1,w24],[w2,w410,w0,w4,w1,w24],[w2,w3,w107,w4,w1,w24],[w2,w3,w445,w4,w1,w24],[w2,w3,w0,w4,w466,w1],[w2,w3,w0,w4,w467,w1],[w2,w3,w0,w4,w469,w1],[w2,w3,w0,w4,w470,w1],[w2,w3,w0,w4,w272,w1],[w2,w3,w0,w4,w160,w1],[w2,w3,w0,w4,w67,w9],[w2,w3,w0,w4,w67,w69],[w2,w3,w0,w4,w471,w1],[w2,w3,w0,w4,w472,w1],[w2,w3,w0,w4,w111,w9],[w2,w3,w0,w4,w477,w1],[w2,w3,w0,w4,w479,w1],[w2,w3,w0,w4,w1,w485],[w2,w3,w0,w4,w1,w500],[w2,w3,w0,w4,w1,w501],[w2,w3,w0,w4,w1,w502],[w2,w3,w0,w4,w36,w24],[w2,w3,w0,w4,w62,w24],[w2,w3,w0,w82,w1,w24],[w2,w3,w0,w82,w1,w69],[w2,w3,w0,w197,w1,w24],[w2,w3,w0,w100,w1,w24],[w2,w3,w0,w52,w28,w1],[w2,w3,w35,w4,w52,w1],[w2,w3,w35,w4,w1,w9],[w2,w3,w4,w159,w478,w1],[w2,w3,w4,w61,w1,w36],[w2,w78,w0,w4,w52,w1],[w2,w107,w4,w18,w1],[w2,w0,w4,w82,w278,w1],[w2,w0,w4,w100,w279,w1],[w2,w0,w4,w130,w473,w1],[w2,w0,w4,w159,w474,w1],[w2,w0,w4,w52,w475,w1],[w2,w0,w4,w110,w1],[w2,w0,w4,w199,w1],[w2,w0,w4,w273,w1],[w2,w0,w4,w274,w1],[w2,w0,w4,w276,w1],[w2,w0,w4,w277,w1],[w2,w0,w4,w18,w1,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 84) (nx := s30_x_4) (decHints s30_P 740 [0x60b401c20822f43f,0xf2ffcb1f90bdd9cd,0x6d8c8b32fcb053f4,0x966bb516d06d022f,0x8105208fb053391f,0x11081a13a90bad10,0x83a96bb92b002b6d,0x99bdc981f6701f17,0x73f75d50f677b0d,0xfa0f76f77b890f4,0x1d176f3d11dbb378,0xf80fa083f7ba27ba,0xbb3da0f90f1cba92,0xc23012c20815bb40,0xfab6763f373f1b85,0xac9ca0e0ab077b20,0xc13f971f4ca1f69,0xbcccc1f5112f661f,0x20df011951f93c69,0x2fec042f7cdc00d9,0xd9bc63c450f162c7,0xc090f61f2c2fcc9b,0xb1f81f4a0f4ca1fd,0x2d9971f0cc1f2cd,0x910913d9293ffb50,0x5b41f91151011215,0x1f3e1f6cd1f2b05b,0x1123fed21fd3edf,0xdb553e6cf1ffd550,0xe767a030f127440,0x302f184f82f2d866,0x2fed0e3c2f93f42f,0x812f1f1f66a3f30,0x4fc053f23f30823,0x40faab7bcb63f20f,0xf67eba0ab40ff2f7,0xf824abeb62f5d60,0x313a11dbb62f74f7,0x7ba447ba237ba69f,0x7c5c7b2fb0fcb7b2,0x3d50f0d174fa76b8,0xb03440f140437ba1,0x8310aa8070f60f0e,0x2f400f010f6d1100,0x41e04086f86f0e03,0x242731e64e06005e,0x7052f82c57070700,0x477a3310e4014140,0x72740081764db46,0x7bb2f085c8040014,0x7b7bf2ff2f40ff2f,0xd2fa200abab0b0f,0xf430f34db300440e,0x5dcbeb75dfd68be2,0x3f778b60f5d0e79c,0xf72f44ab60f443c0,0x1f7c8c70f0054f64,0xaa3243fbb32f1c25,0x78ba3f8b11fa7a77,0x1f613f11fa77a00a,0x17d7b231f21fa236,0xb3f5008230812305,0x3302fad3a2f94f55,0x22f122f115220e1,0x27ba447ba1d11619,0x7d08ac82f84f71f,0xe070700cd7d002b7,0xe70b0f0e0ac0cba0,0xd2f00dc7c0033f0,0xba7ec11f0011f0e7,0xf7007a0e7a77a8b8,0x2b2b0e031f91f21,0x21f0021f7dd31f1e,0xc074c31f002b7a1f,0xd1f50]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1:=[[w2,w0,w4,w18,w1,w39],[w2,w0,w82,w18,w1],[w2,w0,w82,w278,w1],[w2,w0,w100,w18,w1],[w2,w0,w100,w279,w1],[w2,w0,w131,w18,w1],[w97,w41,w3,w0,w4,w1],[w97,w3,w0,w4,w1,w9],[w41,w3,w0,w4,w1,w9],[w250,w3,w0,w4,w1,w9],[w3,w107,w4,w28,w1],[w3,w0,w4,w158,w1,w9],[w3,w0,w4,w130,w1,w9],[w3,w0,w4,w159,w1,w9],[w3,w0,w4,w468,w1,w9],[w3,w0,w4,w52,w1,w9],[w3,w0,w4,w198,w1,w9],[w3,w0,w4,w131,w1,w9],[w3,w0,w4,w67,w28,w9],[w3,w0,w4,w67,w1,w9],[w3,w0,w4,w67,w9],[w3,w0,w4,w200,w1,w9],[w3,w0,w4,w28,w1,w36],[w3,w0,w4,w28,w1,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 84) (nx := s30_x_4) (decHints s30_P 84 [0x51e00e2b08b0e1f5,0x6799000e2b08b05,0xf00997701f755077,0x42ca2f0076670e2,0x400ab0b1f7d1107d,0xf4e2fb3f90014011,0xbb9d8d44bbbb1c94,0x55c1f14]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := (s30_d_5_0 ++ s30_d_5_1)
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append s30_l_5_0 s30_l_5_1)
def s30_x_5 := toC16 s30_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_5 : 280 = s30_d_5.length := by decide +kernel
def s30_d_6:=[[w204,w2,w3,w0,w4,w1,w24],[w292,w2,w3,w0,w4,w1,w24],[w293,w2,w3,w0,w4,w1,w24],[w26,w15,w2,w3,w0,w4,w1],[w26,w16,w3,w0,w4,w1],[w26,w2,w3,w0,w4,w1,w24],[w26,w2,w0,w4,w18,w1],[w26,w3,w0,w4,w28,w1],[w11,w15,w2,w3,w0,w4,w1],[w11,w2,w3,w0,w4,w1,w24],[w32,w15,w2,w3,w0,w4,w1],[w32,w30,w2,w3,w4,w1],[w32,w2,w3,w0,w4,w1,w24],[w32,w2,w3,w4,w61,w1],[w32,w2,w0,w4,w18,w1],[w57,w2,w3,w0,w4,w28,w1],[w57,w2,w3,w0,w4,w1],[w113,w2,w3,w0,w4,w1],[w46,w15,w2,w3,w0,w4,w1],[w46,w16,w2,w3,w0,w4,w1],[w46,w2,w3,w0,w4,w28,w1],[w46,w2,w3,w0,w4,w1],[w165,w15,w2,w3,w0,w4,w1],[w166,w3,w0,w4,w1,w9],[w315,w15,w2,w3,w0,w4,w1],[w103,w16,w2,w0,w4,w1],[w103,w2,w0,w4,w1,w9],[w214,w15,w2,w3,w0,w4,w1],[w15,w25,w2,w3,w0,w4,w1],[w15,w14,w2,w3,w0,w4,w1],[w15,w16,w2,w3,w0,w4,w1],[w15,w12,w2,w3,w0,w4,w1],[w15,w21,w2,w3,w0,w4,w1],[w15,w146,w2,w3,w0,w4,w1],[w15,w51,w2,w3,w0,w4,w1],[w15,w2,w45,w3,w0,w4,w1],[w15,w2,w49,w3,w0,w4,w1],[w15,w2,w396,w3,w0,w4,w1],[w15,w2,w34,w3,w0,w4,w1],[w15,w2,w3,w189,w0,w4,w1],[w15,w2,w3,w80,w0,w4,w1],[w15,w2,w3,w0,w4,w1,w9],[w15,w2,w3,w0,w28,w1],[w15,w2,w3,w0,w61,w1],[w15,w2,w3,w0,w1,w24],[w15,w2,w0,w18,w1],[w53,w2,w3,w0,w4,w1],[w53,w2,w3,w0,w4,w1,w9],[w321,w16,w2,w3,w0,w4,w1],[w33,w14,w3,w4,w1],[w30,w14,w2,w3,w4,w1],[w30,w16,w2,w3,w0,w4,w1],[w30,w2,w3,w0,w4,w1,w9],[w42,w2,w3,w0,w4,w1,w9],[w25,w2,w3,w0,w4,w1,w24],[w25,w3,w0,w4,w1,w9],[w14,w2,w3,w0,w4,w1,w24],[w14,w2,w3,w4,w61,w1],[w14,w2,w0,w4,w18,w1],[w14,w3,w0,w4,w28,w1],[w14,w3,w0,w4,w1,w9],[w120,w2,w3,w0,w4,w1],[w16,w43,w2,w0,w4,w1],[w16,w44,w2,w3,w4,w1],[w16,w2,w3,w0,w35,w4,w1],[w16,w2,w3,w0,w4,w52,w1],[w16,w2,w3,w0,w4,w28,w1],[w16,w2,w3,w0,w4,w61,w1],[w16,w2,w3,w0,w4,w1],[w16,w2,w3,w0,w4,w1,w9],[w16,w2,w3,w0,w4,w1,w13],[w16,w2,w3,w0,w4,w1,w24],[w16,w2,w3,w35,w4,w1],[w16,w2,w78,w0,w4,w1],[w16,w2,w0,w4,w18,w1],[w16,w3,w0,w4,w1,w9],[w20,w2,w3,w0,w4,w1],[w76,w2,w3,w0,w4,w1],[w76,w2,w3,w0,w4,w1,w24],[w121,w2,w3,w0,w4,w1],[w83,w2,w3,w0,w4,w1],[w12,w2,w3,w0,w4,w1,w24],[w12,w3,w0,w4,w1,w9],[w43,w2,w0,w4,w1],[w65,w2,w0,w4,w1],[w21,w2,w3,w0,w4,w1,w24],[w21,w2,w3,w4,w1,w13],[w21,w2,w0,w4,w18,w1],[w21,w3,w0,w4,w28,w1],[w21,w3,w0,w4,w1,w9],[w21,w3,w27,w4,w1],[w242,w3,w0,w4,w1],[w44,w2,w3,w4,w1],[w145,w3,w0,w4,w1],[w51,w2,w3,w0,w4,w1,w24],[w51,w2,w0,w4,w18,w1],[w51,w3,w0,w4,w1,w9],[w246,w2,w3,w0,w4,w1,w24],[w2,w45,w3,w0,w4,w1],[w2,w97,w3,w0,w4,w1],[w2,w41,w3,w0,w4,w1],[w2,w250,w3,w0,w4,w1],[w2,w49,w3,w0,w4,w1,w24],[w2,w182,w0,w4,w1],[w2,w150,w0,w4,w1],[w2,w34,w3,w0,w4,w1,w24],[w2,w152,w0,w4,w1],[w2,w105,w0,w4,w1],[w2,w408,w3,w0,w4,w1,w24],[w2,w3,w80,w0,w4,w1,w24],[w2,w3,w80,w4,w1,w13],[w2,w3,w107,w4,w1],[w2,w3,w444,w0,w4,w1,w24],[w2,w3,w0,w452,w4,w1],[w2,w3,w0,w194,w4],[w2,w3,w0,w194,w4,w1],[w2,w3,w0,w4,w82,w1],[w2,w3,w0,w4,w197,w1],[w2,w3,w0,w4,w100,w1],[w2,w3,w0,w4,w158,w1],[w2,w3,w0,w4,w130,w1],[w2,w3,w0,w4,w159,w1],[w2,w3,w0,w4,w52,w1],[w2,w3,w0,w4,w198,w1],[w2,w3,w0,w4,w131,w1],[w2,w3,w0,w4,w67,w28,w1],[w2,w3,w0,w4,w67,w1],[w2,w3,w0,w4,w200,w1],[w2,w3,w0,w4,w28,w1,w9],[w2,w3,w0,w4,w28,w1,w69],[w2,w3,w0,w4,w275,w1],[w2,w3,w0,w4,w111,w1],[w2,w3,w0,w4,w280,w1],[w2,w3,w0,w4,w61,w1,w9],[w2,w3,w0,w4,w1,w480],[w2,w3,w0,w4,w1,w101],[w2,w3,w0,w4,w1,w281],[w2,w3,w0,w4,w1,w202],[w2,w3,w0,w4,w1,w36],[w2,w3,w0,w4,w1,w62],[w2,w3,w0,w4,w1,w39],[w2,w3,w0,w4,w1,w9],[w2,w3,w0,w4,w1,w9,w13],[w2,w3,w0,w4,w1,w9,w92],[w2,w3,w0,w4,w1,w9,w24],[w2,w3,w0,w4,w1,w9,w69],[w2,w3,w0,w4,w1,w24,w69],[w2,w3,w0,w4,w1,w69],[w2,w3,w0,w4,w101],[w2,w3,w0,w82,w1],[w2,w3,w0,w197,w1],[w2,w3,w0,w100,w1],[w2,w3,w265,w4,w1],[w2,w3,w35,w4,w1],[w2,w80,w0,w4,w18,w1],[w2,w0,w4,w18,w1,w9],[w179,w3,w0,w4,w1],[w41,w3,w0,w4,w1],[w3,w0,w4,w28,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 280) (nx := s30_x_5) (decHints s30_P 3003 [0xbd8fff0df6df0df9,0xdf99089e8f8c10b0,0xd2f90b6236f8fcf0,0x11c9d8d15c0fa4f6,0x2c0e0f4e13afd9f,0xc118d41f0e4ad40e,0xf69bf96d6d440e09,0x5bac1510b15d8fab,0xf5b003cf700661e0,0xdf2b00880055006c,0x2b005b8b00b0621,0x11c5b002b2b9c0e,0x9b1550e1ccf42e19,0x9d5b11440e05b0b1,0xe8f93b8053b98dbc,0xd0fb0f9698050805,0x3e2437f32ccbd325,0x442236770e3441e3,0x325f8f8bf9660e76,0x32552e2722463232,0xccc6223776443432,0x77cf67577078b033,0x7521dfa70e877557,0x760e767768b8b676,0xdd1f9b510951bd67,0xe8c1f0155181f0cc,0xe1b1f5233200a1f0,0x1f4cecdd0b0c55b0,0x1fb4f0df1dc2e5b9,0xd5233200f1f0e8a0,0xa66ed23f33560e2f,0xf694f91e1f0e633a,0x54f12f20f9be4f89,0xdb04f4e7f06b16f5,0xb00f02f10f33f63f,0x1ffc0b09f46090b1,0x22f0e832f00b20f8,0xf2243f0e353f200,0xf0e1b8ddb9bfc1b0,0x1410142f164f1bc3,0xe00b831df129f10b,0xb09915f811551e40,0x70eb1b2e0997f003,0x1b1b57762f0e650f,0xe049f49f00eb0e05,0xeb1e00bab2e00b0,0xb50b56767ababeb,0xb2b072f26625f300,0xf23b5d4f80147f02,0xb2f932167f252f77,0x1d83f6b3fb4f596f,0xa2f9116f5111b70f,0xdf11b80f5e4fa0f6,0x5a6f0818af10d1e0,0xfee0df13b95cc4f,0x90f65f4f231eaf13,0x4f674f912f10bc2f,0xf11b512d93f5c0f8,0x120f64f3d5c3f14b,0x3080aa0a3f54dc6f,0x893b01f01f501f2,0x515f0808503b53b9,0xd0fb6f73f962393b,0x25f35f232332e2f5,0x4d0bd3f45f5bdb15,0x1c0f4d1193fc6f15,0x45f5583f90f99551,0x2dccd4d05f66999d,0xf65522d0f622e2f6,0xe6cc6559682f670,0x669992f4d11e5e1f,0x72f2d54fa3f42f55,0xe53b3b9903bb6f66,0x3d3b993b1d66c2f0,0xb6963b3b80f1cd3f,0xb3b93b3b6bd635f3,0x2332088011b0b193,0xf55f65f51150be3f,0xf0b0bf6f0b6c0b75,0x17f5db10b85f0be6,0xf06b26f20be3f07f,0x211437ba41bf9f14,0xe02006e165e14af,0xaf231e64e06005e2,0xe23600330113316,0x6495f46472a5f223,0x37a406b126f21137,0x495f4404b144f442,0x427f24104b144f23,0xcf4011802b02b043,0xb4084b0e0bcf1e0d,0xf911444b0e04b004,0xdf2a8f26bfebfca,0xe27232321f3f69f,0x13131464721cf325,0x7f70f62200764b5f,0x70e8775765006735,0x707bf74cf76f0dfa,0x67768bc5faa0e670,0x4451144941d60067,0x6004041df35330e5,0xf611643633446aa6,0x11daf0440ecf3f83,0x344f334acf1e4ecf,0xf1e4b5faaabc5f00,0x155ff3f327f33495,0x33100c9f0e8a0331,0xffbd01dfd5f12211,0xe6487f46334a5f0d,0x758f0e5f806b82f0,0xc77a7f7bbaf7bb7f,0x1af007c33f9af7,0x3414f59f59f00e5f,0x2bf5dc7f788f4f5f,0x2f0bf03f77a7f5d,0x2fd7f44f5f2e403f,0xf39f414424347ba6,0xf1b0bf0cf9af2c,0xb5509f46090b06b5,0xf237a91f04f151b0,0xfed06f40f0df33d5,0x314f21e0806b01e0,0xf0e151b1b52240e,0x1419f04b4401b11e,0xbf6aaf90e4237a1e,0xea24f7b19f36f9b1,0xcf6244baf7bb7f0,0xf7fad436f0e4610f,0xb0e04b34f40af50f,0x92bfcbc7f0ea24fc,0x2c034f0e0963f2cf,0xf70bf0fcbcb60f6b,0xb1b53bf7d7f0e6f7,0xdf6be9f0e86b6b51,0x6b6b9c0f0f0e0fe0,0x6b6b80f1b008b8b,0x5f36f458f0e5f34f,0xf0f2e1db39f88f4f,0x2af0e8a0331144eb,0x12215665141e3100,0x6634446f461e344a,0xc0df00b56f334343,0x1b123320008f0e89,0xac18f1b1b155111b,0x6f1cd0df992f0e1b,0xdf02e138f192f8c5,0x52e228f21e0800d0,0x138f2e1530f201df,0x8f10e228f205af0e,0x7d0df22e06b02e14,0x150d301df52240e3,0x6b006b041148f2e,0x17affbf5c7af440e,0x4101089ad0df1b8f,0x49d0df148f11fcf,0x11440084b004b04b,0xe058fee0321df7e0,0xe0a2f7caaf7c5e70,0x20e0dafee0421df9,0xf1b2f11fcaf11f5e,0x232166f65d0df1c8,0x46476af3228f2267,0x70e0227641e3468f,0xf0a08055008cf600,0xf0a06006705af05c,0x110c2f6007667078,0x30e061141df61514,0x1dd66f90f611463,0xdf138f1e1b31df41,0xe468f40e078f3d0,0x5e165f66f343faf3,0xe34e063e05e14af3,0x63e000fe11e6345,0x7e4de21e6345e34e,0x3f4e73bf770e488f,0xfe1a0f03f1bf0,0x1b1e6345e34e063e,0x80509b07060e09b,0x2b2b0098f01b02b,0x11f31df41013d9b0,0x98f3afdc0df1e0f,0x15bf1b11bbbb440e,0x7feaf47f8af20f1b,0x2088016f4bf0b0b6,0xb0b511510b0b1233,0x44acf434139cf310,0x2f801df512210880,0xf6bf220e77bf2255,0x464641e3a4a433b3,0x51331088026f444f,0x82b0133662112566,0x332100100bcf0e01,0xe02b0052b901df52,0x3208a0a079f79f0,0x1e6375e34e0606fe,0x45e34e063e000fe1,0x1df04fe090891e63,0x1f8bf21f5e24e072,0x821df3e0de1b0f2,0x2f31f9bf31f5e44e,0x7672430e4266098d,0x1226637f3232260e,0xe03cf3e04e1ccf7e,0x63a4f7dabf7d5e24,0xe320e064e0101002,0x66005665370e3720,0xe341e30e067e0de1,0x322e061e07e11e62,0x1156653442e3420e,0x6cf5b005e1411e6,0x321e41e08e11df3e,0xb5c0f5bd8f5b1132,0x9007001013e055b0,0x321e791e0593e03b,0x458853b9e8f90032,0x1e77cf67741411e,0xf67e280708f11df8,0x1013e05335d0f6f8,0x59010e090700dcf0,0x4f90032327790e01,0xe472b51f2b001dfd,0x800e7674ecf31310,0x21212280708021df,0x3fa8f101df96f60e,0x29f2e129f1e152f1,0xe08121df0e01b0e1,0x54432423a11df323,0xb11b09f110e1b51b,0x6f1b1b41f39f1b10,0x40f08221df801b7,0xb00f1b323269f1b8,0xcf5e19011551e4f1,0x90e0592e090041f,0x1dfa6f911323244,0x1df6e100d61fb8f4,0x263e23e08cf601b3,0x1fc8f501dff4f611,0x5f15c31df1530f7,0x5bc159b51fccbf5b,0xfbce31dfd31dfbbf,0x15323280809b9b04,0x1df3e11bfc9b9b15,0x9b1132322e09b1f3,0xf75f5111b559bc3f,0xf75f1b1b50b54cbb,0x90070101001b0ccb,0x3232090e0592e0,0x1df157f3855815f9,0x806606fdbfd5f1c0,0x3c1e33c20e32aa80,0x6414124336625253,0x25f60e263e280807,0xf523487f1b5f3553,0xfb3b01df23fdbfe6,0x232444e00b3e1413,0x130e10b50b50b0b3,0x1e632321e36e065e,0x63001011e0116565,0x66323233a3e0a2e0,0x2b7001013e06565,0x32322b0101012b2e,0x41df4200d6f52b5,0xe74cf7231310e4,0x2121a5f2e21cf808,0x5a8f5b4febfa5f21,0x2444e04b3e12299f,0x9f5b8f5c4ffbf323,0xe05cf4e1141df11a,0xe1b9f5c8f53e22,0xbe0f1e0f1e10b41,0x10b50b53232442e0,0xf213143246f168f1,0x5f518f1243446ffa,0x4ce3f0b18f510b18,0xf15b85f4d56f5bf5,0x800b0b56f1bf3f66,0xbe3f0b4d0b323280,0xe063e05e136e10c5,0xe05e146e11e65e34,0xdf5b5e44e0c21df3,0x705fe0c0fb1f411,0xb3b995e73b5e03b0,0xf771e25e41e21e43,0xffd665e24e7e21d,0x34e063e05e136e1d,0x64641e3a4a41e65e,0xea3e61e314f419f4,0x8b76708b01e67e31,0x6767a8875765778b,0xbc5f78f35f61e767,0xbf0f098f04b4b0b0,0x67678b8b4b4bf0f1,0xb50b50b5d3f0b00,0xe084b80e4bf6f07f,0xe65e3a5e0600307f,0x44f9cf1e61e31ea1,0xe67e31ea3e61e344,0xb113e499000b0b1,0xc31df17f550b545f,0x5dbd1fe31dfd31df,0x11db550b]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_6 : 159 = s30_d_6.length := by decide +kernel
def s30_d_7:=[[w26,w2,w3,w0,w4,w1],[w11,w2,w3,w0,w4,w1],[w32,w2,w3,w0,w4,w1],[w166,w2,w3,w0,w4,w1],[w103,w2,w3,w0,w4,w1],[w103,w2,w0,w4,w1],[w316,w2,w3,w0,w4,w1],[w15,w2,w3,w0,w4,w1],[w33,w2,w3,w0,w4,w1],[w58,w2,w3,w0,w4,w1],[w30,w2,w3,w0,w4,w1],[w25,w2,w3,w0,w4,w1],[w14,w2,w3,w0,w4,w1],[w16,w2,w3,w0,w4,w1],[w12,w2,w3,w0,w4,w1],[w21,w2,w3,w0,w4,w1],[w51,w2,w3,w0,w4,w1],[w2,w49,w3,w0,w4,w1],[w2,w34,w3,w0,w4,w1],[w2,w3,w80,w0,w4,w1],[w2,w3,w0,w27,w4,w1],[w2,w3,w0,w4,w28,w1],[w2,w3,w0,w4,w61,w1],[w2,w3,w0,w4,w1,w9],[w2,w3,w0,w4,w1,w13],[w2,w3,w0,w4,w1,w24],[w2,w0,w4,w18,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 159) (nx := s30_x_6) (decHints s30_P 1498 [0x31e1a9f01e1804e1,0x7f1e175f21e1e0f,0x2e104f11551e1f7f,0xe09d6e19c1142e10,0xc5bad5b5e44e02c3,0x20e033e012e0101,0x800551e016f17f1e,0x5e786e0800805fe0,0x210e24212ac941f9,0xf4e299f01e288220,0x1e4322551e226f95,0xf77271e27e4241e2,0xd6cc6e23c224e751,0x30e100e103e1bc6b,0xe1a7f0e151120e1,0x1153e145e101137f,0x41e54e053e00e1dd,0x33e012e0101e51e,0xe090e090e050020e,0x500851e080e0805f,0xe51e71e580e080e0,0x6090905857072e01,0x71e54c00c0505070,0x210e242121e5676,0xe260e232e200e282,0xe41e50e24221e460,0x3e21e73e50e27221,0xf191f1e50e262255,0x1f123fec81f25f54,0x362b1f002f89890a,0x9ed1e510f5222f36,0xf55d1f66f1fc1f9,0x33fe1f1cfcfd0e50,0x2f1e532f53b55966,0x43f0e553f559ac91,0x4e10e510f0e56bc6,0x60e131145f01e180,0x1e11afb7f1e150e1,0x5e130f27e1e3ff6f,0x4233232324e063e0,0x11e02af0e0101e63,0x50e060e032e0a6f,0x8fe085f0e0e5f0e,0x233237285e080082,0xfb6f33131e637233,0x388330396f11e346,0xe250e363e3c6f01e,0x64640d20e3274a40,0x7667233240f442f4,0x2233223232a7a766,0x30e00e10e01e6cc,0xe050e0a5f0e020e,0x11001135f0e0c7f,0xe0162f0101010101,0x474747485e080084,0x2200322c1f952f97,0xe20e189f0202288,0xe2d7f0e250e227f,0xf21122110417014d,0x173f4144172f4130,0x77060f7020020044,0xf60d5e2eb227070,0x6b0004f2d5cd1f65,0xe2f070f086b8890f,0x43db36f3c2f83f24,0xd47f84f51be4f21d,0x41410101e151becc,0xd112d5c111b182f1,0xb4c0a0f6b0406b09,0x441b480f46b06b01,0xf1bb2f1b40f44a2f,0xe120e130e102e1e1,0xe1f5f0e150e157f0,0xe1d2fbe1801194f0,0x40e082e082e08000,0xe103e1ed9b0f95e,0xe150e167f0e12110,0x2e1011b3f0e1e9f0,0xd0f2e1c0f3e1d4f2,0xf3e24e0c4f3e00e1,0x3e1f1f6a4f60e2b4,0xe120e130e100e10,0xfbe192f1150e1c5f,0xe44e005f3e01e1c3,0x10e010fd9bf4f9b5,0xe050e0a0e0209fe0,0x2e083e0200a0e0a0,0xf60e2a22a2e20e08,0x8fe010e01033f6d3,0x50e0c9f0e020e030,0xe082e082e0800800,0x21e412f9d6f95e71,0x27e40e241e212421,0x4e734f773e202820,0x3e232250e2d9f3e2,0x143f655f61e265f,0x1412e211d4f21101,0x330020030041414,0xe1a0a0660660830,0xe350e32342342332,0x11e63340e340e340,0x172f414c0f109190,0xc108f77f12e51151,0x550550406082f9,0x6241e59090890089,0xf2e50e1646436243,0x3f24fd5fb5ff3f00,0xe3274a4ecdc61f1,0x74f310e3131e5eb2,0xe5a20e3280f497f4,0x522a7a78300e3033,0x50e233c23322e322,0x371f0e387f353f2e,0x4d0f162f010d2f13,0xbdd108f77f173f41,0x2f5c2d5c11c3f110,0xc0f0f4b0404b02d9,0x84b004b04b00b0,0x406f440b497f484b,0x364f243f9f2442f4,0xf0af50bfc0be7f0b,0xa40e163f20f50b24,0xf4646420e3b4f274,0x93f310e313a2f406,0xa7a766766720e3a2,0x223623328300e303,0x2e3531e62e32265f,0x6a4f52f99b0f0e26,0xfade7ff4f1e550f6,0xf18c24f14f115fb2,0xd6f3e5966d3f3da3,0x890fb890b9f941f9,0x362e6f6bd655f1e5,0x10f5510f3e53628d,0xe81e560f66c4f0e5,0x81e5a0f2cf0f05f1,0x2e5855651f634f3e,0x1e832f]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 27 = s30_d_7.length := rfl
def s30_d_8:=[[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 27) (nx := s30_x_7) (decHints s30_P 42 [0xbdacdc13fcc8851f,0xf3c8cdd61f51cec5,0x5ad9d0c85841f871,0xcd52c91f58fb881f,0x9c54c5bc8da1f]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 9406474303123915402
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s31_B s21_B s21_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,7,9,15],[0,2,4,5,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,128,512,32768]
def s31_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x7e0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 12316407014408104684
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s32_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := []
def s32_d_3:=[[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 12153202122592671984
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s33_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (12297829382473034410,5,[1,2,4,3],false) := mkSlice (w := 1) s33_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (3689348814741910323,5,[2,0,4,3],false) := mkSlice (w := 0) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (17361641481138401520,5,[3,4,1,0],true) := mkSlice (w := 4) s33_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s33_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (3472328296227680304,4,[3,4,0],true) := mkSlice (w := 4) s33_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (3674993371882992384,4,[2,0,4],false) := mkSlice (w := 8) s33_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (17294086455919964160,4,[4,1,0],true) := mkSlice (w := 12) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SliceProp true s33_R s33_T (187647121205930,3,[1,2,3],false) := mkSlice (w := 1) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SliceProp true s33_R s33_T (280375465148160,3,[1,2,0],false) := mkSlice (w := 8) s33_B s3_B s3_L (by decide +kernel)
def s33_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false),(12297829382473034410,5,[1,2,4,3],false),(3689348814741910323,5,[2,0,4,3],false),(17361641481138401520,5,[3,4,1,0],true),(14757395258967641292,4,[0,2,3,4],false),(71777214294589695,4,[0,2,1,4],false),(3472328296227680304,4,[3,4,0],true),(3674993371882992384,4,[2,0,4],false),(17294086455919964160,4,[4,1,0],true),(57421771435671756,3,[0,2,4],false),(187647121205930,3,[1,2,3],false),(280375465148160,3,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_11
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(10,[]),(4,[]),(5,[]),(7,[]),(9,[]),(3,[]),(6,[]),(8,[]),(11,[]),(6,[(2,0,1)]),(0,[(1,0,3)]),(0,[(2,0,1)]),(8,[(3,1,2)]),(0,[(1,0,3),(3,1,4)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[4,5,6,7,11,12,14,15,19,21,23,27,29,31],[0,1,2,3,8,9,10,13,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [16,32,64,128,2048,4096,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def s33_QM : List Nat := [1,2,4,8,256,512,1024,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 17 17 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[3,0,1,2,6,4,5,7,8,10,9,17,18,19,20,22],[23,21,24,11,25,26,27,12,28,34,13,14,15,16,29,30],[31,32,33,35,36,37,38,39,40,41,42,43]]
def s33_d_4:=[[w32,w96,w51,w3,w0],[w32,w2,w3,w0,w118],[w112,w2,w3,w0,w39],[w59,w122,w0,w4,w1],[w341,w2,w0,w1,w118],[w96,w51,w3,w0,w118],[w96,w122,w3,w0,w1],[w2,w406,w0,w1,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 4 [0x42c99]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 8 = s33_d_4.length := rfl
def s33_d_5:=[[w300,w2,w3,w0,w4,w1],[w301,w2,w3,w0,w1],[w26,w32,w2,w3,w0,w4],[w32,w112,w2,w3,w0,w1],[w32,w59,w2,w0,w4,w1],[w32,w21,w2,w3,w4,w1],[w32,w96,w2,w3,w0,w1],[w32,w51,w2,w3,w0,w4],[w112,w59,w2,w0,w1],[w112,w12,w2,w0,w1],[w112,w21,w2,w3,w0,w1],[w218,w2,w3,w0,w1],[w59,w2,w259,w0,w4,w1],[w59,w2,w0,w4,w1,w283],[w141,w2,w3,w0,w4,w1],[w350,w96,w2,w3,w0,w1],[w237,w2,w3,w0,w1],[w96,w51,w3,w0,w1],[w96,w2,w3,w0,w1,w118],[w379,w2,w3,w0,w1],[w122,w2,w3,w0,w4,w1],[w381,w2,w3,w0,w4,w1],[w2,w397,w3,w0,w1],[w2,w3,w0,w4,w1,w283],[w2,w3,w0,w4,w1,w39],[w2,w3,w0,w1,w118],[w2,w0,w463,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 8) (nx := s33_x_4) (decHints s33_P 114 [0xc3b191912e00e606,0xb90b1b5b19a11,0xb0cb04040e070404,0xe74a0e022600cb02,0x4b2020200220040,0x674124b60b0110e,0x21e07515b3b1e022,0x7022fb23e02b712,0x54e0601b06b7b]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 27 = s33_d_5.length := rfl
def s33_d_6:=[[w26,w2,w3,w0,w4,w1],[w32,w2,w3,w0,w4,w1],[w112,w2,w3,w0,w1],[w59,w2,w3,w0,w4,w1],[w59,w2,w0,w4,w1],[w340,w2,w3,w0,w4,w1],[w12,w2,w0,w4,w1],[w21,w2,w3,w0,w4,w1],[w96,w2,w3,w0,w1],[w51,w2,w3,w0,w4,w1],[w2,w3,w80,w0,w4,w1],[w2,w3,w0,w4,w1,w493]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 27) (nx := s33_x_5) (decHints s33_P 366 [0x21b600800b350310,0x2b00e103e10220,0x6226003553ac110b,0x82b7b95b84b6ba88,0x1b693b0e908800ea,0x28b69646769c8b00,0xe090bb09b70ab40e,0x1303b90047074742,0x105dc06225a5850e,0x353535353532e133,0x75453c5a5131740,0x6ba07447be1054c,0x8030011009b70c40,0xe00e3cc600e200a0,0x19e3131003303530,0xb0e400aa01e4be1a,0xc06226113553180a,0xb80e181e1aa100be,0x6c6964676121bb94,0xe1eb8e101b6fc8c0,0x1005b90047074741,0x600e2005c0803053,0xb0101e1eb8b2e17c,0x30d0531e01012e07,0xdb600e20080a0030,0xc4753009090e0800,0x4855a0301e35151b,0x3325267]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 12 = s33_d_6.length := rfl
def s33_d_7:=[[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 12) (nx := s33_x_6) (decHints s33_P 40 [0xb21817b16b3b15b3,0x2a38310b1ab12219,0x1b8bb1e24b3db31e,0x22b1e28]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def stop_T : Nat := 2533115563663158954
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,16,20),(3,2,10),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18374966859414961920,9,[0,5,2,4,1],false) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,8,[5,3,0,2,4],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446744069414584320,8,[1,4,2,3,0],true) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (252645135,6,[0,3,4,1],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (57421771435671756,6,[0,5,4,2],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966855136706560,6,[1,4,2,0],true) := mkSlice (w := 40) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (280375465148160,6,[0,1,5,2],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4919131752989213764,5,[5,3,2,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (361700864190383365,5,[5,4,3,1],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (6124988953138320640,5,[5,1,2,4],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4222189076152335,5,[5,4,0,1],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1080880403494997760,5,[0,5,4,1],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (17294086455919964160,5,[0,5,4,1],false) := mkSlice (w := 12) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (264913582878960,5,[3,0,1,5],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1431655765,5,[1,3,2,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3435973836,5,[0,3,2,4],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14757395255531667456,5,[4,2,0,3],true) := mkSlice (w := 34) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (17361641477096079360,5,[3,0,4,1],false) := mkSlice (w := 36) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (16711935,5,[0,2,4,1],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (281470681743360,5,[2,1,0,3],true) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (225176545447116,5,[3,0,5,2],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (4294901760,4,[1,2,3,0],true) := mkSlice (w := 16) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (13889313184910721216,4,[3,0,5,4],false) := mkSlice (w := 6) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1095216660735,4,[0,5,1,2],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (71777214277877760,4,[1,2,4,0],true) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (18446462598732840960,4,[1,2,3,0],true) := mkSlice (w := 48) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (289360691352306692,4,[5,4,3],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (360293467831665920,4,[5,4,1],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3377751260921868,4,[5,4,0],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (263882790727680,4,[0,1,5],false) := mkSlice (w := 12) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1145324612,4,[3,2,4],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (84215045,4,[4,3,1],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (13369548,4,[0,2,4],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (983055,4,[0,4,1],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (17294086451893370880,4,[0,4,1],false) := mkSlice (w := 44) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (264913582817280,4,[3,0,1],false) := mkSlice (w := 36) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (280375465082880,4,[2,1,0],true) := mkSlice (w := 40) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (16711680,3,[1,2,0],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (211930866303168,3,[3,0,5],false) := mkSlice (w := 6) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (876173328588,3,[0,5,2],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (4919131751843889152,3,[4,2,3],true) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (6124988951712235520,3,[4,2,1],true) := mkSlice (w := 40) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (71776119061217280,3,[1,2,0],true) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(18374966859414961920,9,[0,5,2,4,1],false),(14757395258967641292,8,[5,3,0,2,4],false),(18446744069414584320,8,[1,4,2,3,0],true),(252645135,6,[0,3,4,1],false),(57421771435671756,6,[0,5,4,2],false),(18374966855136706560,6,[1,4,2,0],true),(280375465148160,6,[0,1,5,2],false),(4919131752989213764,5,[5,3,2,4],false),(361700864190383365,5,[5,4,3,1],false),(6124988953138320640,5,[5,1,2,4],false),(4222189076152335,5,[5,4,0,1],false),(1080880403494997760,5,[0,5,4,1],false),(17294086455919964160,5,[0,5,4,1],false),(264913582878960,5,[3,0,1,5],false),(1431655765,5,[1,3,2,4],false),(3435973836,5,[0,3,2,4],false),(14757395255531667456,5,[4,2,0,3],true),(17361641477096079360,5,[3,0,4,1],false),(16711935,5,[0,2,4,1],false),(281470681743360,5,[2,1,0,3],true),(225176545447116,5,[3,0,5,2],false),(4294901760,4,[1,2,3,0],true),(13889313184910721216,4,[3,0,5,4],false),(1095216660735,4,[0,5,1,2],false),(71777214277877760,4,[1,2,4,0],true),(18446462598732840960,4,[1,2,3,0],true),(289360691352306692,4,[5,4,3],false),(360293467831665920,4,[5,4,1],false),(3377751260921868,4,[5,4,0],false),(263882790727680,4,[0,1,5],false),(1145324612,4,[3,2,4],false),(84215045,4,[4,3,1],false),(202116108,4,[0,3,4],false),(1426085120,4,[1,2,4],false),(13369548,4,[0,2,4],false),(983055,4,[0,4,1],false),(17294086451893370880,4,[0,4,1],false),(264913582817280,4,[3,0,1],false),(280375465082880,4,[2,1,0],true),(16711680,3,[1,2,0],true),(211930866303168,3,[3,0,5],false),(876173328588,3,[0,5,2],false),(4919131751843889152,3,[4,2,3],true),(6124988951712235520,3,[4,2,1],true),(71776119061217280,3,[1,2,0],true)]
set_option maxHeartbeats 0 in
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(6,[]),(8,[]),(13,[]),(3,[]),(14,[]),(30,[]),(26,[]),(4,[]),(15,[]),(10,[]),(18,[]),(20,[]),(1,[]),(5,[]),(9,[]),(12,[]),(21,[]),(2,[]),(39,[]),(29,[]),(0,[]),(17,[]),(16,[]),(32,[]),(31,[]),(19,[]),(23,[]),(35,[]),(6,[(1,0,1)]),(22,[]),(42,[]),(28,[]),(26,[(1,0,1)]),(4,[(1,1,2)]),(11,[]),(33,[]),(36,[]),(1,[(1,2,4)]),(40,[]),(41,[]),(27,[]),(34,[]),(37,[]),(25,[]),(1,[(1,0,4)]),(20,[(1,0,1)]),(24,[]),(2,[(0,0,3),(1,4,5)]),(2,[(2,3,4)]),(2,[(0,0,3)]),(2,[(2,0,1)]),(44,[]),(1,[(1,3,4)]),(4,[(1,0,2)]),(2,[(1,1,4)]),(6,[(0,0,1)]),(38,[]),(0,[(1,0,3)]),(30,[(3,1,2)]),(0,[(2,1,3)]),(2,[(2,0,4)]),(0,[(1,0,4)]),(4,[(2,0,2)]),(1,[(1,2,4),(1,1,2)]),(2,[(0,4,0),(0,0,3),(1,4,6)]),(0,[(1,2,3)]),(2,[(0,0,3),(0,0,4)]),(2,[(1,4,1),(0,0,5)]),(2,[(0,0,3),(1,4,5),(2,6,1)]),(31,[(0,1,2)]),(2,[(0,0,4)]),(2,[(3,1,4)]),(0,[(1,1,3)]),(2,[(0,0,1)]),(6,[(3,0,1)]),(0,[(2,0,2)]),(0,[(2,0,3)]),(2,[(2,2,4)]),(1,[(1,0,4),(1,1,2)]),(2,[(3,4,0),(0,5,3)]),(2,[(0,0,3),(1,4,5),(0,6,1)]),(0,[(3,0,4)]),(1,[(1,1,2)]),(0,[(1,0,3),(1,0,4)]),(2,[(0,4,0),(3,5,3)]),(2,[(2,0,1),(2,3,4)]),(2,[(3,4,3),(3,5,0)]),(0,[(1,0,2)]),(1,[(2,0,4)]),(0,[(1,2,3),(3,0,5)]),(1,[(1,2,1),(1,5,4)]),(3,[(1,0,2)]),(40,[(0,1,2)]),(0,[(1,1,3),(1,0,4)]),(1,[(1,3,4),(3,2,5)]),(2,[(3,4,2),(0,0,3),(1,4,6)]),(0,[(0,0,4)]),(2,[(0,0,2)]),(2,[(0,2,4)]),(40,[(2,0,1)]),(0,[(1,0,4),(1,5,3)]),(0,[(1,0,4),(2,5,3)]),(0,[(1,1,3),(0,0,4)]),(0,[(1,0,4),(2,5,3),(1,3,1)]),(1,[(1,2,1),(2,5,4),(1,4,0)]),(0,[(0,0,4),(1,5,3)]),(0,[(1,0,3),(0,4,5)]),(0,[(1,3,4),(0,0,4)]),(1,[(1,2,1),(2,5,4)]),(2,[(0,0,3),(2,2,4)]),(2,[(0,0,3),(3,5,2)]),(2,[(2,0,1),(2,2,4)]),(2,[(3,4,2),(3,5,0)]),(0,[(1,0,3),(1,0,4),(0,4,5)]),(43,[]),(0,[(0,0,2)]),(29,[(0,0,2)]),(30,[(1,0,1)]),(32,[(1,0,2)]),(0,[(1,1,3),(0,0,2)]),(0,[(2,0,2),(3,5,1)]),(2,[(0,0,1),(2,3,4)]),(2,[(2,2,4),(2,3,4)]),(2,[(2,4,1),(3,5,3)]),(4,[(1,1,2),(2,0,2)]),(1,[(1,3,4),(3,2,5),(1,6,0)]),(0,[(0,0,1)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(2,2,3)]),(0,[(3,0,1)]),(0,[(3,0,2)]),(0,[(3,2,4)]),(6,[(2,0,1)]),(20,[(3,1,2)]),(21,[(2,1,3)]),(28,[(2,1,2)]),(31,[(3,0,2)]),(32,[(1,0,1)]),(0,[(0,0,1),(1,5,3)]),(0,[(0,0,2),(1,5,3)]),(0,[(1,0,4),(1,5,2)]),(0,[(1,1,3),(3,0,2)]),(0,[(1,1,3),(3,0,4)]),(0,[(1,2,3),(0,4,5)]),(0,[(1,2,3),(3,0,2)]),(0,[(2,0,3),(1,0,4)]),(0,[(2,1,3),(1,0,4)]),(0,[(3,0,1),(1,5,3)]),(0,[(3,0,2),(1,5,3)]),(0,[(3,0,2),(3,5,1)]),(0,[(3,0,4),(2,5,3)]),(2,[(0,0,2),(2,3,4)]),(2,[(0,4,2),(1,5,1)]),(2,[(0,4,2),(3,5,3)]),(6,[(1,0,1),(0,0,1)]),(0,[(0,0,2),(1,0,4),(1,6,2)]),(0,[(0,0,2),(1,5,3),(1,3,1)]),(0,[(1,0,3),(1,0,4),(2,6,3)]),(0,[(1,0,4),(1,5,3),(3,0,6)]),(0,[(3,0,2),(1,3,1),(3,5,6)]),(0,[(3,0,2),(1,5,3),(1,6,1)]),(0,[(3,0,2),(3,5,1),(1,6,3)]),(0,[(3,0,4),(2,5,3),(3,6,4)]),(1,[(1,2,4),(1,2,1),(2,6,4)]),(2,[(3,4,2),(3,5,0),(0,0,3)]),(2,[(3,4,2),(3,5,0),(2,0,1)]),(0,[(0,1,4)]),(0,[(0,2,4)]),(0,[(3,3,4)]),(3,[(3,2,3)]),(21,[(0,0,3)]),(30,[(1,0,2)]),(32,[(3,0,2)]),(0,[(0,4,1),(1,5,3)]),(0,[(0,4,2),(1,5,3)]),(0,[(1,0,2),(0,0,2)]),(0,[(1,0,3),(0,0,2)]),(0,[(1,0,3),(2,4,5)]),(0,[(1,0,3),(3,0,2)]),(0,[(1,0,3),(3,3,4)]),(0,[(1,0,4),(0,0,1)]),(0,[(1,0,4),(0,0,2)]),(0,[(1,0,4),(2,5,2)]),(0,[(1,0,4),(3,0,1)]),(0,[(1,0,4),(3,0,2)]),(0,[(1,1,3),(0,2,4)]),(0,[(1,1,3),(3,3,4)]),(0,[(1,2,3),(1,0,4)]),(0,[(1,2,3),(3,3,4)]),(0,[(1,2,4),(1,0,4)]),(0,[(1,3,4),(1,0,4)]),(0,[(2,0,2),(3,0,2)]),(0,[(2,0,2),(3,5,4)]),(0,[(2,0,3),(3,5,4)]),(0,[(2,4,2),(1,5,0)]),(0,[(2,4,2),(3,5,0)]),(0,[(2,4,3),(1,5,0)]),(0,[(2,4,3),(2,5,0)]),(0,[(3,2,1),(1,5,0)]),(0,[(3,2,1),(3,5,0)]),(2,[(0,0,2),(1,4,5)]),(2,[(3,4,2),(0,5,0)]),(0,[(0,0,1),(1,0,4),(3,5,6)]),(0,[(0,0,1),(1,5,3),(1,0,4)]),(0,[(0,0,2),(1,0,2),(3,5,6)]),(0,[(0,0,2),(1,0,4),(1,6,3)]),(0,[(0,0,2),(1,0,4),(2,6,3)]),(0,[(0,0,2),(1,0,4),(3,5,6)]),(0,[(0,0,2),(1,5,3),(1,0,4)]),(0,[(1,0,3),(2,4,3),(0,4,5)]),(0,[(1,0,4),(1,2,3),(0,4,6)]),(0,[(1,0,4),(1,2,3),(0,5,6)]),(0,[(1,0,4),(1,2,3),(3,0,6)]),(0,[(1,0,4),(1,2,3),(3,5,6)]),(0,[(1,0,4),(1,4,3),(2,5,3)]),(0,[(1,0,4),(1,5,3),(2,5,3)]),(0,[(1,0,4),(2,5,3),(1,2,3)]),(0,[(1,1,3),(1,0,4),(0,0,2)]),(0,[(1,1,3),(1,0,4),(3,0,2)]),(0,[(1,2,3),(1,0,4),(3,0,2)]),(0,[(1,2,3),(3,0,5),(3,6,1)]),(0,[(1,2,3),(3,0,5),(3,6,4)]),(0,[(2,0,3),(1,0,4),(3,5,6)]),(0,[(2,4,3),(2,5,0),(1,3,1)]),(0,[(3,0,1),(1,5,3),(1,0,4)]),(0,[(3,0,2),(1,0,4),(1,6,3)]),(0,[(3,0,2),(1,0,4),(2,6,2)]),(0,[(3,0,2),(1,0,4),(2,6,3)]),(0,[(3,0,2),(1,5,3),(1,0,4)]),(0,[(3,0,2),(3,5,1),(1,0,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,10,11,15,24,29,34,35,40,43,45,46,49,50,56,61],[2,8,28,31,38,39,44,47,51,52,54,58,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,1024,2048,32768,16777216,536870912,17179869184,34359738368,1099511627776,8796093022208,35184372088832,70368744177664,562949953421312,1125899906842624,72057594037927936,2305843009213693952]
def stop_QM : List Nat := [4,256,268435456,2147483648,274877906944,549755813888,17592186044416,140737488355328,2251799813685248,4503599627370496,18014398509481984,288230376151711744,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 232 232 8191 16 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,32772]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,6,3,2,7,4,5,19,8,12,17,11,10,20,14],[16,15,25,22,24,29,34,33,31,28,27,23,26,38,32,40],[43,13,46,18,37,39,45,48,36,49,50,52,53,21,51,30],[55,54,56,234,64,35,59,232,238,60,65,69,237,242,247,258],[41,61,67,235,236,42,58,62,63,68,75,233,245,246,249,250],[252,256,243,251,253,254,263,349,70,240,244,257,269,272,275,281],[321,348,363,57,66,71,72,239,241,248,255,259,262,265,267,270],[292,294,295,298,317,322,341,354,361,366,369,552,74,79,260,266],[268,271,276,277,282,283,289,291,297,301,302,308,311,313,319,346],[350,351,372,406,9,76,77,78,80,81,83,95,264,273,274,278],[280,284,285,286,288,296,299,300,320,323,324,333,336,342,347,352],[355,356,362,364,368,370,85,86,87,91,93,261,279,303,305,310],[312,318,325,328,329,330,331,334,338,339,344,345,360,365,367,373],[375,376,378,405,407,416,430,432,433,44,73,82,88,89,90,105],[287,290,293,307,314,326,327,332,335,343,357,371,374,377,385,389],[392,393,402,409,412,415,418,424,426,428,429,431,434,435,436,437],[440,441,445,449,452,453,455,463,466,489,504]]
def stop_d_3:=[[w22,w29,w89,w0],[w226,w6,w0,w8],[w376,w3,w6,w1],[w29,w19,w6,w1],[w252,w6,w0,w8],[w74,w6,w38,w8],[w3,w6,w55,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 3 [0x460df460df2]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 7 = stop_d_3.length := rfl
def stop_d_4:=[[w11,w2,w29,w19,w4],[w22,w14,w89,w0,w8],[w22,w14,w89,w13,w5],[w22,w20,w89,w0,w5],[w22,w21,w89,w0,w8],[w22,w2,w3,w0,w192],[w22,w29,w3,w6,w0],[w22,w428,w6,w0,w5],[w40,w29,w3,w6,w1],[w222,w23,w6,w0,w5],[w225,w14,w6,w1,w5],[w336,w6,w0,w1,w5],[w226,w6,w0,w1,w5],[w14,w253,w6,w1,w5],[w14,w151,w6,w1,w5],[w14,w19,w6,w1,w8],[w14,w257,w6,w1,w5],[w14,w3,w6,w192,w1],[w349,w3,w6,w1,w5],[w235,w151,w6,w1,w5],[w95,w89,w6,w1,w5],[w95,w401,w6,w1,w5],[w95,w3,w6,w1,w162],[w95,w3,w6,w1,w506],[w95,w3,w6,w1,w8],[w144,w29,w6,w0,w1],[w2,w29,w7,w19,w1],[w387,w3,w6,w55,w1],[w60,w3,w6,w55,w1],[w29,w89,w6,w0,w1],[w29,w3,w31,w6,w0],[w29,w3,w6,w1,w13],[w391,w3,w6,w0,w1],[w252,w6,w0,w1,w5],[w399,w6,w0,w1,w5],[w89,w6,w0,w1,w68],[w89,w6,w0,w39,w8],[w74,w6,w0,w8],[w74,w6,w38,w1,w5],[w3,w31,w6,w0,w68],[w3,w262,w6,w0,w8],[w3,w6,w439,w0,w1],[w3,w6,w55,w91,w5],[w3,w6,w38,w39,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 32 [0x460df9c8dcdcdf7f,0xd80f8d5b8d80f01f,0xe90f280fcd9cddd,0x60df88cb10f2201f,0x10f90fdd10f4]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 44 = stop_d_4.length := rfl
def stop_d_5:=[[w93,w11,w2,w29,w3,w4],[w205,w14,w3,w6,w1,w5],[w11,w14,w2,w19,w4,w8],[w11,w144,w2,w29,w0,w4],[w11,w2,w29,w3,w4,w13],[w209,w2,w3,w98,w0,w8],[w22,w40,w14,w3,w1,w5],[w22,w40,w2,w3,w0,w8],[w22,w104,w12,w6,w0,w5],[w22,w14,w3,w6,w0,w8],[w22,w14,w3,w6,w13,w5],[w22,w16,w12,w6,w0,w5],[w22,w94,w3,w6,w0,w5],[w22,w20,w3,w6,w0,w5],[w22,w12,w2,w7,w0,w8],[w22,w12,w2,w6,w0,w8],[w22,w12,w7,w6,w0,w8],[w22,w21,w3,w6,w0,w8],[w22,w2,w3,w6,w0,w8],[w22,w2,w3,w0,w37,w8],[w22,w2,w3,w0,w38,w8],[w22,w2,w3,w38,w13,w5],[w22,w41,w3,w6,w0,w5],[w211,w2,w3,w6,w0,w8],[w17,w20,w3,w6,w0,w1],[w17,w47,w2,w7,w0,w1],[w17,w2,w19,w6,w0,w1],[w17,w23,w6,w0,w1],[w168,w23,w6,w0,w1,w5],[w40,w14,w3,w6,w1,w162],[w40,w14,w3,w6,w1,w8],[w40,w14,w3,w1,w48,w5],[w40,w95,w3,w6,w1,w5],[w40,w23,w6,w0,w1,w5],[w329,w2,w3,w6,w0,w1],[w42,w23,w6,w0,w1,w5],[w219,w14,w3,w6,w1,w5],[w220,w2,w255,w3,w4,w1],[w72,w60,w3,w6,w0,w1],[w222,w3,w6,w0,w9,w5],[w223,w2,w7,w3,w0,w5],[w223,w2,w3,w6,w0,w5],[w225,w2,w6,w0,w1,w5],[w227,w12,w7,w0,w1,w5],[w138,w12,w6,w0,w1,w5],[w139,w12,w6,w0,w1,w5],[w63,w19,w6,w0,w1,w5],[w140,w3,w6,w0,w1,w504],[w140,w3,w6,w0,w1,w8],[w140,w3,w6,w38,w1,w5],[w14,w2,w7,w19,w1,w8],[w14,w19,w6,w1,w13,w5],[w14,w19,w6,w1,w5],[w14,w3,w31,w6,w0,w8],[w14,w3,w31,w6,w13,w5],[w14,w3,w127,w6,w1,w5],[w14,w3,w6,w269,w1,w5],[w14,w3,w6,w55,w1,w5],[w14,w3,w6,w1,w282,w5],[w14,w3,w6,w1,w13,w8],[w234,w3,w6,w0,w1,w5],[w235,w3,w6,w55,w1,w5],[w10,w2,w29,w3,w1,w13],[w94,w12,w6,w0,w1,w5],[w20,w47,w6,w0,w1,w5],[w20,w87,w3,w6,w0,w1],[w20,w19,w6,w0,w1,w5],[w20,w3,w31,w6,w0,w5],[w20,w3,w6,w0,w1,w102],[w20,w3,w6,w0,w1,w8],[w238,w3,w6,w0,w1,w5],[w64,w3,w6,w55,w1,w5],[w95,w3,w6,w38,w1,w5],[w95,w3,w6,w1,w5],[w360,w3,w6,w0,w1,w5],[w363,w2,w7,w0,w1,w5],[w366,w2,w6,w0,w1,w5],[w84,w2,w7,w0,w1,w290],[w84,w2,w7,w0,w1,w8],[w84,w7,w6,w0,w1,w5],[w367,w2,w7,w0,w1,w5],[w12,w2,w31,w6,w0,w8],[w12,w2,w6,w55,w1,w5],[w12,w180,w7,w0,w1,w5],[w12,w251,w6,w0,w1,w5],[w12,w124,w6,w0,w1,w5],[w12,w7,w187,w0,w1,w5],[w12,w7,w31,w6,w0,w8],[w12,w7,w6,w55,w1,w5],[w12,w7,w188,w0,w1,w5],[w12,w154,w6,w0,w1,w5],[w47,w2,w87,w7,w0,w1],[w47,w2,w7,w0,w1,w102],[w47,w2,w7,w0,w1,w8],[w47,w7,w6,w0,w1,w5],[w85,w41,w6,w0,w1,w5],[w85,w7,w6,w0,w1,w5],[w144,w2,w29,w7,w0,w1],[w372,w2,w6,w0,w1,w5],[w21,w3,w31,w6,w0,w8],[w21,w3,w6,w267,w1,w5],[w21,w3,w6,w55,w1,w5],[w21,w3,w6,w38,w1,w8],[w245,w2,w29,w3,w4,w1],[w245,w2,w3,w4,w1],[w123,w3,w6,w55,w1,w5],[w66,w3,w6,w55,w1,w5],[w2,w29,w7,w3,w1,w13],[w2,w29,w19,w3,w4,w1],[w2,w29,w3,w4,w9,w13],[w2,w7,w74,w0,w8],[w2,w253,w6,w0,w1,w5],[w2,w151,w6,w0,w1,w5],[w2,w151,w6,w55,w1,w5],[w2,w23,w6,w0,w1,w8],[w2,w19,w6,w0,w1,w8],[w2,w19,w6,w37,w1,w5],[w2,w19,w6,w38,w1,w5],[w2,w257,w6,w0,w1,w5],[w2,w3,w127,w37,w1,w5],[w2,w3,w127,w38,w1,w5],[w2,w3,w6,w0,w192,w1],[w248,w3,w6,w0,w1,w162],[w116,w3,w6,w1,w13,w5],[w180,w3,w6,w0,w1,w5],[w60,w3,w31,w6,w0,w1],[w29,w3,w6,w0,w1],[w390,w3,w6,w0,w1,w5],[w400,w6,w0,w1,w9,w5],[w74,w6,w0,w1,w5],[w153,w6,w0,w1,w5],[w23,w31,w6,w0,w9,w5],[w23,w263,w6,w0,w1,w5],[w23,w6,w0,w37,w1,w5],[w23,w6,w0,w196,w1,w5],[w23,w6,w0,w38,w1,w5],[w23,w6,w0,w1,w8],[w3,w31,w6,w0,w36,w5],[w3,w31,w6,w0,w90,w5],[w3,w31,w6,w0,w39,w5],[w3,w31,w6,w0,w91,w5],[w3,w262,w6,w0,w1,w5],[w3,w434,w6,w0,w1,w5],[w3,w6,w0,w448,w1,w5],[w3,w6,w0,w464,w1,w5],[w3,w6,w0,w1,w68],[w3,w6,w0,w39,w8],[w3,w6,w38,w1,w39,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 44) (nx := stop_x_4) (decHints stop_P 276 [0x5b2e2f41ff7fcddb,0x3bcdf7f7a0dfcdac,0xd01fdd810f8880df,0xf8d70dfab80fc2f8,0x2b80df823b0eab90,0xf5b2a1f20d4ca0f8,0xb880df3be1f31f61,0xd3b3c20d5beba1f5,0xfdc220d0b85b8220,0xf81b22eb820fabd2,0x1e530f40f5eb5216,0x3fb80df30f20f11f,0xb1f25b21f34f11f1,0xe285281f03f230f,0xf551febf2f591feb,0x5b4c4c1e2022eb61,0x2f06a0df02f21e4c,0xe7b632f61f5b41f2,0xf40fb1f36f1edb1,0x22881e212f826cd4,0xf281f21f5b11f88,0xb5be2f5b3c5b3c83,0x26f5b5b10f3b31f5,0xfebcb02f534f64f2,0xecbebcb08f22060d,0xebb1fdd13fe1feb0,0x212f28543ff1f23f,0xe520d20d71f44f2,0xbbbb0e3c99d2f282,0x522887c887c2827c,0x2f23f236fdb52eb8,0x64f280e233f244f2,0x2f82254f2288eb88,0xe822feb32f28221,0x32f43f22]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 148 = stop_d_5.length := by decide +kernel
def stop_d_6_0:=[[w93,w11,w14,w2,w3,w4,w8],[w205,w2,w3,w6,w0,w1,w5],[w206,w2,w3,w0,w4,w8],[w26,w3,w6,w0,w1,w8],[w11,w17,w20,w2,w3,w0,w4],[w11,w42,w2,w23,w0,w4,w5],[w11,w14,w2,w19,w4,w1,w5],[w11,w14,w2,w19,w4,w13,w5],[w11,w14,w2,w3,w4,w13,w8],[w11,w20,w2,w87,w3,w0,w4],[w11,w20,w2,w19,w0,w4,w5],[w11,w20,w2,w3,w0,w4,w102],[w11,w20,w2,w3,w0,w4,w8],[w11,w85,w2,w41,w0,w4,w5],[w11,w65,w2,w0,w4,w1,w8],[w11,w65,w2,w0,w4,w8],[w11,w177,w3,w0,w4,w8],[w11,w2,w115,w3,w0,w4,w8],[w11,w2,w116,w3,w4,w13,w5],[w11,w2,w29,w3,w0,w4],[w11,w2,w29,w3,w0,w4,w1],[w11,w2,w105,w0,w4,w8],[w11,w2,w23,w0,w4,w8],[w11,w2,w19,w0,w4,w8],[w11,w2,w3,w0,w129,w4],[w11,w2,w3,w0,w4,w68],[w11,w2,w3,w0,w4,w135],[w11,w115,w3,w0,w4,w8],[w209,w2,w3,w98,w0,w1,w5],[w22,w17,w2,w3,w6,w0,w1],[w22,w40,w2,w3,w0,w1,w5],[w22,w30,w2,w7,w3,w0,w5],[w22,w30,w2,w3,w6,w0,w5],[w22,w72,w2,w7,w3,w0,w5],[w22,w72,w2,w3,w6,w0,w5],[w22,w104,w2,w3,w6,w0,w5],[w22,w14,w3,w6,w0,w1,w5],[w22,w16,w2,w7,w3,w0,w5],[w22,w16,w2,w3,w6,w0,w5],[w22,w12,w2,w7,w0,w1,w5],[w22,w12,w2,w6,w0,w1,w5],[w22,w12,w7,w6,w0,w1,w5],[w22,w21,w3,w6,w0,w1,w5],[w22,w2,w7,w3,w6,w0,w8],[w22,w2,w7,w3,w0,w8],[w22,w2,w3,w6,w0,w1,w5],[w22,w2,w3,w6,w0,w1,w8],[w22,w2,w3,w6,w0,w9,w5],[w22,w2,w3,w6,w0,w50,w5],[w22,w2,w3,w6,w0,w48,w5],[w22,w2,w3,w6,w0,w13,w5],[w22,w2,w3,w6,w0,w8],[w22,w2,w3,w0,w37,w1,w5],[w22,w2,w3,w0,w38,w1,w5],[w22,w3,w6,w0,w9,w5],[w211,w2,w3,w6,w0,w1,w5],[w17,w40,w2,w3,w6,w0,w1],[w17,w63,w2,w3,w0,w4,w1],[w17,w25,w2,w19,w0,w4,w1],[w17,w10,w2,w19,w3,w0,w1],[w17,w20,w2,w7,w3,w0,w1],[w17,w12,w2,w7,w0,w1,w50],[w17,w12,w7,w6,w0,w1],[w17,w47,w2,w3,w0,w4,w1],[w17,w70,w2,w3,w0,w1,w13],[w17,w2,w7,w23,w0,w1],[w17,w2,w7,w19,w0,w1],[w17,w2,w3,w6,w0,w38,w1],[w17,w2,w3,w6,w0,w1,w50],[w17,w2,w3,w6,w0,w1,w48],[w17,w2,w3,w6,w0,w1,w13],[w17,w3,w6,w0,w1,w9],[w33,w2,w29,w3,w4,w1],[w168,w2,w7,w23,w0,w1,w5],[w58,w2,w29,w3,w4,w1],[w40,w14,w3,w6,w1,w5],[w40,w12,w7,w6,w0,w1,w5],[w40,w2,w3,w6,w0,w449,w1],[w40,w2,w3,w6,w0,w1,w162],[w40,w2,w3,w6,w0,w1,w8],[w40,w2,w3,w6,w37,w1,w5],[w40,w2,w3,w6,w38,w1,w5],[w40,w2,w3,w0,w1,w48,w5],[w40,w248,w3,w6,w0,w1,w5],[w40,w3,w6,w0,w1,w9,w5],[w30,w12,w7,w6,w0,w1,w5],[w42,w2,w60,w3,w4,w1],[w42,w2,w7,w23,w0,w1,w5],[w42,w2,w3,w4,w1,w287],[w42,w3,w6,w0,w1,w9,w5],[w169,w12,w2,w7,w0,w1,w5],[w169,w2,w3,w6,w0,w1,w5],[w219,w2,w3,w6,w0,w1,w5],[w220,w2,w3,w4,w1,w68],[w333,w2,w3,w4,w1,w5],[w72,w14,w3,w6,w0,w1,w5],[w72,w64,w3,w6,w0,w1,w5],[w72,w12,w2,w6,w0,w1,w5],[w72,w12,w7,w6,w0,w1,w5],[w72,w21,w3,w6,w0,w1,w5],[w72,w66,w3,w6,w0,w1,w5],[w221,w2,w7,w3,w0,w1,w5],[w221,w2,w3,w6,w0,w1,w5],[w114,w12,w7,w0,w1,w8],[w114,w7,w23,w0,w1,w5],[w227,w2,w7,w3,w0,w1,w5],[w119,w10,w3,w0,w1,w8],[w137,w2,w7,w19,w1,w5],[w338,w2,w7,w3,w0,w1,w5],[w104,w12,w2,w6,w0,w1,w5],[w104,w12,w6,w0,w1,w5],[w138,w12,w2,w7,w0,w1,w5],[w138,w2,w3,w6,w0,w1,w5],[w139,w12,w2,w7,w0,w1,w5],[w139,w2,w3,w6,w0,w1,w5],[w343,w2,w29,w3,w0,w4,w1],[w171,w85,w2,w0,w4,w1,w5],[w54,w12,w2,w0,w1,w8],[w54,w43,w2,w0,w1,w5],[w54,w2,w23,w0,w1,w5],[w54,w2,w19,w0,w1,w5],[w344,w3,w6,w0,w1,w5],[w63,w47,w2,w0,w4,w1,w5],[w63,w2,w87,w3,w0,w4,w1],[w63,w2,w393,w3,w0,w4,w1],[w63,w2,w7,w19,w0,w1,w5],[w63,w2,w3,w0,w4,w1,w503],[w63,w2,w3,w0,w4,w1,w102],[w63,w2,w3,w0,w4,w1,w8],[w25,w70,w2,w0,w1,w8],[w25,w85,w41,w0,w4,w1,w5],[w25,w2,w23,w0,w4,w1,w8],[w25,w2,w19,w0,w4,w1,w8],[w140,w3,w6,w0,w1,w5],[w14,w10,w2,w3,w1,w13,w8],[w14,w2,w7,w19,w1,w13,w5],[w14,w2,w7,w19,w1,w5],[w14,w2,w7,w3,w1,w13,w8],[w14,w2,w19,w3,w4,w1,w8],[w14,w2,w3,w129,w4,w1],[w14,w2,w3,w4,w9,w13,w8],[w14,w3,w31,w6,w0,w1,w5],[w14,w3,w6,w0,w1,w48,w5],[w14,w3,w6,w0,w1,w8],[w14,w3,w6,w1,w13,w5],[w14,w3,w195,w4,w1,w9,w5],[w234,w2,w7,w3,w0,w1,w5],[w236,w2,w386,w3,w0,w4,w1],[w10,w20,w2,w3,w0,w1,w102],[w10,w20,w2,w3,w0,w1,w8],[w10,w2,w116,w3,w1,w13,w5],[w10,w2,w29,w3,w0,w1],[w10,w2,w23,w3,w0,w1,w8],[w10,w2,w19,w3,w0,w1,w8],[w10,w2,w3,w0,w129,w1],[w10,w2,w3,w0,w1,w68],[w10,w2,w3,w0,w1,w135],[w10,w2,w3,w0,w39,w8],[w10,w2,w3,w0,w285,w8],[w10,w3,w117,w0,w1,w8],[w16,w12,w7,w6,w0,w1,w5],[w16,w12,w6,w0,w1,w5],[w142,w2,w3,w0,w4,w1,w505],[w142,w2,w3,w0,w4,w1,w8],[w94,w12,w2,w7,w0,w1,w5],[w94,w2,w3,w6,w0,w1,w5],[w94,w2,w3,w0,w37,w1,w5],[w94,w3,w6,w0,w1,w48,w5],[w94,w3,w6,w0,w1,w5],[w20,w47,w2,w7,w0,w1,w5],[w20,w2,w87,w7,w3,w0,w1],[w20,w2,w87,w34,w3,w0,w4],[w20,w2,w116,w3,w4,w1,w5],[w20,w2,w7,w19,w0,w1,w5],[w20,w2,w7,w3,w0,w1,w102],[w20,w2,w7,w3,w0,w1,w8],[w20,w2,w3,w0,w4,w1,w68],[w20,w2,w3,w0,w4,w68,w13],[w20,w7,w3,w6,w0,w1,w5],[w20,w3,w6,w0,w1,w13,w5],[w20,w3,w6,w0,w1,w5],[w238,w2,w7,w3,w0,w1,w5],[w64,w3,w31,w6,w0,w1,w5],[w176,w2,w3,w4,w1,w8],[w83,w12,w7,w6,w0,w1,w5],[w365,w12,w2,w7,w0,w1,w5],[w84,w2,w7,w0,w1,w13,w5],[w84,w2,w7,w0,w1,w5],[w84,w2,w3,w0,w4,w1,w290],[w84,w2,w3,w0,w4,w1,w8],[w12,w2,w251,w7,w0,w1,w5],[w12,w2,w124,w7,w0,w1,w5],[w12,w2,w7,w186,w0,w1,w5],[w12,w2,w7,w154,w0,w1,w5],[w12,w2,w7,w6,w0,w1,w8],[w12,w2,w7,w0,w193,w1,w5],[w12,w2,w7,w0,w37,w1,w8],[w12,w2,w7,w0,w1,w62,w8],[w12,w2,w7,w0,w1,w9,w8],[w12,w2,w7,w0,w1,w50,w8],[w12,w2,w7,w0,w1,w48,w5],[w12,w2,w7,w0,w1,w13,w8],[w12,w2,w7,w0,w1,w203,w5],[w12,w2,w7,w37,w1,w13,w5],[w12,w2,w31,w6,w0,w1,w5],[w12,w2,w6,w0,w1,w50,w5],[w12,w2,w6,w0,w1,w48,w5],[w12,w2,w6,w0,w1,w8],[w12,w2,w0,w37,w1,w50,w5],[w12,w41,w7,w0,w1,w5],[w12,w7,w31,w6,w0,w1,w5],[w12,w7,w6,w0,w38,w1,w5],[w12,w7,w6,w0,w1,w62,w5],[w12,w7,w6,w0,w1,w9,w5],[w12,w7,w6,w0,w1,w48,w5],[w12,w7,w6,w0,w1,w13,w5],[w12,w7,w6,w0,w1,w8],[w47,w2,w87,w3,w0,w4,w1],[w47,w2,w7,w0,w1,w13,w5],[w47,w2,w7,w0,w1,w5],[w47,w2,w19,w0,w4,w1,w5],[w47,w2,w3,w0,w4,w1,w102],[w47,w2,w3,w0,w4,w1,w8],[w43,w2,w7,w6,w0,w1,w5],[w43,w2,w6,w0,w1,w5],[w70,w2,w3,w0,w1,w9,w8],[w70,w2,w3,w0,w1,w13,w8],[w85,w2,w41,w7,w0,w1,w5],[w85,w2,w7,w0,w1,w5],[w144,w2,w29,w3,w0,w4,w1],[w65,w2,w7,w0,w1,w8],[w65,w88,w0,w4,w1,w5],[w21,w3,w31,w6,w0,w1,w5],[w21,w3,w6,w0,w1,w48,w5],[w21,w3,w6,w0,w1,w8],[w21,w3,w6,w38,w1,w5],[w66,w3,w31,w6,w0,w1,w5],[w2,w116,w7,w3,w1,w13,w5],[w2,w180,w7,w3,w0,w1,w5],[w2,w60,w3,w157,w4,w1],[w2,w29,w7,w3,w0,w1],[w2,w29,w34,w3,w0,w4],[w2,w29,w3,w0,w4,w1,w9],[w2,w29,w3,w4,w1,w13],[w2,w124,w3,w6,w0,w1,w5],[w2,w181,w23,w0,w4,w1,w5],[w2,w125,w7,w0,w1,w50,w5],[w2,w125,w7,w0,w1,w8],[w2,w7,w404,w0,w132,w5],[w2,w7,w74,w0,w1,w5],[w2,w7,w153,w0,w1,w5],[w2,w7,w23,w6,w0,w1,w5],[w2,w7,w23,w0,w37,w1,w5],[w2,w7,w23,w0,w196,w1,w5],[w2,w7,w23,w0,w1,w8],[w2,w7,w256,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 148) (nx := stop_x_5) (decHints stop_P 1847 [0x2db55f009cdac8d2,0x3e26620b20b5b01f,0x2eb2fb0e20b0b20b,0x8ab8ab280e2ab828,0x8dacae9f1c7b220e,0x7d0b35c0c8d90fac,0xa0df66cbac0e1ac1,0x227a0df9bcbcb9b7,0xb20b2e237780b33,0xcd9b9b5ccbf7f3b3,0xb80fcbcb9bdb9b9b,0xbf7f1e9b070df9b9,0x112a9b90f5c28b67,0xb20b1e277a0ba0b,0xb0b20b87d11aa0b,0x83b8d3a0ba3110ba,0xb73db2e21e30b20b,0x2660b80b9b20b720,0x1b1e3220b0b20b1e,0xe30b20b2e23661b,0xf3b030e0b3b80b0b,0x855abab800f1b210,0xb00fa1f0dc2fdd0b,0x8ab00f826f0d22fa,0xe801f585abe1f00f,0xdd2f20fdd5e0df0,0x1fab09ab71f00f80,0x1f9030f71fd0f092,0xd0df85caf80e2fe,0x4af860dfe2f8131f,0x4af21f800f221188,0xab8904e881fab0e8,0xdf00abab881b241f,0xff1f0d0ff90df5a0,0xd0f9d0dff1f08d0d,0xfd0fad0df11f20f5,0x30f220eab4af8891,0xfd2f31f880e4af,0xf4afab0e860df00f,0x1e00fc2f51f00f00,0xb851f91fab581f85,0x5a0dff90df00ab8a,0x244ff2f5b82b01e8,0x70b83661c3beb21b,0x21ac61f802f22db8,0x7ca0f224c0e2bb0e,0x111e203f82a202f3,0x88119b3b22840fa8,0xe1fbeb2ab3bebeb,0x61f28ebab2ababfb,0xf81e2ab2282240f1,0x228eb1b1b8ab2203,0xdb8b17fdaf0e8b66,0x7bdb7b0e8b5c8b8b,0x1edb7b5c7b7b9c9c,0x669b8b9b8b34f20d,0x1e9beb9bcbcb8b9b,0x1f6af1e538f516f,0x4e0df2e522eb08f2,0xfdeb13fddb1f555b,0xebdb670df21b53c2,0x2bb5b08f2ebc3f5b,0x5c2f3b13f161dfdb,0x670df0555b2b1b05,0x3f505bb1f0b85b2b,0x23f20d59f85b51bc,0x40b8b3c2fd68f52f,0x5c33f20d1e50b0b4,0xf20d50b0b1e5440b,0xf5b20c90b31df533,0xf2db067f5b2db067,0xb7b8570df1e65b54,0xf0b5c570df84b4b0,0xb5c660b880b0b12,0x6f50f0553f335544,0xc02db43f2060df59,0xd4c2db93fa8f2dbd,0xb0761df4c2fda3f6,0xb5102db6b00d2db6,0x27d0df2db56b0824,0xd80220edb2e2bb0e,0x732f24b012822009,0x55b0e5771e21e7eb,0x93f024b5881b1b5e,0x99007cc31df92db0,0xf7c1b1b99227c7c2,0x20c0a07c7c3c3ce1,0x74fdb00874f680df,0x4f5b20c55b0680df,0xbf7f5b84fdb50088,0x12bb0bc0df9b68b8,0xdb0e2bbdbcbbb2bb,0xfb5fb0fb6b6b220e,0x6b6b9d082fb0020e,0x6b6b58280020e858,0xdf51e08855008858,0xe2f20df2880e5f20,0x522f20df20cc0df0,0xf7f0cf7f02f20df2,0x1b2262646f89c04b,0xb838122dbdb2bb22,0xf2880e542f51e070,0x2f51e01d0df0e218,0xc55a4f63f256f554,0xf22005566f3c3e53,0x1df94fc4fe8f9b94,0xb7b8b8b338d94f45,0x3f332322337717f8,0x4ffaff3f569f63bb,0x5876f86f2060df5b,0xb1f050f3e0df867f,0x22bb1bcb0eeb54f5,0x661df060df0eeb88,0xdf0ecbebcbcd0df,0xfd2f76f13febcb06,0xe522060dfebebc4,0xa4f1e5dd0df5557f,0x1f5af20f86f5566f,0x24bad022ebc4f550,0xb7beb74b74b4d53f,0xf0e7bcb7b7bebcbe,0xb63f0ecb7b77b70d,0x22772273b8188187,0x71b1b2271b773b7b,0xb2271b77887b8227,0x8770e83b221e71b1,0xb83b877882277227,0xb770e8cb7b7b83bc,0xdf0e7bcbcb11cbe,0x4c2fd9a3f96d2246,0xc0227c200999d07c,0x176627c71f7c004,0xb06b073ff0f4c20c,0x4c1b55f0f4c73f2d,0x1f4c0a0df0a0df80,0xfb29955006b0efbf,0xb4cfb4c0a0df22fb,0x5e6ff6f0fbfbf1ff,0xcd1fd4fe6f24ba6f,0xc5b583f89c50560,0x78f2e70dfc6f2f6f,0x75c67676ace4f24b,0x583f805529aaf95c,0xc6f25500995a6f0e,0xb6f0e56d0df22d4f,0x24b6b0061fe4f11f,0xb528fa7f2db4df4f,0x8b7b8b8b7b3e5f2d,0x323228b0e73b717f,0x4c20c004c2fd7c96,0x31df25b5b0080f0f,0xf48f5515f522d1f5,0xf7d48f76531df6d1,0x52f1093f1a0c31d,0xabb2bbab0a3f0115,0x1a17d3b98af0121f,0xb58f05b48f214cab,0xb59af7c904c93c55,0x5f6d073f0925f2d,0xbb2db2bbbb0e273f,0xdbdb30f25fdb27c2,0x2fd1f550e15a5522,0xc094caabd55a32f5,0x53c3c35f2fd5d6f7,0xc974f9abc90df99d,0x4f84f93c15f074f4,0xb7cbb22fdfd0ebb2,0xb22fdfde2f35ffdb,0x2110506f050e6f70,0x30302f78f55aaf52,0xfb916b078f3f6f8b,0xaf052ab20fb09900,0x6aa5588f5221100b,0x280f98f170df9b8b,0xeebcb9b6a0df112,0x49facac226a0df9b,0xdfb8f2db507f0bf0,0x6f0e206bfc0df231,0xdfdb0e279f82eb25,0x8febc8f2db0e2bd0,0x42f0e522dbeb31fb,0x55b71df38f031df5,0xe5d90df5d90dfeb,0x75f01bfebc8febeb,0x67f57fe5f2db5d8f,0xc59b9b550adb31df,0x661dfebcb3c3c553,0x8f9bdb0e9bcbebeb,0x9beb22e60df9b9b9,0xbcb9bdb0e9be8f2e,0xe9b5c9b5c5c9b22c,0x70df5c9b9b570df1,0xcb3f63f9c8b6b3f5,0xf5c9ce8f1e68b7b5,0xf66ebeb8b451df90,0xcb2210a1006b7c93,0x3bcb9ccbcb3b11cb,0x3b8558855883e522,0xd3f808882f881188,0x2227f282258113e0,0xd220e8113e077f80,0x96b08002820e5220,0x97f845fe3f5b29f9,0x8a8282aa8111e288,0x22858113e2001e28,0x2825229c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:=[[w2,w7,w19,w6,w0,w1,w5],[w2,w7,w19,w0,w1,w8],[w2,w7,w19,w27,w1,w5],[w2,w7,w19,w37,w1,w5],[w2,w7,w185,w0,w1,w5],[w2,w7,w3,w98,w0,w1,w8],[w2,w7,w3,w414,w0,w1,w5],[w2,w7,w3,w416,w0,w1],[w2,w7,w3,w423,w0,w1,w5],[w2,w7,w3,w425,w0,w1],[w2,w7,w3,w187,w0,w1,w5],[w2,w7,w3,w31,w6,w0,w8],[w2,w7,w3,w31,w0,w48,w5],[w2,w7,w3,w127,w0,w1,w5],[w2,w7,w3,w6,w55,w1,w5],[w2,w7,w3,w188,w0,w1,w5],[w2,w7,w3,w0,w129,w1],[w2,w7,w3,w0,w1,w68],[w2,w7,w3,w0,w1,w495],[w2,w7,w3,w0,w1,w496],[w2,w7,w3,w0,w1,w135],[w2,w7,w3,w0,w132,w8],[w2,w7,w3,w0,w132,w508],[w2,w7,w3,w0,w39,w8],[w2,w183,w3,w0,w1,w8],[w2,w34,w3,w0,w4,w68],[w2,w126,w3,w0,w4,w1,w507],[w2,w126,w3,w0,w4,w1,w8],[w2,w126,w3,w0,w4,w1,w291],[w2,w74,w3,w0,w4,w1,w8],[w2,w74,w3,w0,w4,w39,w8],[w2,w74,w3,w0,w4,w8],[w2,w23,w3,w0,w4,w13,w8],[w2,w23,w6,w0,w1,w9,w5],[w2,w23,w6,w0,w1,w5],[w2,w255,w3,w0,w4,w1,w68],[w2,w19,w3,w0,w4,w9,w8],[w2,w19,w6,w0,w1,w13,w5],[w2,w19,w6,w0,w1,w5],[w2,w3,w98,w0,w1,w50,w5],[w2,w3,w98,w0,w1,w494,w5],[w2,w3,w98,w0,w1,w8],[w2,w3,w186,w6,w0,w1,w5],[w2,w3,w419,w0,w4,w1],[w2,w3,w154,w6,w0,w1,w5],[w2,w3,w187,w6,w0,w1,w5],[w2,w3,w260,w0,w1,w8],[w2,w3,w261,w0,w4,w8],[w2,w3,w31,w6,w0,w9,w5],[w2,w3,w31,w6,w0,w50,w5],[w2,w3,w31,w6,w0,w48,w5],[w2,w3,w31,w6,w0,w13,w5],[w2,w3,w31,w6,w0,w8],[w2,w3,w127,w6,w0,w1,w5],[w2,w3,w6,w188,w0,w1,w5],[w2,w3,w6,w0,w267,w1,w5],[w2,w3,w6,w0,w269,w1,w5],[w2,w3,w6,w0,w193,w1,w5],[w2,w3,w6,w0,w37,w1,w8],[w2,w3,w6,w0,w55,w1,w5],[w2,w3,w6,w0,w38,w1,w8],[w2,w3,w6,w0,w1,w282,w5],[w2,w3,w6,w0,w1,w9,w8],[w2,w3,w6,w0,w1,w50,w8],[w2,w3,w6,w0,w1,w48,w5],[w2,w3,w6,w0,w1,w48,w8],[w2,w3,w6,w0,w1,w13,w8],[w2,w3,w6,w0,w1,w203,w5],[w2,w3,w6,w0,w1,w499,w5],[w2,w3,w6,w37,w1,w13,w5],[w2,w3,w6,w55,w1,w5],[w2,w3,w6,w38,w1,w13,w5],[w2,w3,w440,w0,w4,w1],[w2,w3,w0,w37,w1,w48,w5],[w2,w3,w0,w38,w1,w48,w5],[w2,w3,w0,w4,w1,w490],[w2,w3,w0,w4,w286,w8],[w2,w3,w0,w4,w9,w135],[w2,w3,w27,w4,w39,w8],[w88,w60,w3,w0,w4,w1],[w88,w3,w0,w4,w36,w5],[w41,w7,w3,w6,w0,w1,w5],[w41,w3,w6,w0,w1,w5],[w60,w3,w6,w0,w1],[w124,w3,w6,w0,w1,w5],[w7,w23,w6,w0,w1,w5],[w7,w3,w31,w6,w0,w9,w5],[w23,w6,w0,w1,w9,w5],[w23,w6,w0,w1,w5],[w3,w417,w0,w4,w1,w9,w5],[w3,w31,w6,w0,w9,w5],[w3,w433,w6,w0,w1,w5],[w3,w263,w6,w0,w1,w9,w5],[w3,w6,w0,w37,w1,w9,w5],[w3,w6,w0,w38,w1,w9,w5],[w3,w6,w0,w1,w36,w5],[w3,w6,w0,w1,w90,w5],[w3,w6,w0,w1,w39,w5],[w3,w6,w0,w1,w91,w5],[w3,w6,w0,w1,w9,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 148) (nx := stop_x_5) (decHints stop_P 975 [0x5b4d5b562f6b3c08,0x11a894f3b22837f5,0x558a0e8a288a8a88,0xf3b3b220055b5500,0x8555b5b3c5b55862,0x22110055881b1b1e,0xbcb9b9bcb1813b88,0xbf60df81e9b889be,0x2dc2822108829b29,0x135ffb068f1e2db2,0xfb105b65f022fa8a,0x3b3e210152fa1d6f,0x1b0e23bdb22cb3b2,0x8221b1b21b3e22bf,0x880e21b1e2889b82,0x289b221b1b21b3e2,0x83b28221e1b21b7e,0x3b3b89bcb8cb220e,0xb8cb28822e811818,0x882f89b89b9b89bc,0x8288283e279f825e,0x81186e288282227f,0x2277220e8ab28228,0x280e2dcdc9b9b20b,0xb20c0b26165c9b2,0x1e20b3e20b80b861,0x7c0082db9b2227f8,0x5050807c009d0e0,0x62245f9920207c08,0xf5a4f0b8212f20b8,0x6f1e58546f050083,0xc1f36f4d0df85586,0xdb23b2e2040f37f5,0x3bdb10f3b2db2211,0xe27ac1e71501fb22,0x10fba3f66db7b1,0xb9b2db22111e2ab9,0x9b1e23b3e20e322d,0x7cabfb1fb7c107c3,0x25f57c1b6f86f26f,0xfb8ffbfbabab0e7c,0x1ab17cabe5fe5f76,0xeab41fab7ce5f7c1,0xf0eaf5af900ee5f0,0x6babfb47fab5d0d,0xf096f5b2b0caf5ab,0xb9050f153f02b153,0xf07f81f29b3beb2e,0xbebc8f0f8f12b0b4,0xaff2fab51fcb2ab3,0x45f127c2db5b0886,0xabfb06babfb11fb2,0xf1e4f28c4f41f2ab,0xf4f006b5bf4f0237,0x5f862f5b52b06b5b,0x1dffbfb0e7c9af96,0x128fd8fabab7af15,0xb1eab7c09f7c11ab,0x2ab47f91fc1f5b52,0x5bab555b9b9b661e,0x665c7b1e21e75ab5,0x630b1e20b7330e73,0xb331e20b7330e736,0x2db0e730e61b1b30,0x550e20b6637b331e,0x990e5baf0e188f9,0x1fab0e511ab1221e,0xbfbe2ababbd55aba,0xf1e59e27e0df1e22,0x886b81e543f88fa,0xab8ab7cab2200550,0x270df8270df1e8,0x29928821e85829f5,0xe09d6d270dfa882,0x3f5857c8887f872f,0xf9270df288288003,0x34fe3f596d7c270d,0x39f520d0d20087c5,0x20d0d27c887c523f,0x897f82250d27c585,0xc72f7cab7cab03f2,0xabab64f0eab887,0x990e5fb50e00e0df,0x1019f2fb880e2fb2,0x2b529f9880ab987f,0x2b2b8ab539f0ab2b,0x58fb8f3f2e56e0df,0xf22882eb1e855005,0xb28fb8a7f4e22e0d,0xe280e2eb2558ebd,0xd3f81e02d0df0280,0x849f80bf5b71df00,0xdf1e279f28001e5,0xf875f0077f81e0dc,0xe2820022e520d81b,0x7f87c8ab7cab2281,0xebab81bab8ab1e89,0x281e20e8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 356 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w93,w11,w14,w2,w3,w4,w1,w5],[w93,w11,w2,w3,w0,w4,w8],[w93,w14,w2,w3,w4,w1,w5],[w93,w10,w2,w3,w0,w1,w5],[w56,w11,w2,w3,w0,w4,w8],[w56,w17,w2,w3,w0,w4,w1],[w56,w42,w2,w3,w0,w4,w1,w5],[w56,w54,w2,w3,w0,w1,w5],[w56,w25,w2,w23,w0,w4,w1,w5],[w56,w25,w2,w3,w0,w4,w1,w8],[w56,w10,w2,w3,w0,w1,w5],[w56,w2,w23,w0,w4,w1,w5],[w56,w2,w3,w0,w446,w4,w1,w5],[w56,w2,w3,w0,w4,w1,w8],[w295,w2,w3,w0,w4,w1,w5],[w206,w2,w3,w0,w4,w1,w5],[w207,w42,w2,w3,w4,w1,w5],[w136,w11,w2,w3,w0,w4,w8],[w136,w2,w3,w0,w4,w1,w8],[w298,w2,w3,w0,w4,w1,w5],[w299,w2,w3,w0,w4,w1,w5],[w26,w11,w2,w3,w0,w4,w8],[w26,w10,w2,w3,w0,w1,w8],[w26,w20,w3,w0,w4,w1,w5],[w26,w2,w7,w3,w0,w1,w8],[w26,w2,w3,w0,w109,w1,w8],[w26,w2,w3,w0,w4,w9,w8],[w26,w7,w3,w6,w0,w1,w5],[w26,w3,w6,w0,w1,w5],[w303,w2,w3,w0,w4,w1,w5],[w208,w11,w2,w3,w0,w4,w8],[w304,w2,w3,w0,w4,w1,w5],[w305,w2,w3,w0,w4,w1,w5],[w11,w32,w2,w3,w0,w4,w8],[w11,w17,w10,w2,w3,w0,w1],[w11,w17,w2,w3,w0,w4,w9],[w11,w17,w2,w3,w0,w4,w13],[w11,w33,w2,w3,w0,w4,w8],[w11,w30,w71,w2,w3,w4,w5],[w11,w30,w10,w2,w3,w0,w5],[w11,w30,w2,w3,w75,w4,w5],[w11,w42,w2,w3,w0,w4,w9,w5],[w11,w42,w2,w3,w0,w4,w5],[w11,w14,w2,w3,w0,w4,w1,w8],[w11,w14,w2,w3,w0,w4,w8],[w11,w14,w2,w3,w4,w1,w13,w5],[w11,w14,w2,w3,w4,w13,w5],[w11,w10,w16,w2,w3,w0,w5],[w11,w10,w2,w3,w0,w1,w8],[w11,w10,w2,w3,w0,w9,w5],[w11,w10,w2,w3,w0,w13,w5],[w11,w10,w2,w3,w0,w8],[w11,w20,w2,w3,w0,w4,w1,w5],[w11,w20,w2,w3,w0,w4,w13,w5],[w11,w20,w2,w3,w0,w4,w5],[w11,w65,w2,w0,w4,w1,w5],[w11,w21,w2,w3,w0,w4,w1,w8],[w11,w21,w2,w3,w0,w4,w8],[w11,w177,w3,w0,w4,w1,w5],[w11,w2,w115,w3,w0,w4,w1,w5],[w11,w2,w41,w3,w0,w4,w5],[w11,w2,w60,w3,w0,w4,w1],[w11,w2,w105,w0,w4,w1,w5],[w11,w2,w23,w0,w4,w1,w5],[w11,w2,w23,w0,w4,w9,w5],[w11,w2,w19,w0,w4,w1,w5],[w11,w2,w19,w0,w4,w13,w5],[w11,w2,w3,w0,w35,w4,w5],[w11,w2,w3,w0,w99,w4,w1],[w11,w2,w3,w0,w27,w4,w8],[w11,w2,w3,w0,w4,w101,w5],[w11,w2,w3,w0,w4,w161,w5],[w11,w2,w3,w0,w4,w36,w5],[w11,w2,w3,w0,w4,w90,w5],[w11,w2,w3,w0,w4,w39,w5],[w11,w2,w3,w0,w4,w91,w5],[w11,w2,w3,w0,w4,w9,w8],[w11,w2,w3,w0,w4,w134,w5],[w11,w2,w3,w0,w4,w13,w8],[w11,w2,w3,w0,w4,w92,w5],[w11,w2,w3,w27,w4,w13,w5],[w11,w115,w3,w0,w4,w1,w5],[w22,w2,w7,w3,w6,w0,w1,w5],[w22,w2,w7,w3,w0,w1,w5],[w22,w2,w3,w6,w0,w1,w5],[w32,w10,w2,w3,w0,w1,w8],[w32,w2,w7,w3,w0,w1,w8],[w210,w2,w3,w0,w4,w8],[w17,w58,w10,w2,w3,w0,w1],[w17,w54,w2,w3,w0,w1],[w17,w25,w2,w3,w0,w4,w1,w13],[w17,w10,w147,w3,w0,w1],[w17,w10,w2,w3,w0,w1,w9],[w17,w10,w2,w3,w0,w1,w13],[w17,w10,w148,w3,w0,w1],[w17,w352,w2,w3,w0,w1],[w17,w20,w2,w3,w0,w4,w1],[w17,w73,w2,w3,w0,w1],[w17,w12,w2,w7,w0,w1],[w17,w70,w2,w3,w0,w1],[w17,w2,w7,w3,w6,w0,w1],[w17,w2,w7,w3,w0,w27,w1],[w17,w2,w7,w3,w0,w1,w9],[w17,w2,w7,w3,w0,w1,w50],[w17,w2,w7,w3,w0,w1,w13],[w17,w2,w23,w3,w0,w4,w1],[w17,w2,w23,w3,w0,w4,w1,w9],[w17,w2,w19,w3,w0,w4,w1],[w17,w2,w3,w6,w0,w1],[w17,w2,w3,w0,w108,w1],[w17,w2,w3,w0,w109,w1],[w17,w2,w3,w0,w4,w1,w62],[w17,w2,w3,w0,w4,w101],[w17,w2,w3,w271,w4,w1],[w33,w14,w2,w3,w4,w1,w8],[w33,w14,w3,w4,w1,w9,w5],[w33,w10,w2,w3,w0,w1,w8],[w33,w2,w7,w3,w0,w1,w50,w5],[w33,w2,w7,w3,w0,w1,w8],[w33,w2,w7,w3,w37,w1,w5],[w326,w2,w3,w0,w4,w1],[w168,w2,w23,w3,w0,w4,w1,w5],[w58,w14,w2,w3,w4,w1,w8],[w58,w10,w2,w3,w0,w1,w8],[w217,w2,w7,w0,w1,w5],[w40,w2,w7,w3,w6,w0,w1,w5],[w40,w2,w7,w3,w0,w1,w5],[w40,w2,w3,w6,w0,w1,w5],[w330,w2,w3,w0,w1,w9,w5],[w30,w71,w10,w2,w3,w1,w5],[w30,w71,w2,w7,w3,w1,w5],[w30,w54,w2,w3,w0,w1,w5],[w30,w10,w2,w3,w75,w1,w5],[w30,w73,w2,w3,w0,w1,w5],[w30,w12,w2,w7,w0,w1,w5],[w30,w70,w2,w3,w0,w1,w5],[w30,w2,w7,w3,w6,w0,w1,w5],[w30,w2,w7,w3,w75,w1,w5],[w30,w2,w3,w6,w0,w1,w5],[w332,w2,w3,w0,w4,w1,w62,w5],[w42,w14,w2,w3,w4,w1,w9,w5],[w42,w14,w2,w3,w4,w1,w5],[w42,w10,w2,w3,w0,w1,w9,w5],[w42,w10,w2,w3,w0,w1,w5],[w42,w2,w7,w3,w0,w1,w9,w5],[w42,w2,w7,w3,w0,w1,w5],[w42,w2,w23,w3,w0,w4,w1,w5],[w169,w2,w7,w3,w0,w1,w5],[w71,w2,w41,w3,w4,w1,w5],[w170,w10,w2,w3,w0,w1],[w170,w2,w7,w3,w0,w1],[w72,w2,w7,w3,w6,w0,w1,w5],[w72,w2,w3,w6,w0,w1,w5],[w224,w2,w7,w0,w1,w5],[w114,w12,w7,w0,w1,w5],[w114,w2,w7,w3,w0,w1,w8],[w114,w7,w3,w0,w1,w9,w5],[w119,w10,w3,w0,w1,w5],[w119,w2,w3,w0,w4,w1,w8],[w119,w3,w0,w4,w1,w9,w5],[w137,w2,w7,w3,w0,w1,w8],[w137,w2,w7,w3,w1,w13,w5],[w229,w10,w2,w3,w0,w1],[w104,w12,w2,w7,w0,w1,w5],[w104,w2,w3,w6,w0,w1,w5],[w138,w2,w7,w3,w0,w1,w5],[w139,w2,w7,w3,w0,w1,w5],[w230,w2,w3,w0,w4,w1,w9,w5],[w230,w2,w3,w0,w4,w1,w5],[w171,w2,w41,w3,w0,w4,w1,w5],[w171,w2,w3,w0,w4,w1,w5],[w54,w231,w2,w3,w0,w1,w5],[w54,w25,w2,w3,w0,w1,w8],[w54,w16,w2,w3,w0,w1,w5],[w54,w12,w2,w0,w1,w5],[w54,w2,w3,w0,w1,w9,w5],[w54,w2,w3,w0,w1,w13,w5],[w54,w2,w3,w0,w1,w8],[w63,w20,w2,w3,w0,w4,w1,w5],[w63,w2,w19,w3,w0,w4,w1,w5],[w63,w2,w3,w0,w4,w1,w13,w5],[w63,w2,w3,w0,w4,w1,w5],[w25,w10,w16,w3,w0,w1,w5],[w25,w10,w2,w3,w0,w1,w8],[w25,w12,w2,w0,w4,w1,w8],[w25,w43,w2,w0,w4,w1,w5],[w25,w70,w2,w0,w1,w5],[w25,w2,w23,w0,w4,w1,w9,w5],[w25,w2,w23,w0,w4,w1,w5],[w25,w2,w19,w0,w4,w1,w13,w5],[w25,w2,w19,w0,w4,w1,w5],[w25,w2,w3,w0,w4,w1,w9,w8],[w25,w2,w3,w0,w4,w1,w13,w8],[w25,w41,w3,w0,w4,w1,w5],[w232,w2,w3,w0,w4,w1,w8],[w14,w10,w2,w3,w0,w1,w8],[w14,w10,w2,w3,w1,w13,w5],[w14,w20,w2,w3,w4,w1,w13,w5],[w14,w2,w7,w3,w0,w1,w8],[w14,w2,w7,w3,w1,w13,w5],[w14,w2,w34,w3,w0,w4,w8],[w14,w2,w34,w3,w4,w13,w5],[w14,w2,w19,w3,w4,w1,w13,w5],[w14,w2,w19,w3,w4,w1,w5],[w14,w2,w3,w0,w4,w1,w9,w8],[w14,w2,w3,w35,w4,w1,w5],[w14,w2,w3,w157,w4,w1,w5],[w14,w2,w3,w4,w1,w101,w5],[w14,w2,w3,w4,w1,w9,w13,w5],[w14,w2,w3,w4,w1,w13,w8],[w14,w88,w3,w0,w4,w1,w5],[w14,w3,w6,w0,w1,w5],[w348,w2,w3,w0,w4,w1,w5],[w141,w10,w2,w3,w1,w5],[w141,w2,w7,w3,w1,w5],[w236,w2,w3,w0,w4,w1,w5],[w10,w353,w2,w3,w0,w1],[w10,w16,w12,w3,w0,w1,w5],[w10,w20,w2,w3,w0,w1,w13,w5],[w10,w20,w2,w3,w0,w1,w5],[w10,w174,w2,w3,w0,w1],[w10,w12,w2,w3,w0,w1,w8],[w10,w43,w2,w3,w0,w1,w5],[w10,w21,w2,w3,w0,w1,w8],[w10,w243,w2,w3,w0,w1,w8],[w10,w147,w3,w0,w1,w5],[w10,w122,w3,w0,w1,w5],[w10,w2,w88,w3,w0,w1,w5],[w10,w2,w178,w3,w0,w1],[w10,w2,w41,w3,w0,w1,w5],[w10,w2,w60,w3,w0,w1],[w10,w2,w49,w3,w0,w1,w8],[w10,w2,w182,w3,w0,w1,w5],[w10,w2,w34,w3,w0,w9,w5],[w10,w2,w34,w3,w0,w13,w5],[w10,w2,w34,w3,w0,w8],[w10,w2,w23,w3,w0,w1,w9,w5],[w10,w2,w23,w3,w0,w1,w5],[w10,w2,w19,w3,w0,w1,w13,w5],[w10,w2,w19,w3,w0,w1,w5],[w10,w2,w3,w155,w0,w1,w5],[w10,w2,w3,w0,w266,w1,w5],[w10,w2,w3,w0,w191,w1],[w10,w2,w3,w0,w270,w1,w8],[w10,w2,w3,w0,w35,w1,w5],[w10,w2,w3,w0,w99,w1],[w10,w2,w3,w0,w27,w1,w8],[w10,w2,w3,w0,w157,w1,w5],[w10,w2,w3,w0,w1,w101,w5],[w10,w2,w3,w0,w1,w161,w5],[w10,w2,w3,w0,w1,w36,w5],[w10,w2,w3,w0,w1,w284,w8],[w10,w2,w3,w0,w1,w90,w5],[w10,w2,w3,w0,w1,w62,w5],[w10,w2,w3,w0,w1,w39,w5],[w10,w2,w3,w0,w1,w285,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 356) (nx := stop_x_6) (decHints stop_P 7459 [0x33a3cd5ac5a5dd04,0x2fa3e2f23303f31f,0xba0b30b38110e3f,0x3bcd3a0ba0b3a1e3,0x3305330ba0baa8,0x335b33e53360e353,0x55b55b055096b6b9,0x2882e55b74b4b70e,0xb9b330ba1fa0baa2,0xea2aa20b0b228110,0xaa81e0dfa20ba0b0,0x20b2a62260b0ba0b,0xe2a0e21b111b6336,0x896b892e9f50ba1,0xd081e2001e565f08,0xe0a280020e858089,0xf872fa1004a0df80,0x45540808911922f0,0xa282081e08722700,0x4a0df0e080b0e00e,0x336a0baa4350b0b8,0xf64b26221b111b6,0xe0ba0ba0b1ea228f,0x33400b2e00b022a0,0xe53e062260091194,0x3400b2e00b020b20,0x83e0622600911943,0xe4aaf34228d20b0b,0x554433d6f0b0e430,0xb33291f1e2a23353,0xb20b2bb820e1229,0xe277a0ba0b2a0e2a,0x633620e70b0b20b1,0x74b6a7bb1b70e177,0x70ba0e0ba1e21e76,0x33420b0224b20b07,0xb83e202202291194,0xb050e30b020b820,0x4b4b655911903305,0xa22aa220e0b83e56,0x2e19b33291f3e211,0x110e2a0b20b2bb12,0xb120b2217711a0b,0x73b727272e10b0b2,0x1812211874b7177b,0x534710e812187117,0x50b5c0040b3483e4,0xf822117b0b0e3535,0x23b2e2bb1b22002d,0xe280f82824b2129b,0x1282180e18211211,0xb73b7272711210e8,0x70e10b70b7170e17,0xb10e0b121220b711,0xe171e1332711710,0x7b22120b711710b7,0xe0992e077110e0b,0x1e50e06b208050fb,0x11020390df1e21e8,0x52e0342df5e028,0x5de0390df022e09d,0xe21e51e2ab88ab1e,0x500502e300e280f3,0x64b4b63591190330,0xb21e30b355335355,0xb28110baa0e320bc,0xb660baa33a33a1e0,0xb0ba0baa8cb9bc,0x911940b1e3433022,0x3821e32e23422432,0x91194334031e03,0x2e3a1e3033e06226,0x326611a0e311a0b2,0xb323e10e3233a30b,0x730ba0b1a819b330,0x81172271b881b722,0x211bb12e2127b83b,0x2a72218112112812,0x3e27722711a0b117,0xa11331e20b121121,0x331163a3311a0b0b,0x19b30b30b30ba632,0x31e1232331a90f38,0xe3232323660e30ba,0x330c0b33bb830e11,0xb23b0e2323361fdb,0xb2b2e353db2db22d,0x323bd330c330b0b2,0xb85583b50e30b383,0x91440e1580b9b0b3,0x51e1c7fdb1510015,0xc22552b2b335580e,0xe50b0b0c0b1c8851,0x3553510f2e9f4335,0x30c0c390e300110e,0x67bac60ba633e50e,0x51f0b10b0b121fa3,0xcbaca0ba0b9be1f3,0xa29b9b3366cd9b33,0x9b81182230f9b9b2,0xf070df9b0b0c0b9b,0xdf1e9bcbcb323281,0xac4a070df9b9b070,0xc5a9be1fdd331344,0xf0e533442b2b335a,0x1e06b6b5c2f3e541,0x150e010e01910108,0x81b02050011c7f21,0x7b83b811784c71b8,0x1881bb81184b2712,0x81881881121e1281,0x3e010e0806b6b218,0x550e082010910e01,0x5110400445841122,0x23e81150081e5995,0x272cb84c80e1284c,0xbbbb22bb80e1bb88,0xb2cb2e21e8cb8bb8,0x7fdb2cb2cbdb282c,0xc7f88c7fcbbb282c,0xb20c504ac0504c7f,0xb5c15490ff1f3350,0x1e35ac00520f0e30,0xd2f0e0c71f991100,0x1410e55c80e53355,0x2b2b4455ccf5ac14,0xf3c3c3e515516600,0x60ba69b9b30f9b21,0xba2a23120b1817ac,0xe23366332ac28d20,0x20b2bb820e1229b2,0xdb9b2db2e2332db,0x86b6b0b4334031e,0xb0e30e035e072270,0x550bac533e2f230,0xe5a31f0530b3b04,0x70df551e133551e1,0x50c0c113305011f7,0x422732df20b4bd51,0xb82b455420b62264,0xb1e202f0b4e22b0,0x4413e0a00b8550e2,0x550e013e07700a0b,0xa0b0ea2291f2a0ba,0xb87d00a0b10b0e0,0xf0ba0baa0b000b1a,0xa83d0dfa0101eaa1,0xba0e0b810f0b00a,0xba35a0ba1e313030,0x3030b130b83bdd30,0xa31133f2f0b30b0e,0x20f383bc2f3a380b,0x30053110b3380e35,0xc32e15001511535,0xb1b62264334031e0,0x32330e037e01b6b6,0x30b3cb330b0e340f,0x39b0e3266a3a337b,0xb3cb5ccb3bcb3b3b,0xcb33cb5c3bcb233c,0x3030030b3cb31183,0xe035e0772e06b6b3,0x2e377330c2390e30,0xb662030035b5b0b,0x22030031e231e236,0x30e138290e30c1e3,0x2b443355832df50b,0xb0e535566040042b,0xb0c0b0b99115000,0x61b1b6620b0e20e,0xb5e260b662060,0x10b82999b2332202,0xb2b44030e00b020e,0x110e00b5e0222e02,0x6b5500b000b02299,0x30e00b5e0662e06b,0x17aa720e10b99253,0x181a71ea27211331,0x2a2a1f0ba1a0b0b1,0xe10b0b30b39ba0ba,0xb450b4331e20b0b1,0xb7e266040042b2,0xe10b99330b11520,0xe3a113a33110ba3,0x1f33281e1f30e63a,0x1a0b3233f2f3a1af,0x40e30b30b1e130b1,0xe30035530e50400,0x42b2b4534330b339,0xc0b1133553355354,0xb3585b5b0b3e355a,0x30b2e3533b8351e0,0xf819009903303f0b,0xf660df33f56f826,0xe081099032f23f8d,0x28855b5b51001180,0xf64f8660df24b4b,0xb2e866fab812f8d,0x4f88b1f0e8d0f80b,0xd60df09989000e87,0x501ff12df50eab00,0xf22f2dbdb204f42f,0x8f54f36f880ed60d,0x660df8843f886f81,0xfd0fd0fd60dfab0e,0xbab44f42fab13f76,0xf00f46f16f94f0b0,0x871b881b08f00fa4,0x113b2283b7883b3b,0xb18cb81184b4b718,0x28188118181817b3,0x11a22a1b881b283b,0x3bacb8cb84b4b218,0x81a8a110e811819b,0x36ae37b2e3818811,0xb80e3b81e31e7b1e,0x1e38b8b0b0b8b8b7,0x8b0b0b8b80e3bcb8,0x2780b0b81e38b2e3,0x271b3beb1b3b1e27,0xe23b18810e23b72,0xee21b2e23b223b7b,0xe27e1b21b221b2bb,0x4f10b18fb88fb04f,0xe77bae7a26af233b,0x75e1b1e271b782f2,0x710e77b887b5e2be,0xe21e174e1822111e,0x4b712e8713b887b2,0x81b81b18a6f81187,0xc4f817b787817b3b,0xe71b7781e1811282,0x717782f777b2e728,0xb5e29e75e1b1e217,0x71771c00fe77b887,0xb5e29e75e1b3e271,0x67b61c5c7b67b887,0x3f22b4f0e38b0e7b,0x637b11b111b31137,0x387b3b8337bac133,0x390f33b53f7b37b3,0x17177bb00fe73b0e,0x7b5e29e75e1b3e27,0x113e2bc00fe27b88,0xd1f9b9e263fae212,0x1faaa0f7afa9ba0f,0x12122bb00fe2a9bd,0xedcebdcdceb21b22,0x24ceba6feb04fe21,0x63f221b1b1e2bb8e,0xb0e21b28eb21b0e2,0xab1bc6f1beb1beb1,0x3b9b0e2121490df1,0x4e23b4e218819b3b,0xeb1b3b1b23b3b23b,0x13b3b4e2d1f3b0e2,0xe228f82e210e2188,0x2181b81b83e12111,0x3b889b812e2d4f82,0xc6f1b21b210e1b21,0xb3b11fb282a7af1b,0x889b1e1a1e11b111,0x4f824b210e81b13b,0xf282819b3bad1f8f,0xa181b81b81881153,0xe180e12a2a283f8a,0xb1e21717a2262681,0x17711b111b633620,0x82717daa0e2d4f82,0x8b9ba9b60c60b20b,0xb9b36afab4f7ac73,0x1b111b3110e3c4f3,0xe3aa83f8a331331,0xe21b7e2cc02fe23b,0x90df11e228f22eb2,0x96fb6feb7e212214,0x4febab08fe4fabeb,0x731e71e35e7abebf,0x5e31771771e31e73,0xe717100fe7de33e2,0x111e1b1e17e27e15,0x1713e7676a74e17b,0xba36360ba1212e2,0x31e71e37e711b11b,0xe31e71e31e70e373,0x1e61e35e6de33e25,0x25e33e73e31e7363,0x4e32363abf6ee33e,0x31df8b0e6330bf8b,0x28b733773b3b7270,0xe02bf2e04063232,0x6b6b3e03e4c50df7,0xe7870dfdc7663300,0xb4b7717813b72720,0xe273b281dfdb774,0xb7b22db73b73b1e7,0xfb080189f02df773,0xdfde1df1e23b1b0d,0x813b2e2bb1b22112,0x2fcfdb224b4b2212,0x22cb3b23bdb23b4e,0x2e592e5223bdb2db,0xb2b4e51b1b1e5899,0xb5eb9b2b2b3b0e52,0x31e71e31e71e63b3,0x5e33b4e73e31e73e,0x2e0fdd1df4de33e2,0x8b0e363736338f53,0x31df8b0e63b66233,0x8b9b30e3b9bcb3b2,0xbcb71b3bcb1b638b,0x4b3b1881227b3b73,0x3b3b0ecb3b3bcb4b,0xcb9ccb3b3b223bcb,0x53e100e505223bcb,0xe15e520e5251e11e,0x11e2b0e12b115e51,0x5093e11e50e151,0x558f2b05f2b2cc55,0x55055952b055b55b,0x5b8155b5000e50e0,0xb5e5225b0e4b5b21,0xbeb2b2b3b552b552,0x5595b31df03b3b5e,0xdfab525f0e500500,0xccdb48f2ab01f522,0xe52b2e522531dfdb,0xdf5eb55c31df8af1,0x9af5525f0e55b8b0,0xe1896f15febeb13f,0x8480e48989885540,0xb6886884482e43e5,0x25b7b2b2b5b0e4b5,0x5b85b5b0e4b5b442,0xb4488bd85b5b445b,0xd5b0e4b5b889c883,0x4b4b5b55225b85bb,0xbd8bd555b5b85b5b,0xe83b1e2b5b5b559b,0x55092b2b90e89b1,0xd5febfb20e585005,0xb52b52b52b22fbfb,0xbfbfb80e582e52b2,0x4b9c0e49c22442b2,0xb44855445542b80e,0x5044092b2b9885,0xb7bb7f7bfb70e485,0xfb80e4841e511777,0x556cf5a005507b,0xf0ca20e5a9acbf9,0xf58550e10e522aa7,0xaabd0e5a53ca5593,0x4c500505506b996b,0x24cdbd7fdb4c20e5,0xcbd0e54c3e52b112,0xb212df90932df4c4,0xcc2f1df17f1df19a,0xb1f1512b2b93f2b2,0xb9c0e59c222b2b55,0x551e2b52b3e580e4,0x2df5ab0885b55858,0x12dfab50050055a3,0xab20e5ab512dfabe,0x52b2e522ababccdb,0xb0e511ab1eb55ab5,0xababbd0e5ab516fa,0xb430b740437e9f4,0x4660e3005300433b,0xb5b45468f0b1e434,0x70d43353558b0e45,0x5011016b6b145b3b,0xe4b5b7100145b500,0x43b0e45545b775b0,0xd53b3b5b445b558,0x9011055b535f52f2,0x155b500595bee1df,0xe5225b0e4b5b2100,0xb555b580e55b55b3,0xfdd1df040033b3b5,0x1df010f35f3432e0,0xb4d005b511505b6d,0xb5b212b0e92b12b5,0xda3f2be6f225b0e4,0x84d3b0b2e2b5b2b4,0x33b3b5b0e2b5b2b8,0x7b1e5bbd7b33443e,0xb228b4c50df8b433,0xd4b4b8b4b7b432b2,0x335b5b8b7bbd35bb,0x26e11e41e71e41e7,0xe41e15e41e11e43e,0x1de23e100fe25e11,0xf85e11e21e11e54e,0x8ffb2cc8c0f0412d,0xdfcd1dfab23f1a1a,0xf7cab0e0ab6bc32,0xb5ab022df504fabc,0x22ababccdbab2aba,0xafb8ffbfb0e7c98f,0x11ab188fcafababb,0xeab44fabab7cab7c,0xfe09202fe01b2e00,0xe21b221e1b1e5201,0xe20c2e25221e50,0x21e91e520ffe095e,0xbb3e2daf3e21e51e,0x9b23b21a0e2112cc,0xdfdb224b4b221281,0xe2daf221b0e21f1,0xb2db0e2bbdb228eb,0x8010e09d8022dbd,0x20017f80e09906b0,0xfe02b000e2800550,0x49e01e71e2b1e408,0x3723660e7d8f775e,0xb1b70e1770e63376,0xdb774b4b77170b1b,0xeb0e7667627312df,0x6db61e2db77acd8f,0x445e0142df012e06,0x9bcb2667ac002b2b,0x9b11b1b12213b3b2,0xb9b9b119b8df1df8,0xbfe1dff60df9b0e4,0xb3b3bcb9b9bcbebc,0xf60df1e9b3b1b3b1,0x51b1bf60df9b889b,0x2b5e585115512b0e,0x55e8f80e5992b2b5,0x711de71b1b880e58,0x5e71e11e1b3e25e1,0xa6a1df05e11e21e1,0xa1df59a0a7a1df00,0x22aa70f0ca2995ab,0x9b3f1b1b90e17d99,0x80aa3ca99a0e927f,0x9008abc32dfcd1df,0xdf5008ab04f80900,0xbccdbab2995ab122,0xb1e927f9b3f22aba,0xe911ab11b1b882b2,0xb2b2b833f8ab91b0,0x80110e80110aba,0xe4b82100155b5b51,0x6d86deaf8f8f2280,0xb5b007f802e86d88,0xb1511510080115b2,0x2280e4b8212b0e52,0x2b5b2b3c09f2b45f,0xb0e83c2b82b2b80e,0x3011071c410882b2,0x6100191190440300,0x1e51e4667b0e4b4d,0xf5a562ff0f0a7bac,0x6100191190330562,0x6b9fb9aa1e564b4b,0xfb20efb5fb0fb0fb,0x2fb2001e555f0fb0,0xb12bb2fb001e2d5f,0xbcbbbd3f2bb24f2b,0xb2cb2ebc1f1e2bbd,0xdb2db4e282db282f,0x6b0fbfb9fb922db,0xf0fb3e0820efb5fb,0xe2d5f2fb2001e555,0x10902fb1e080e01,0xe29221e90e595509,0x2c1f3e21e509fe00,0x989885806b9d080e,0x65f80e08082e0288,0xb52b2e28001e52e0,0x1e50e2b92b952b52,0x50505047f81e5050,0xbbb288288558580e,0xb1bbbeb1b0ebbccb,0x1bbb81b81b81bbbe,0x2cb22bb22c1f2bb8,0xb2ebdb282fb282eb,0xd5fdb2bb82bbfb2c,0xd5febfb88fbbb282,0x8b4d00e2d5fd5f88,0xf057f761dfc3f57b,0xb0faf4d54d9b8b9c,0x11901105c3f54d68,0xf0e4b661df604409,0x9f55980df2e56667,0x51e080e010b4f1,0x1e00e6b06b6b2008,0x24c00724c700444c,0x7b770e21121bb1b2,0xbb24b2db182123b2,0x2bb2727d3f2bb0e2,0xbdb2db22db24c2cb,0x22c1fbb27217277d,0x77db7bbb0e7db2e7,0x55ffb031e010e0,0x2a4c2e0a0020e01,0x91e50e0900fe091e,0x3f3e21e59e01e21e,0xb5e00b00800e2d,0xe02c000b2e065f80,0x55043384272f6d2,0xb0e547f85330303,0xe3c2e50504d08b5,0xfa1a2112186af87f,0x7f23319f0b118272,0xe151533440100128,0xa1e59905077f57b1,0x6330e63223aabd55,0xb2211221121bb1b2,0x22627724b2db18d0,0x66db62db1e2eb266,0xcb227b3b3b1b111b,0x7b0e4b7b7b188177,0xeb3b3bf71dfb70df,0x3b73b7cb7b7bebcb,0xdf7b7be3f0ecb7b,0x44e71df4114477b7,0x1e500542b2b5542b,0x491df31777be3f44,0x1b9beb1b3b3b68b0,0xec1df9b9b2a29b9b,0x9b0e4b9b9b188122,0x9febcb8d1dfe60df,0xe3b23b29bcbebeb5,0xbf3f9be60df1e9b0,0xe52b5522e60df9b9,0x9f2b0e55d1df5110,0xe52b2b52b001e56,0xf3f0e59b5597f39f,0x9b229b133133229b,0xe0c9b9b3b113b32,0xb3b0e329d1df5c9b,0xe3b9b39b20e39b3c,0x2b3531e5350e39b0,0x1e3c2f39f43551e3,0xc56644331e5003e5,0x3c3c8b5dd0e597f3,0xdf0b133110b9ba7f,0x130e43675f3b3ad1,0xb435b1e403045441,0xe52e364453553548,0x7d1df8b0e51e130,0xb33644555b530e50,0x3b6b0e03e404335,0x3b0e1662e35e074e,0xe6361610e30075f0,0x75fe3f3bbd1df8b0,0x3a7fe1f33bf3f373,0x53ac3353660e33b3,0x32df0b58500ccf1e,0xac35732df2552558,0x55acac225ac1e533,0x42df550e095e5050,0x32df2520e5220e57,0x5500e5050ab0df5b,0x58af1e5020205050,0xbeb2baf54f1bf49f,0xe255220e569f552e,0x533eb2eb59feb0,0x4b61001911903305,0xe35335530e53364b,0x1e41e14e04001e40,0x4fe01e71e14e010,0x21e11e01e51e03e1,0x1e21e10103fe01e,0x5005333e11e022e,0x4b8b604409119011,0xe5335566b71df0e,0x70e30e53558b335b,0x73e11e1b3e20e11e,0xe11e21e15e73e1be,0x40e04c6b6b00e6b5,0x800400774c7004,0xb5b89c01474c0e07,0x545b5545b191945,0xc71df70440011050,0x7b484454777b0e4b,0x101e77bd71df554,0xe44e07001e11e44e,0x18e012e045e03e11,0x1f2bb7bb24f7bb1e,0x7817b73b720e722c,0xc77b0e727db74b71,0x96b977db7b22db74,0x4013e055f0fb016b,0x150e072271e0455,0xe72273b3b73b1102,0x1774bf8717b72720,0x22773b727db74b71,0x1bcbeb1e3b77db7b,0xcb227b71173b1b3b,0x7b8681df87b11b1b,0xb7b370df4b4b7b11,0x370df7bcbcb7bcb7,0xe1b1e42e01b01b1b,0x2f777e40efe01e71,0xe2b1e42e02b00e78,0x3b775e40efe01e71,0x80e019190ab0e7,0x71e045542e020805,0xb3e21e70e124c722,0x15e71e1be71e11e1,0x44541155ce11e23e,0x1044050057b411,0x117b4115174b4b71,0xe2b1e43e21e742b4,0x81df771e41e7de41,0xb3b1e41e21e40e73,0xb7bcbeb7b1beb1b3,0x8f7b7781df7b7b7e,0xb1881223b3b0e7bd,0x23b3b2990df4b4b7,0x91122990df7bcbcb,0x550115050556b96b,0xf115574b4b710010,0x110016b00e15a80d,0x5500110e012010e0,0x141511e599551122,0xfb4e1db3b1100115,0xcb3b3bfbbbbb22bb,0x3b2e21e1bbfbdbfb,0x3e1bb11db2db2cb2,0xfcb2db2db23b2cb2,0x8a70df3bdb3ba70d,0xb16b106d8080e04c,0x408204c6e065f086,0x81df8072271e0455,0x6b955b5b58041820,0x2e50505547f586b9,0x4b4b70440011055b,0x1c4f3bf9c580e57,0x20100510e01e1001,0x1172271e045541e0,0x506b96b955b0e55b,0xb555b5b501010e50,0x13b3b74b4b710015,0x71e11e71e1b3e20e,0xe71e11e71e21e19e,0x3b1bbbeb3b3b7e11,0x3bdceb0e3b7b3b1b,0x23b2ebeb3b1717eb,0x18813beb1b1bbb3b,0x55111b1b3b4b4beb,0x5054040446b96b9,0x174b4b701101e151,0xe1b1e71e44e01b01,0x481df775e40cfe01,0xb7b3bcbcb3b3b0e7,0xb3b73b77bcb11b11,0x27b3b7b9c7b0e3b7,0xb7b3b3b77cb3b23b,0x4b7b17b83b8113b3,0x6b955b5511773b4b,0xe10501e5050556b9,0x1174b4b701105b51,0x6b16b16b6b0e06b,0x41443e07083e083e,0x1e74b780e7870041,0xb1b91b91b1b2271b,0x200e20e70702e71,0x84b14b8185b5b827,0xe1840e780e73b74b,0x19192b2b5542b470,0x10440500e5404044,0x80e4b877b1e84410,0xe11b1183bbb81177,0xb81282fb83e10e80,0x4b81b11b1883b887,0x19191b1b2271b71b,0x200e20e70700e71b,0x77b75b45b487b270,0x6b070e1800e780e,0x81e06b16b16b6b0e,0x78001e43e07083e0,0xb12b12b2b0e02b2e,0xbf78001410e4be02,0x12b2b445542b3e74,0xe510101e42b12b,0x81df88441410e405,0x74b4b7886]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w10,w2,w3,w0,w1,w91,w5],[w10,w2,w3,w0,w1,w9,w8],[w10,w2,w3,w0,w1,w489,w5],[w10,w2,w3,w0,w1,w133,w5],[w10,w2,w3,w0,w1,w288,w5],[w10,w2,w3,w0,w1,w134,w5],[w10,w2,w3,w0,w1,w13,w8],[w10,w2,w3,w0,w1,w92,w5],[w10,w2,w3,w156,w1,w5],[w10,w2,w3,w27,w1,w13,w5],[w10,w247,w3,w0,w1,w5],[w10,w148,w3,w0,w1,w5],[w10,w3,w117,w0,w1,w5],[w173,w16,w2,w3,w0,w1,w5],[w173,w2,w3,w0,w1,w9,w5],[w351,w2,w3,w0,w1,w13,w5],[w16,w143,w2,w3,w0,w1,w5],[w16,w73,w2,w3,w0,w1,w5],[w16,w12,w2,w7,w0,w1,w5],[w16,w70,w2,w3,w0,w1,w5],[w16,w2,w60,w3,w0,w4,w1],[w16,w2,w7,w106,w0,w1,w5],[w16,w2,w7,w3,w6,w0,w1,w5],[w16,w2,w3,w6,w0,w1,w5],[w16,w2,w3,w0,w4,w36,w5],[w16,w2,w3,w0,w4,w90,w5],[w142,w2,w3,w0,w4,w1,w133,w5],[w142,w2,w3,w0,w4,w1,w5],[w94,w2,w7,w3,w0,w1,w5],[w355,w2,w3,w0,w4,w1,w5],[w356,w2,w3,w0,w4,w1,w5],[w20,w47,w2,w3,w0,w4,w1,w5],[w20,w2,w87,w3,w0,w4,w1],[w20,w2,w87,w3,w0,w4,w1,w13],[w20,w2,w7,w3,w0,w1,w13,w5],[w20,w2,w7,w3,w0,w1,w5],[w20,w2,w34,w3,w0,w4,w5],[w20,w2,w19,w3,w0,w4,w1,w5],[w20,w2,w3,w0,w4,w1,w36,w5],[w20,w2,w3,w0,w4,w1,w9,w5],[w20,w2,w3,w0,w4,w1,w5],[w20,w2,w3,w0,w4,w1,w102],[w20,w2,w3,w0,w4,w1,w8],[w20,w3,w0,w4,w1,w9,w5],[w64,w88,w3,w0,w4,w1,w5],[w64,w3,w6,w0,w1,w5],[w64,w3,w155,w0,w4,w1,w5],[w77,w2,w3,w0,w4,w9,w5],[w77,w2,w3,w0,w4,w5],[w174,w2,w7,w3,w0,w1],[w176,w2,w3,w4,w1,w5],[w143,w2,w3,w0,w1,w9,w5],[w143,w2,w3,w0,w1,w8],[w73,w83,w2,w3,w0,w1,w5],[w73,w12,w2,w3,w0,w1,w8],[w73,w2,w3,w0,w1,w62,w5],[w73,w2,w3,w0,w1,w9,w5],[w73,w2,w3,w0,w1,w13,w5],[w73,w2,w3,w0,w1,w8],[w83,w12,w2,w7,w0,w1,w5],[w84,w2,w3,w0,w4,w1,w13,w5],[w84,w2,w3,w0,w4,w1,w5],[w12,w2,w7,w6,w0,w1,w5],[w12,w2,w7,w0,w37,w1,w5],[w12,w2,w7,w0,w1,w62,w5],[w12,w2,w7,w0,w1,w9,w5],[w12,w2,w7,w0,w1,w50,w5],[w12,w2,w7,w0,w1,w13,w5],[w12,w2,w7,w0,w1,w8],[w12,w2,w3,w0,w4,w1,w62,w8],[w12,w2,w3,w0,w4,w1,w9,w8],[w12,w2,w3,w0,w4,w1,w13,w8],[w12,w2,w6,w0,w1,w5],[w12,w41,w3,w0,w4,w1,w5],[w12,w7,w6,w0,w1,w5],[w240,w2,w7,w0,w1,w5],[w47,w2,w3,w0,w4,w1,w13,w5],[w47,w2,w3,w0,w4,w1,w5],[w43,w2,w7,w0,w1,w5],[w43,w2,w106,w0,w4,w1,w5],[w70,w2,w3,w0,w1,w9,w5],[w70,w2,w3,w0,w1,w13,w5],[w70,w2,w3,w0,w1,w8],[w85,w2,w41,w3,w0,w4,w1,w5],[w85,w2,w3,w0,w4,w1,w5],[w65,w2,w7,w0,w1,w5],[w65,w2,w3,w0,w4,w1,w8],[w371,w2,w3,w0,w4,w1,w5],[w21,w2,w7,w3,w0,w1,w8],[w21,w2,w34,w3,w0,w4,w8],[w21,w2,w3,w0,w4,w1,w9,w8],[w21,w2,w3,w27,w4,w1,w8],[w21,w88,w3,w0,w4,w1,w5],[w21,w3,w6,w0,w1,w5],[w145,w2,w3,w0,w4,w1,w8],[w123,w2,w3,w0,w4,w1,w8],[w123,w3,w0,w4,w1,w9,w5],[w177,w3,w0,w4,w1,w5],[w66,w88,w3,w0,w4,w1,w5],[w66,w3,w6,w0,w1,w5],[w66,w3,w155,w0,w4,w1,w5],[w2,w115,w3,w0,w4,w1,w5],[w2,w178,w7,w3,w0,w1],[w2,w179,w3,w0,w4,w1,w8],[w2,w116,w3,w4,w1,w13,w5],[w2,w41,w7,w3,w0,w1,w5],[w2,w41,w3,w75,w4,w1,w5],[w2,w60,w7,w3,w0,w1],[w2,w60,w34,w3,w0,w4,w1],[w2,w60,w3,w0,w4,w1,w9],[w2,w29,w3,w0,w4,w1],[w2,w124,w7,w3,w0,w1,w5],[w2,w49,w3,w0,w4,w1,w9,w8],[w2,w49,w3,w27,w4,w1,w8],[w2,w181,w3,w0,w4,w1,w9,w5],[w2,w181,w3,w0,w4,w1,w5],[w2,w395,w3,w0,w4,w1,w5],[w2,w150,w3,w0,w4,w1,w8],[w2,w125,w7,w0,w1,w5],[w2,w125,w3,w0,w4,w1,w8],[w2,w7,w183,w3,w0,w1,w5],[w2,w7,w398,w3,w0,w1],[w2,w7,w23,w0,w1,w9,w5],[w2,w7,w23,w0,w1,w5],[w2,w7,w19,w0,w1,w13,w5],[w2,w7,w19,w0,w1,w5],[w2,w7,w3,w98,w0,w1,w5],[w2,w7,w3,w413,w0,w5],[w2,w7,w3,w186,w0,w1,w5],[w2,w7,w3,w415,w0,w1],[w2,w7,w3,w154,w0,w1,w5],[w2,w7,w3,w424,w0,w1],[w2,w7,w3,w31,w6,w0,w1,w5],[w2,w7,w3,w264,w0,w1,w5],[w2,w7,w3,w6,w0,w38,w1,w5],[w2,w7,w3,w6,w0,w1,w9,w5],[w2,w7,w3,w6,w0,w1,w48,w5],[w2,w7,w3,w6,w0,w1,w13,w5],[w2,w7,w3,w6,w0,w1,w8],[w2,w7,w3,w0,w191,w1],[w2,w7,w3,w0,w193,w1,w5],[w2,w7,w3,w0,w35,w1,w5],[w2,w7,w3,w0,w99,w1],[w2,w7,w3,w0,w27,w1,w50,w5],[w2,w7,w3,w0,w27,w1,w8],[w2,w7,w3,w0,w37,w1,w9,w5],[w2,w7,w3,w0,w37,w1,w8],[w2,w7,w3,w0,w38,w1,w5],[w2,w7,w3,w0,w1,w101,w5],[w2,w7,w3,w0,w1,w161,w5],[w2,w7,w3,w0,w1,w482,w5],[w2,w7,w3,w0,w1,w132,w5],[w2,w7,w3,w0,w1,w484,w5],[w2,w7,w3,w0,w1,w36,w5],[w2,w7,w3,w0,w1,w90,w5],[w2,w7,w3,w0,w1,w39,w5],[w2,w7,w3,w0,w1,w91,w5],[w2,w7,w3,w0,w1,w9,w8],[w2,w7,w3,w0,w1,w50,w8],[w2,w7,w3,w0,w1,w48,w5],[w2,w7,w3,w0,w1,w134,w5],[w2,w7,w3,w0,w1,w13,w8],[w2,w7,w3,w0,w1,w92,w5],[w2,w7,w3,w0,w1,w203,w5],[w2,w7,w3,w0,w132,w5],[w2,w7,w3,w156,w1,w5],[w2,w7,w3,w27,w1,w13,w5],[w2,w7,w3,w37,w1,w13,w5],[w2,w183,w3,w0,w1,w5],[w2,w34,w3,w0,w4,w36,w5],[w2,w34,w3,w0,w4,w90,w5],[w2,w34,w3,w0,w4,w39,w5],[w2,w34,w3,w0,w4,w91,w5],[w2,w126,w3,w0,w4,w1,w36,w5],[w2,w126,w3,w0,w4,w1,w5],[w2,w405,w3,w0,w4,w1,w5],[w2,w105,w3,w0,w4,w1,w8],[w2,w74,w3,w0,w4,w1,w39,w5],[w2,w74,w3,w0,w4,w1,w5],[w2,w153,w3,w0,w4,w1,w91,w5],[w2,w153,w3,w0,w4,w1,w5],[w2,w23,w3,w0,w196,w4,w1,w5],[w2,w23,w3,w0,w4,w1,w9,w8],[w2,w23,w3,w0,w4,w1,w13,w5],[w2,w23,w3,w0,w4,w1,w92,w5],[w2,w23,w3,w0,w4,w1,w8],[w2,w256,w3,w0,w4,w1,w5],[w2,w19,w3,w0,w4,w1,w9,w5],[w2,w19,w3,w0,w4,w1,w8],[w2,w19,w3,w27,w4,w1,w5],[w2,w407,w0,w4,w1,w5],[w2,w185,w3,w0,w4,w1,w9,w5],[w2,w185,w3,w0,w4,w1,w5],[w2,w3,w98,w0,w1,w5],[w2,w3,w418,w0,w4,w1,w5],[w2,w3,w420,w0,w4,w1,w5],[w2,w3,w427,w0,w4,w1,w5],[w2,w3,w117,w0,w4,w1,w8],[w2,w3,w260,w0,w1,w5],[w2,w3,w261,w0,w4,w1,w5],[w2,w3,w31,w6,w0,w1,w5],[w2,w3,w264,w0,w1,w5],[w2,w3,w435,w0,w1,w5],[w2,w3,w6,w0,w37,w1,w5],[w2,w3,w6,w0,w38,w1,w5],[w2,w3,w6,w0,w1,w9,w5],[w2,w3,w6,w0,w1,w50,w5],[w2,w3,w6,w0,w1,w48,w5],[w2,w3,w6,w0,w1,w13,w5],[w2,w3,w6,w0,w1,w8],[w2,w3,w436,w0,w4,w1,w5],[w2,w3,w437,w0,w4,w1,w5],[w2,w3,w190,w0,w4,w1,w9,w8],[w2,w3,w190,w4,w1,w92,w5],[w2,w3,w443,w0,w4,w1,w5],[w2,w3,w0,w447,w4,w1,w9],[w2,w3,w0,w108,w99,w1],[w2,w3,w0,w108,w1,w9,w5],[w2,w3,w0,w108,w1,w289],[w2,w3,w0,w108,w1,w8],[w2,w3,w0,w455,w1,w5],[w2,w3,w0,w195,w4,w1,w9,w5],[w2,w3,w0,w195,w4,w1,w5],[w2,w3,w0,w99,w4,w1,w9],[w2,w3,w0,w129,w4,w1],[w2,w3,w0,w462,w1,w5],[w2,w3,w0,w37,w1,w50,w5],[w2,w3,w0,w109,w1,w9,w5],[w2,w3,w0,w109,w1,w13,w5],[w2,w3,w0,w109,w1,w8],[w2,w3,w0,w4,w1,w481,w5],[w2,w3,w0,w4,w1,w483,w5],[w2,w3,w0,w4,w1,w202,w8],[w2,w3,w0,w4,w1,w36,w8],[w2,w3,w0,w4,w1,w36,w291],[w2,w3,w0,w4,w1,w62,w8],[w2,w3,w0,w4,w1,w39,w8],[w2,w3,w0,w4,w1,w486,w5],[w2,w3,w0,w4,w1,w286,w5],[w2,w3,w0,w4,w1,w9,w287],[w2,w3,w0,w4,w1,w68],[w2,w3,w0,w4,w1,w491,w5],[w2,w3,w0,w4,w1,w133,w8],[w2,w3,w0,w4,w1,w492,w5],[w2,w3,w0,w4,w1,w497,w5],[w2,w3,w0,w4,w1,w135],[w2,w3,w0,w4,w36,w9,w5],[w2,w3,w0,w4,w90,w9,w5],[w2,w3,w0,w4,w39,w8],[w2,w3,w0,w4,w9,w134,w5],[w2,w3,w0,w4,w9,w13,w8],[w2,w3,w451,w4,w1,w5],[w2,w3,w99,w27,w4,w1],[w2,w3,w271,w4,w1,w5],[w2,w3,w460,w4,w1,w5],[w2,w3,w27,w4,w1,w39,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 356) (nx := stop_x_6) (decHints stop_P 8239 [0x1b11b11b1b0e01b,0xe181e787005e4be,0x174e189c1df81177,0x18282081df81880e,0x74b87171883b887b,0x11b10e1b6b2271b7,0xe2771010771b71b,0x7b5b45b47b872020,0x42b770e181e781e7,0xe54040442b92b955,0xb788441010440500,0x71b91b92271b74b4,0x720200e20e70701b,0xe781e77b5b45b4,0x92b2b2242b070e18,0xe20e40401e42b92b,0x481410e480e40200,0x811770e181e7871e,0xf3b81b81b81ac1df,0xbf81d71df78718e3,0x8181880e18112823,0x419195545b74b4b8,0x45b40500e5845b48,0xe44e01074b4b7884,0x41e10afe01e71e11,0x456b6b5545b3e11e,0x41e57b45b0403b1e,0x773b3b4410010141,0x5e2b1e41e5144144,0x83b885e45e502fe4,0x5e1b1e21771773b8,0x21e75e203fe71b77,0xf0e77b1e77b887b7,0x441445500550e782,0x422b2b21e2b1e41,0x4402020505040404,0x27b781df7b2de400,0xb0e06b004b94b97b,0x74b7fb6001e42e00,0x2f70e00b00400667,0x94b91e07fb441e08,0x3e45e00b00b0e04b,0x166774b70b670b00,0x54040442b92b9551,0x8445b45b0e40500e,0x2e0896b6b9785b78,0x77b90df73b6001e4,0x4006b6b0e06b0066,0xb6b973b0e0700800,0xf7fb7001e42e0896,0xe0806b6b1e01e7b7,0x9a1df90a2c0a7fb1,0x1e270f2a2001e59a,0x6bf5bf022e0110e0,0x4c6b996b2a00a0e0,0x2d7f24c2001e52e0,0x4c0e06b6b06b001e,0x2df75c640b24c1e0,0xad2b1e41e2667733,0xb483e4247442bad,0xa29a892a1e275c44,0x2a2005a9c51e20c2,0x8110e20a0e01e24b,0xb412df982a2ac002,0xffb2cc9181bcf09a,0xe09d0ab12f10105b,0x9ab04f98c1df0ab2,0x1e2cc2ab2001e5,0x1e0ab050fb0e06bf,0x2ab43fab1e01ab02,0x660e3442b3445343,0xb7b5c1e50081e45,0x671c6771b1b66227,0x77b7271e27700776,0x540b40b65c071c1c,0x6044091190110500,0xe45667b0e4ba81df,0x87bb81df1e540b81,0xe0fbfb01fb100fb8,0x99055b5b56b6bfb0,0x81df22fb0e4bfb20,0x81dffbfb091dffbd,0xe81df4cfb881e4cc,0xfb884cfb0b0b0efb,0x1194334200270bfb,0xe72070e10c006609,0xb70c0c71e270b81,0x4409119411420024,0xb83e426670e18b60,0xf5c3f078b1e24740,0xb191df06f438cfac,0xcf2257f4b8b8b0b0,0x71bdcdc1b68b8b68,0x8b7bea0df8b7b766,0x7b7b0b0b87b7b88b,0xfed0df7bf7b891df,0xb8b78b68bd2f391d,0xc0152c1df58bf0b0,0x9f55b5b4db91df89,0x5907f0f1df955b58,0x3c1df5191df0e05,0xf0e4b85f20550011,0x3e59bfa91df5227b,0x80e55b59c585506f,0x9911001e353f99f5,0x35533391df0e0c5c,0x3b5335355c3b0e53,0xd9b8b59cf50040e5,0xc04420f89f334d44,0x40047b8b7b430b65,0x54330e483b71c4,0x8b60440911901105,0x435b3e45667b0e4b,0x1df8b8b33535548b,0xb9c1e8bacf0c0c76,0x68b0e7b5c1c9c4b4,0x9c8b8be70dfe70df,0xb8b5c5c9cc71df9c,0xb0e8b71f5c9c85f8,0x1136c1df2219f337,0x68b8b13311b111b3,0xf3b833acac777b0e,0x3b99f0b0b338d71d,0x1040b18b338bf1f3,0x550b33b80b5c0043,0xb0b33440b80e30b,0x8250e24b780df0e2,0xdf221b1b1e0220b2,0xe20200e20b2e2780,0xe2842df2252e295,0x20220209b0df20e0,0xebeb502202202020,0xcc1e288f88e91df5,0x2cc0e251e2eb5852,0x1220e133112212e,0x5221c221b1b1e21e,0x1e044e010021c1c2,0xe71e11e43e070101,0xfe01e71e11e45e01,0x1e11e41e1be0701,0xe03e11e21e01e21e,0xe15e01e11e50103f,0xc0df6b4e0be45e01,0xe632b6b3be06ae0e,0x6b2e06b663abf631,0x708080e06b96b96b,0xb7677678001e43e0,0xbbbb22bb1b711b13,0x781b81b81b81b1e6,0xdb7873b7871e6272,0x82db2bb82bb3b1e6,0x96b90e6b90df6e62,0x5e06b6b0e06b006b,0x1e7b7f7fb7001e4,0xbb7bb7717bb7fb3e,0x7b77b720e722c1f2,0x227727db787fb787,0x6b96b6b1e077db7b,0x2e78001e49e06b9,0x81e06b96b96b6b1e,0x112e78001e43e080,0xe54040442b92b955,0x8788448480e40500,0x22bb1b711b1bb778,0xb81b7b1beb1bbbbb,0x77b7272781b81b81,0xb27bdb787fb7877b,0x282db2bb82bbfb2c,0xb7f88b7f7bfb887b,0xc60df92e0a0e7b7f,0x1e270f2a2001e59a,0x21e0a050e0110e0,0xbf68b0142a1e0a9f,0x119011050050440b,0xb0e4b4a1df604409,0xf50f550f2e454667,0xe07b5a1df1e53a1d,0x93e020991e0c0f91,0x5bf07cf05050909,0xb3f94cf91e500202,0xe2a64fc9fa1e51e2,0x501e55b90e52dbf1,0xe50501e5951b550,0x2cf959b995cf0e59,0xc0c2a3c1cfaa0f55,0xa60df0e0d1febf20,0x20a0a1e0500a60df,0x9c60df95e0cb1df0,0xe02e2fbf001e57d,0xe07cf020aa2e011,0x5eaf9c9f9a0a0e05,0x60df992e2b9f001e,0xa1df0c60df090e1c,0xc9f00e94cf1b1b1,0xf9a9a1e95cfc81df,0xa3f51cf53c3cca0d,0xe520c0c27af0cf99,0xbbf5050500e50e10,0x1e5fb1df5853a1df,0x1cf93c3c52cf5050,0xfd9f55a5a0e509f9,0x60df2aa220c0c2d1,0x2c1fbb1211760df7,0xc70f2a2fbf2cb2cb,0x7b1dfdbf270fdb20,0xb2c1fbbdaf20c1df,0xdb20c2a2b9f2cb2c,0xabb0cfacbbbebfcb,0xacbd9fa70f0c0cbb,0x270f70f0c0c70fcb,0xa7181fbf17787d0e,0x1df33710b8163b9f,0xe09be0992e0d9f5a,0xdf3cf1e522e06bf6,0x21e51e298f22f6b1,0xe454a40e27b1df3e,0xf599007b41140e10,0xaa7b44a1e56cf50,0x1df050502e90f5f9,0xe01b2021b0a9f0cb,0x2992227f2e959950,0xab1df505fbb1df52,0xfdfd2a8f26feb1df,0x25fd293f5fb1df52,0x63f2fd0c1dffd2,0xe06e2121220200e2,0x200e201b2200e20,0xb51b1b5202020202,0xf3e29b5851e21e1,0x2c1df43004330e27,0xc3f050e306f059cf,0x4b60550911903305,0xd0df5980df4e564b,0xdf5a80df553c1dff,0x53e100aa0073f6c1,0xcf022aa2211005aa,0x505055ffb08c1dfb,0xe153b3b520201010,0x253b21e12fb82f21,0x24c5e2a9912124e1,0x1c221c0011fb2332,0x96b90e6b06b002a,0xf001e53e04c04c2e,0xb96b52b112e29c1d,0xe50501e50501e596,0xa6fac1df554c54c0,0xbb21bb1bb22dbdb2,0xdb2ebbcbbbbbcb0e,0xcb2d3f22bb22bbdb,0x2db24c29c1df2cb2,0xbbb2bbbb2cb2cbdb,0xbac1dfcb2db2db2b,0xfd7fdbdbd7fcb4cc,0x2f57d77f0140e2d7,0x62f011011fbc1df6,0x4b61001911903305,0xe5cc1df7d2e564b,0x5151550055000ea,0x2b5502255223e50,0x52020505050500e5,0x21e522b2b21e2b1e,0x9b29bec1df9b2255,0x1b111b6330e67337,0xb4b4b170df10b0b1,0x1dfeb9b660ecb9b9,0x70df30f21f2e9bec,0x5011066170df69b1,0x6100191190440500,0xa7b44a1e54464b4b,0xb1b22612dfeb1e2a,0x22ff1df8219b2e2b,0xe2dcfeb2db24b211,0xdb229beb23b223b2,0x12df3213322db9b2,0xb20e12232e211337,0x30e20e3db20c2bb3,0x10b8139b223b2232,0x30e6abf3626333b3,0x73b7368b633632df,0x6338b3323228b0e,0xb4c80e050e0ac,0x29f5e02ac00332,0xdf025e0942df005,0xf0e53d1df55de07b,0x2b8f36f1d1df0d1d,0x330e2dcf3e21e51e,0xb70e177372e36726,0x71133432df371bb1,0x3b3b770e3278b74b,0x8b23223b28b73377,0x370e133272733733,0x336371bb1b70e177,0x781e70e3728b6671,0x338b33232270b0e3,0x3443e03012e0733b,0x418fe07733000e6b,0xf03e31e736b1e39e,0xb4c80e050e0e9,0x20b2500221b1b002,0xdf0052e0161df5e0,0xde06b0df022e0a42,0xc22caf884d1df1e5,0x2cc2e25221e50e2c,0x10e0110031c0e00e,0x224b21c1b1b1e020,0xb551e31e53321c25,0xb58b51e35b555b5,0x330911903305005,0x102fe2335564b4b6,0x21e11e1b6e1be21e,0xe3b339b9b335e11e,0x1e367268b8b33cb1,0x4b4b8b13311b111b,0x2330e8b9b33b9b8b,0x1491df3e71df5b11,0xb341f35b5d1df441,0xf932df5113633442,0x5111e56cf1e5a32d,0x151df7f1df9770df,0x50cc1df5bc1df9,0x124b4b2100105505,0x3411bd5115d1f50e,0xe430e49c5b0e454,0x42b2b4422c50df8b,0x448b1e57b0e4b8b4,0x2b32df2b4e27b8b3,0x522b1e29f1df10fe,0x24241e55e21e2b1e,0x22626032df5c262e,0x55c420b22102df5c,0xb3c3c2b44557d1df,0xc3c5520b1e280e22,0x767670b0b40b2e43,0xb0b2b68f0b3e45e2,0xb7b8b8bc5f7b4482,0xb66031df2e6cb9b9,0x71dfeb7b1a0df9c7,0xc1df5c7bad1df7bf,0xb6c5f1e637f9b9bd,0x6231df7e6eb9c9ce,0x1a0df9c9b8d1dfeb,0x1f51f9b9d1df5c9b,0xeb0e6bd1df3e69b8,0xdf8cd1df119ceb9c,0xe8011a7a1df88c32,0xb5b5a00a06ba8001,0xa2e124b4b2100155,0xc60b610bacac11a8,0x6338b8b7b3b3676a,0xbcb33bcb238b60e3,0x340040a6338b0e33,0x330e5350505dd1df,0xb4b6100191190330,0x503358b33553364,0x1190110335b1e535,0x3553364b4b604409,0x3e33b1e237726263,0x8b133121121bb1b2,0xe33b3b0e23324b2,0x5005007338b28b32,0x2050505050550550,0x21e5000e51515520,0xced1df3b1e522552,0x25521e523c9c23b3,0x67d1f23bfd1df9c2,0xe33b7b3b3b7b7b67,0x7b37b31131b111b3,0xf3bcb338b4b4b8b1,0x2338bcb33b3bfd1d,0x1e21e81e506b9e0,0xe2802e218811e51e,0x1e1b0e11e21e103f,0xf5e11e23e15e23e1,0xa0e088f32df8902d,0x221e02c1e8110ea0,0xf02882880035f585,0xdfd32dfa02df3e1d,0x2c0065f817f0042,0xf82020a0805050a0,0x84e1df517d81b60d,0xf5e1df52882a88a5,0x5220d0d22008a538,0xa6e1df82250d2a58,0x9f5b558d02dfd4f2,0xb1e85b1189f55b53,0xa5a58800e53b85b5,0x1df55b85b0e8550e,0x4d0547f85e02df8e,0x7f55ae1df55faf05,0x5b14d8859c5a5859,0x8f55bbe1df5b515b,0x58a5a5b51e8a88ae,0xb5a55b5289c4d285,0xe083f8aecf8a5b55,0xdf2b1e5006b02b58,0x5021e01e23b2bf02,0x52de1df1e218811e,0x2b1e54e15e51e19e,0x9e11e59b2e51e11e,0xacbf2b212df9b2e5,0x2b2b1e1fb07f1df0,0x8a10101eb2b12b11,0xb2112b1e152b2b5a,0xe21182b12b1124b4,0x21e2b1e52e22b05f,0xf1e50e2af1df00fe,0xb080a9a1dffb412d,0xa0dffb113b3b3e1f,0x5b5a8a100e10101d,0x1124b4b2011055b,0xe1b1e51e201b05fe,0xbf1df3e26e021e01,0xf09ab1dffb1e50e2,0x1ab912df0909e32d,0x4f1df2cc56f1df8a,0x50e01017e03f1df1,0x1e5021e01e21e11e,0xbbb1df2b111e21e1,0x55b50c0f55b52b2,0xf8f904f906d7cf80,0xf819818103e1df01,0x6d560dff8ffbeb1d,0x1df2b184f1df0c0f,0x5d22dfa91df02bfb,0x5145f9b22df92b2b,0x5f1df8155b08e1df,0xb1bbb21b207f5b5b,0xbbbbb0c1dfbbdbfb,0xbabcccc88ebeb1b1,0xabcbbb222dfcb22a,0xcdbdbbbabbb722df,0xbbabb2121e50df1c,0xdf9b3b3b9bbbccbb,0xcc174f832f8113f1,0x4e104fe20ecc4b4b,0x1e15e21e11e21e1b,0x1df2b122df7e11e2,0x1179f05b02b5baba,0xa12b112b52b52b2b,0x1e1a8a10a0a0ad5b,0x124b4b2112b2e12b,0x5b955b1150503e51,0x159c510505451df9,0xe01124b4b201101e,0x1e20e51b5501b09f,0xf221e51e29e01e1b,0x9ed1df93b0e2cf1d,0x23b21ecb5b55b581,0x1b3b3b9ccb3b9b3b,0xdf3bcb3bcbcb1b3b,0x9ccb3ba3b23b2fd1,0x113b3bcb3b3b22cb,0x23b4b4bcb1cb83b8,0xe1df9132df542df2,0x2df5b2b5b2b5b554,0x3b23bebbbebfeb22,0xb3b1b3b1b3b3beb2,0x1213beb9ceb0e3b9,0xb881b1bbb9cbb3b2,0xb3b4b4beb18813be,0xb3b2e52b2b6e51b1,0x501015b155eb2b2,0x85b15b555b5b55eb,0x6b9e03b3b24b4b21,0x55023e0898988580,0x24b281e282005151,0x91e1b21b0e20209e,0x220200e21b21b91b,0xb14b8185b5b8221b,0x181e280e23b24b84,0x81818806b7e0220e,0x2003e5022e0180e0,0x505e51e24b281e28,0xb12b11e2b0e52b50,0x3e58050101811e52,0xe8df1df0e855151,0x20205e280e4b829b,0xb11b10e1b9b21b0e,0x2202010181221b21,0x9b25b55b59b8221b,0x2b5220e181e280e2,0xb52b50503e5742df,0x80500e52b92b92b2,0x829b1e85510100e5,0x2842df1b0e280e4b,0x91b1b21b0e20203e,0x220200e21b21b91b,0x9b25b55b589b221b,0xb0020e1800e280e2,0xb52b02b9e0942df2,0x1df80e02b92b92b2,0x8001510e5022e01e,0x42df1b03e2ff1df2,0xb91b91b1b01b9e0a,0x2e02e1df80e021b1,0xe181e2820024e502,0x88b42df8622df220,0x1811880e1211ab9f,0x26e1df8aa181b81b,0x883b889b18a8aa2a,0xf8722df224b82121,0x183b11fb28218a0c,0x1a81e1a1880e11b1,0x81b11b1883b889b8,0xfb6dc9f804f21b4b,0xb0b2e8132dfab88,0x5b5880801018186d,0x206e24b4b21e85b5,0xb92b2b52b22b0e20,0x7e1df81e22b2b92,0x1510e580e5220202,0xf220e181e281e258,0x18f3f3bad9f8a22d,0xb81b81881199f282,0xa8aa2a2ecf8aa181,0xb4b88181880e1811,0x5895b955b5b2e524,0x5805050ce1df5b0e,0x2df24b4b288555b5,0x1df05b04d1cf2bb2,0xb2b5b0e2b5b2bd9,0xb8805b01015b183b,0x4b4b2882b2b5b0e2,0x55e2b4e52b07fe52,0x889e582e50e1df2e,0x107fe09b88ef1df,0x26e0501e21e11e5,0x503e53e11e21e11e,0x2e52b2b55b55b5b0,0x15155eb55ae1df5b,0x2df223b3b5510010,0xb552b5b4d2cf2bd2,0x92b90e2b82b555b2,0xe1df5b4d83b82b5b,0x11912b12b885b5bb,0x50cfe01b1b885519,0x51e026e01e21e81e,0x5350e2002df3e21e,0x60e3532b34450e35,0xe0c5c99110055856,0x21b1b6620b5e29b0,0x3220022826621c62,0x20e11c1c2999b23,0xdf23002b344035e,0x2299111e08033a9,0x1c6006b6b5500b5e,0x1c9925331e080662,0xb0b50b65c04320e1,0xb2e50509b402df9,0xdf60440911901105,0xe585669b0e4b202,0x209b302df3c3c0b,0x609119433420b2e2,0xb0e282020e1db006,0x1212dbdb2a0fa0f0,0xb1b26336771e2772,0x2db1a2211221121b,0xb91fa2e28227b24b,0x77f0fadbdb7ba2d,0x7e0602df0b00b80e,0x261e09119411400b,0x3c0b0e01e1df8062,0x22702df2502df3c,0x2e0f20b00b861c0e,0xe09119433400b7e0,0xe1df80620e1e0f61,0x352e0f20e50b0e02,0x20ba0b82715e1df4,0x853802df0b850401,0x81df7d72fa17170b,0x1b111b6336a0b220,0x8a274be0f172a11a,0x802dfa1f3ea6e1df,0x202022a7de0fe0fa,0x4409119411420b8e,0x1df8252620e18b60,0xb3c3c25220b0e27e,0xdf0b50b804400328,0xf387fa19f7ac7c02,0x11e3c02df3bf3ba7,0x139b31131b111b31,0x33aaecf8a332668b,0x3b338b330baf2f3a,0x400335530e5008b3,0x355ae1df5b533664,0xe418fe0335b38b53,0x403e31e736b1e39,0x32e50500b50b8044,0x4b60440911903303,0x355ce1df5b53364b,0x205fe05ee0338b53,0x34f012df3b1e51e0,0x112df3e21e51e23b,0x303433b3e40400e2,0x911901105355440,0xe30303364b4b6044,0x553b535050530e50,0xc604409119011033,0x333b335669b0e4b5,0x341e2820205e2020,0xe11c00660911943,0x21c1c2a0f1c9b202,0x1dfeb0e7b1e6cb7b,0x323ac0df7b7bac78,0xb1b111b63361ecb7,0x4b7b17b0b7b0b117,0xe518fe066ac6ac4b,0xdf3e21e51e21e2b1,0x3b6e032e00e2612,0x62261e0911941140,0xc3cf33712df233b3,0xbfb90ab09ab900e7,0xab812df49f0d1dff,0xdf4d1dfabab242df,0x7c11ab107c0abe91,0x22dfab584fabab7c,0xabab55ababe22df3,0x2df22ababccdbab2,0xfababb12df0eaba1,0xfe0ababc12dfe5,0x11e21e11e507fe01,0x11b08fe03e11e21e,0xe21e1b1e51e02be0,0x92e50e2cc3e21e51,0x2b2b505050552b55,0xbfb0df51b55542df,0x50558f0e50502e55,0xb1b66f132df55050,0xdf2b1b55d22df951,0x2df22beb2ab2bb22,0x3d1df552b2e5eb22,0xeb55642df2b2b0e5,0xe80df2e55be80df5,0xe525f0e505050c0f,0x5f5ebeb76f232df0,0xfab670df55f22df2,0xf2dbdb2ab5afc22d,0x8009d2e0b6f422d,0x2020ab0ab2e0505,0xdf902df2e01450df,0xf918f812df2e0a02,0x2622df001e5ab904,0xb0882b2b2e94cf2e,0x91dffbd81df004ff,0x1e9110c0df11b1b0,0x56f1912df3b3b090,0x51b1b1ab004f0101,0x722df99e6f5b22df,0x7f6b1df2dbdb2c6f,0xf881bf1d1df880ee,0x88091dff81dfd81d,0xfab560df560dfe7f,0xc0f560dfc0f0ee7,0xf9af232df0e7f06b,0xb0b0eab42faba12d,0x2f84ff6f5c22df50,0x52dbdb2e4f922df4,0x50505869f1e52b2e,0xdf1859bfb91df50,0x2dfd02df1e511db,0x12df5f22df05050e,0x1fc22dfd12df94fb,0xdf55ab5ab0e5c8f0,0x1df22dbdb2f4fa22,0xbb24f224f2224f7b,0xf259fcb2cbdcf20e,0x2ab80f2b42df622d,0xdf124fccdb2dbcc,0xcb2cb24f21ab21e5,0xcdb224f7c224fab2,0x5f422dfcbcc2db2c,0xf922dfc12dfabcb1,0xbccdbdbccaba4f46,0xdbcccbabcba22dfa,0x4334be00e2ccccdb,0x5620e11c61e09119,0xdf0e54d0e521c20e,0x1190330550303770,0x1acac64b4b604409,0x530e47b630b310b8,0x10363344aaf30e45,0x22020237330e7310,0x990b0e10b9433423,0x332e70e347741001,0xf371e32e23220e37,0x1b5b1b767633532d,0x31e79e418fe0735b,0xb91e45e03033e07e,0x16fe01e733006b96,0x27273e31e71e39e4,0x871e311b713b71e3,0x23b3b2bb1b1e38b7,0x8b6e32828b3bb1e3,0x15e473381b81b5e3,0xe41e51e13e55e47e,0xe11e2b1e11e41e11,0x6e07006bbe012bf3,0x367761e091191414,0x6b1e07c50df42e03,0xdf371e45e03031e0,0xb1b6b1b767633532,0x8b70bf2e32727006,0x281df3b73b3b78b7,0xb2fcf3b28b28b5e3,0xe38b3361f1e323b3,0xe51e1de57e31e3b9,0x19b2e53e15e57e15,0xb2b95cf3e11e2b1e,0x9e81df132df2b3b3,0x2b52b2b82b3e9119,0x11512b12b1b2b3b5,0x1b1b3b3b991b2b15,0x6b1e4145e01012e0,0x411442e70e1002e1,0x4110505515540401,0xe1412b92b92b1e1,0xb7272770b0b77b0b,0x27bdb70b77e17b73,0x1e12bbbb2bb1b23b,0xb7b3b1b20b2db1bb,0xb0b0bc70df7b1e11,0x81b0b1b1e1c70df3,0x96b6b5e400fe0711,0x70b6770c70b00191,0x6b6b3e400fe0660e,0x70b60e70b7001919,0x13e21211e266774b,0xb0b36360ba20b17,0xe2a12121bb21b0ba,0x313130b83b64b260,0x320b2302df0b33b8,0x11b11b0b3361310e,0x5c0b82a0df7e6363,0x5c2a0df88b0b0b7b,0x4e60c0b0b402df0b,0xd5e64b0b4b80b80b,0xb1a12ea1710e787,0x11b11ba0e0b3636a,0xb383b63674b61e7,0xdf30b233b8131337,0x3361312e320b2502,0xe636311b11b30b0b,0x33e45e033e035e02,0x3a90df730019196b,0x5e033e035e067763,0xdf730019196b33e4,0xb40b2e4677633432,0xb2bd6f0b3e45e20,0x2727677670b4482b,0xdf1b73a0dfdc71e6,0xc70b75c770b77381,0xdfdc29f1df1b1e65,0x2f0b2102df5c23a0,0x8fce620b2b02df20,0xb1bdc81bdc0b1b7,0x770e3733770e681b,0x3430b42702022322,0x744733738719192e,0x70b730b83b63470b,0xe31313a3aab81df,0x6311b11b0b336131,0x353554040442e63,0xb633441919404003,0x3031e50b0e464b4,0xb60b0b4419194040,0xb3b762e3272764b4,0x532df33481df1b73,0xdf1b1e38b70b70e3,0x340f1e323b3b2cf1,0x31b5e368e320b28b,0xb0404463381b0b1b,0x42b2b0b0e43e5340,0xb07077660b0b0400,0x7b766273e2770b70,0x6770b06006871b1b,0x3632df36272760b6,0x74bf87e90df3b766,0xf86336db70b7330b,0x2df2e90df3b2ff1d,0x2db28d0b2702df60,0x363663636363620b,0xb0b880b0b8a90df,0x2440b04032e43e68,0x2b2b440b40b0e43e,0xf330b6670b640040,0x180b0b0e37118175,0xb33c02df0b802df,0x33630b1e130b1133,0x4ae06b0afe030b66,0x47e03e31e61e39e,0x31e61e404fe06b4e,0xefe046e01e35e43e,0x3e31e636b1e39e40,0xb1e39e40efe046e0,0x1e49e0403e31e736,0x6633632df63002b3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:=[[w2,w3,w27,w4,w1,w133,w5],[w115,w3,w0,w4,w1,w5],[w7,w3,w6,w0,w1,w9,w5],[w3,w117,w0,w4,w1,w9,w5],[w3,w6,w0,w1,w9,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 356) (nx := stop_x_6) (decHints stop_P 201 [0x30044335355001e4,0x6f5506f6633442b,0x8b8b0b1e31e5b1e3,0x55b5b506f5b1e30b,0x1e5bde358b50b1e3,0x58542df500ab83e3,0xdf288289898891e8,0xd32df86d86d6d450,0x19119181e32df1e8,0x414143e522880055,0x7bac002b2b441411,0x59d0ab0450df9d66,0x9d9d09d809dab050,0xd09d80042dff32df,0xc31df642df502029,0xfab86f88242dfab5,0x20d0d2ab9889442d,0xd252f55855ab585,0x8f28b42df820e025,0x2288222]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 517 = stop_d_7.length := by decide +kernel
def stop_d_8_0:=[[w294,w2,w3,w0,w4,w1,w5],[w93,w11,w2,w3,w0,w4,w1,w5],[w93,w2,w3,w0,w4,w1,w5],[w56,w11,w2,w3,w0,w4,w1,w5],[w56,w25,w2,w3,w0,w4,w1,w5],[w56,w2,w3,w0,w4,w1,w9,w5],[w56,w2,w3,w0,w4,w1,w5],[w207,w2,w3,w0,w4,w1,w9,w5],[w297,w2,w3,w0,w4,w1,w9,w5],[w136,w11,w2,w3,w0,w4,w1,w5],[w136,w2,w3,w0,w4,w1,w5],[w26,w11,w2,w3,w0,w4,w1,w5],[w26,w17,w2,w3,w0,w4,w1],[w26,w10,w2,w3,w0,w1,w5],[w26,w16,w2,w3,w0,w4,w5],[w26,w2,w7,w3,w0,w1,w5],[w26,w2,w3,w0,w109,w1,w5],[w26,w2,w3,w0,w4,w1,w9,w5],[w26,w2,w3,w0,w4,w1,w13,w5],[w26,w2,w3,w0,w4,w1,w8],[w26,w2,w3,w0,w4,w9,w5],[w302,w2,w3,w0,w4,w1,w5],[w208,w11,w2,w3,w0,w4,w1,w5],[w306,w11,w2,w3,w0,w4,w1,w5],[w11,w32,w2,w3,w0,w4,w1,w5],[w11,w17,w2,w3,w0,w4,w1],[w11,w17,w2,w3,w0,w4,w1,w5],[w11,w33,w2,w3,w0,w4,w1,w5],[w11,w30,w2,w3,w0,w4,w5],[w11,w71,w2,w3,w0,w4,w1,w5],[w11,w14,w2,w3,w0,w4,w1,w5],[w11,w10,w2,w3,w0,w1,w5],[w11,w16,w2,w3,w0,w4,w5],[w11,w64,w2,w3,w0,w4,w1,w5],[w11,w21,w2,w3,w0,w4,w1,w5],[w11,w66,w2,w3,w0,w4,w1,w5],[w11,w2,w3,w75,w0,w4,w1,w5],[w11,w2,w3,w0,w27,w4,w1,w5],[w11,w2,w3,w0,w4,w1,w9,w5],[w11,w2,w3,w0,w4,w1,w13,w5],[w11,w2,w3,w0,w4,w1,w8],[w11,w2,w3,w0,w4,w9,w5],[w11,w2,w3,w0,w4,w13,w5],[w11,w2,w3,w0,w4,w8],[w307,w2,w3,w0,w4,w1,w5],[w32,w10,w2,w3,w0,w1,w5],[w32,w2,w7,w3,w0,w1,w5],[w32,w2,w3,w0,w4,w1,w9,w5],[w32,w2,w3,w0,w4,w1,w8],[w32,w2,w3,w27,w4,w1,w5],[w210,w2,w3,w0,w4,w1,w5],[w17,w33,w2,w3,w0,w4,w1],[w17,w58,w2,w3,w0,w4,w1],[w17,w25,w2,w3,w0,w4,w1],[w17,w10,w2,w3,w0,w1],[w17,w10,w2,w3,w0,w1,w5],[w17,w12,w2,w3,w0,w4,w1],[w17,w147,w2,w3,w0,w4,w1],[w17,w2,w148,w3,w0,w4,w1],[w17,w2,w7,w3,w0,w1],[w17,w2,w7,w3,w0,w1,w5],[w17,w2,w254,w3,w0,w4,w1],[w17,w2,w3,w0,w27,w4,w1],[w17,w2,w3,w0,w4,w1,w9],[w17,w2,w3,w0,w4,w1,w9,w5],[w17,w2,w3,w0,w4,w1,w13],[w320,w2,w3,w0,w4,w1,w5],[w322,w2,w3,w0,w4,w1,w5],[w33,w14,w2,w3,w4,w1,w5],[w33,w10,w2,w3,w0,w1,w5],[w33,w2,w7,w3,w0,w1,w5],[w33,w2,w3,w0,w108,w1,w5],[w33,w2,w3,w0,w99,w4,w1],[w33,w2,w3,w0,w4,w1,w9,w5],[w33,w2,w3,w0,w4,w1,w289],[w33,w2,w3,w0,w4,w1,w8],[w33,w2,w3,w27,w4,w1,w5],[w324,w2,w3,w0,w4,w1,w5],[w325,w2,w3,w0,w4,w1,w5],[w58,w14,w2,w3,w4,w1,w5],[w58,w10,w2,w3,w0,w1,w5],[w58,w2,w3,w0,w4,w1,w9,w5],[w58,w2,w3,w0,w4,w1,w8],[w58,w2,w3,w27,w4,w1,w5],[w327,w2,w3,w0,w4,w1,w5],[w217,w2,w3,w0,w4,w1,w5],[w218,w2,w3,w0,w1,w5],[w30,w71,w2,w3,w4,w1,w5],[w30,w25,w2,w3,w0,w4,w1,w5],[w30,w10,w2,w3,w0,w1,w5],[w30,w12,w2,w3,w0,w4,w1,w5],[w30,w2,w7,w3,w0,w1,w5],[w30,w2,w3,w75,w4,w1,w5],[w42,w2,w3,w0,w4,w1,w9,w5],[w42,w2,w3,w0,w4,w1,w5],[w71,w10,w2,w3,w0,w1,w5],[w71,w2,w7,w3,w0,w1,w5],[w71,w2,w3,w0,w4,w1,w9,w5],[w71,w2,w3,w27,w4,w1,w5],[w170,w2,w3,w0,w4,w1],[w224,w2,w3,w0,w4,w1,w5],[w337,w2,w3,w0,w4,w1,w5],[w114,w2,w7,w3,w0,w1,w5],[w119,w2,w3,w0,w4,w1,w5],[w137,w2,w7,w3,w0,w1,w5],[w229,w2,w3,w0,w4,w1],[w104,w2,w7,w3,w0,w1,w5],[w342,w2,w7,w3,w0,w1,w5],[w54,w25,w2,w3,w0,w1,w5],[w54,w2,w3,w0,w1,w5],[w231,w25,w2,w3,w0,w4,w1,w5],[w25,w10,w2,w3,w0,w1,w5],[w25,w16,w2,w3,w0,w4,w1,w5],[w25,w12,w2,w0,w4,w1,w5],[w25,w2,w3,w0,w4,w1,w9,w5],[w25,w2,w3,w0,w4,w1,w13,w5],[w25,w2,w3,w0,w4,w1,w8],[w345,w2,w3,w0,w4,w1,w5],[w346,w2,w3,w0,w4,w1,w5],[w232,w2,w3,w0,w4,w1,w5],[w14,w10,w2,w3,w0,w1,w5],[w14,w16,w2,w3,w0,w4,w1,w5],[w14,w2,w7,w3,w0,w1,w5],[w14,w2,w34,w3,w0,w4,w1,w5],[w14,w2,w3,w0,w4,w1,w9,w5],[w14,w2,w3,w0,w4,w1,w8],[w14,w2,w3,w4,w1,w13,w5],[w141,w2,w3,w4,w1,w5],[w10,w16,w2,w3,w0,w1,w5],[w10,w64,w2,w3,w0,w1,w5],[w10,w12,w2,w3,w0,w1,w5],[w10,w21,w2,w3,w0,w1,w5],[w10,w243,w2,w3,w0,w1,w5],[w10,w51,w2,w3,w0,w1,w5],[w10,w66,w2,w3,w0,w1,w5],[w10,w2,w384,w3,w0,w1,w5],[w10,w2,w385,w3,w0,w1,w5],[w10,w2,w49,w3,w0,w1,w5],[w10,w2,w34,w3,w0,w1,w5],[w10,w2,w106,w3,w0,w1,w5],[w10,w2,w3,w80,w0,w1,w5],[w10,w2,w3,w75,w0,w1,w5],[w10,w2,w3,w0,w270,w1,w5],[w10,w2,w3,w0,w27,w1,w5],[w10,w2,w3,w0,w201,w1,w5],[w10,w2,w3,w0,w1,w284,w5],[w10,w2,w3,w0,w1,w9,w5],[w10,w2,w3,w0,w1,w13,w5],[w10,w2,w3,w0,w1,w8],[w173,w2,w3,w0,w1,w5],[w237,w2,w3,w0,w1,w5],[w16,w64,w2,w3,w0,w4,w1,w5],[w16,w12,w2,w3,w0,w4,w1,w5],[w16,w21,w2,w3,w0,w4,w1,w5],[w16,w66,w2,w3,w0,w4,w1,w5],[w16,w2,w49,w3,w0,w4,w1,w5],[w16,w2,w7,w3,w0,w1,w5],[w16,w2,w106,w3,w0,w4,w1,w5],[w20,w2,w3,w0,w4,w1,w13,w5],[w20,w2,w3,w0,w4,w1,w5],[w64,w2,w7,w3,w0,w1,w5],[w64,w2,w34,w3,w0,w4,w1,w5],[w64,w2,w3,w0,w4,w1,w9,w5],[w174,w2,w3,w0,w4,w1],[w143,w2,w3,w0,w1,w5],[w73,w12,w2,w3,w0,w1,w5],[w73,w2,w3,w0,w1,w5],[w83,w12,w2,w3,w0,w4,w1,w5],[w12,w2,w7,w0,w1,w5],[w12,w2,w3,w0,w4,w1,w62,w5],[w12,w2,w3,w0,w4,w1,w9,w5],[w12,w2,w3,w0,w4,w1,w13,w5],[w12,w2,w3,w0,w4,w1,w8],[w240,w2,w3,w0,w4,w1,w5],[w43,w2,w3,w0,w4,w1,w5],[w70,w2,w3,w0,w1,w5],[w65,w2,w3,w0,w4,w1,w5],[w21,w2,w7,w3,w0,w1,w5],[w21,w2,w34,w3,w0,w4,w1,w5],[w21,w2,w3,w0,w4,w1,w9,w5],[w21,w2,w3,w0,w4,w1,w8],[w21,w2,w3,w27,w4,w1,w5],[w375,w2,w3,w0,w4,w1,w5],[w242,w2,w3,w0,w4,w1,w5],[w145,w2,w3,w0,w4,w1,w5],[w51,w2,w7,w3,w0,w1,w5],[w51,w2,w3,w0,w4,w9,w5],[w147,w2,w3,w0,w4,w1,w5],[w122,w2,w3,w0,w4,w1,w5],[w380,w2,w3,w0,w4,w1,w5],[w123,w2,w3,w0,w4,w1,w13,w5],[w123,w2,w3,w0,w4,w1,w5],[w66,w2,w7,w3,w0,w1,w5],[w66,w2,w34,w3,w0,w4,w1,w5],[w66,w2,w3,w0,w4,w1,w9,w5],[w2,w88,w3,w0,w4,w1,w5],[w2,w247,w3,w0,w4,w1,w5],[w2,w178,w3,w0,w4,w1],[w2,w148,w3,w0,w4,w1,w5],[w2,w179,w3,w0,w4,w1,w5],[w2,w41,w3,w0,w4,w1,w5],[w2,w60,w3,w0,w4,w1],[w2,w389,w3,w0,w4,w1,w5],[w2,w49,w3,w0,w4,w1,w9,w5],[w2,w49,w3,w0,w4,w1,w8],[w2,w49,w3,w27,w4,w1,w5],[w2,w394,w3,w0,w4,w1,w5],[w2,w182,w3,w0,w4,w1,w5],[w2,w150,w3,w0,w4,w1,w5],[w2,w125,w3,w0,w4,w1,w5],[w2,w7,w106,w0,w1,w5],[w2,w7,w3,w6,w0,w1,w5],[w2,w7,w3,w80,w0,w1,w5],[w2,w7,w3,w75,w0,w1,w5],[w2,w7,w3,w0,w27,w1,w5],[w2,w7,w3,w0,w37,w1,w5],[w2,w7,w3,w0,w201,w1,w5],[w2,w7,w3,w0,w1,w9,w5],[w2,w7,w3,w0,w1,w50,w5],[w2,w7,w3,w0,w1,w13,w5],[w2,w7,w3,w0,w1,w8],[w2,w34,w3,w0,w4,w9,w5],[w2,w34,w3,w0,w4,w13,w5],[w2,w34,w3,w0,w4,w8],[w2,w254,w3,w0,w4,w1,w5],[w2,w152,w3,w0,w4,w1,w5],[w2,w105,w3,w0,w4,w1,w5],[w2,w23,w3,w0,w4,w1,w9,w5],[w2,w23,w3,w0,w4,w1,w5],[w2,w19,w3,w0,w4,w1,w13,w5],[w2,w19,w3,w0,w4,w1,w5],[w2,w106,w3,w0,w4,w1,w9,w5],[w2,w3,w117,w0,w4,w1,w5],[w2,w3,w6,w0,w1,w5],[w2,w3,w155,w0,w4,w1,w5],[w2,w3,w438,w0,w4,w1,w5],[w2,w3,w190,w0,w4,w1,w9,w5],[w2,w3,w75,w0,w4,w1,w9,w5],[w2,w3,w75,w27,w4,w1,w5],[w2,w3,w0,w265,w4,w1,w5],[w2,w3,w0,w266,w4,w1,w5],[w2,w3,w0,w191,w4,w1],[w2,w3,w0,w453,w4,w1,w5],[w2,w3,w0,w108,w1,w5],[w2,w3,w0,w35,w4,w1,w5],[w2,w3,w0,w99,w4,w1],[w2,w3,w0,w458,w4,w1,w5],[w2,w3,w0,w459,w4,w1,w5],[w2,w3,w0,w156,w4,w1,w5],[w2,w3,w0,w461,w4,w1,w5],[w2,w3,w0,w27,w4,w1,w9,w5],[w2,w3,w0,w27,w4,w1,w8],[w2,w3,w0,w157,w4,w1,w5],[w2,w3,w0,w109,w1,w5],[w2,w3,w0,w4,w1,w101,w5],[w2,w3,w0,w4,w1,w281,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 517) (nx := stop_x_7) (decHints stop_P 18000 [0x4006a2df2e095e0,0x71e0300991e0111e,0x39e418fe0661e04b,0xf30454e31e736b1e,0xd4fa36af03325fc4,0xa5230b35339110e3,0x5a5ba0ba3a3e350b,0x30b83bcd3a0ba0b3,0x301f0b30b2e353aa,0x39e2dfd42df3300e,0x13e31d33942df01e,0x1e560e34b3e39313,0x80f5b55b5b58d2e3,0x1d5b1e30b58b51e3,0x358b50b1e355b5b5,0xa0e03e31e5b35bde,0x9119533573fa0ba,0xea01ea020b0b20e,0xba200a0ba0b50ba5,0xa001ea0b87c0df20,0xea90f0ba0baa0b,0x5544a1df0e1fa0a1,0x1e072270096b6b94,0xdff0f00c2f800505,0x6d5e02023e0a0890,0x3342c0b0ea2d2f00,0xf70b0b73e08110b4,0x2c2c80ea0a083b0d,0x52c0b0071f0b2c0b,0xb0b0080b0b8dd50b,0xc71f2c0ea20b0b20,0x890b4530b3f1f452,0xb4b0b620e09810b1,0xff0f05052e0624b0,0x20a00b020f80890d,0xa02c2c02c8050520,0xb585f0f502020a0,0x82a0b0ba25e9f2a5,0x34410f2a11f0b228,0x2df0b48110e45004,0xdf7445d0b44334ed,0xb2e45e53432e47d2,0xb0b4482b0b2be2f0,0x420071c7760b0b60,0x7fd2df0b78117433,0xe2770b70b4e74b0b,0xb1b7b77b60b6275,0xb766770b778781b,0x3063f1e02ca05d7,0x202ca0990011005,0xa0b45540a1e0a0a2,0xe0a3e0722700a6b,0x46e02231f2a0ba55,0x991e0111e040e0,0x418fe060e070e02c,0xe741f3e7a1e6ba9e,0x92e02ca1e0991e00,0x1100503063f0e0,0xe0a0a020202c1091,0x7227001e14334011,0xf21e150e010012e0,0xe70e162e7671191,0x76e1671e36720e72,0x2e17338e717127f1,0x70e172e17332e717,0xe17bbe12123321e1,0xf0040e04be011004,0x44e01070e070e0b0,0x1be01e711e6b11e,0xf711e414419e072e,0xfe0812df100771a1,0x701fe0de12e0106,0xdf4e01e11e41e1be,0x8e0991e0092df062,0xe020e02c0050e05,0x102fe034f03f0e02,0x1e218811e5012e0,0xf211e215511e026e,0x10040e04be022161,0x70e070e0bc2df001,0x411e404fe0102fe0,0x711e711e6b11e414,0x4042e010077102f,0x7070bc2df100110,0xe414417e0110113e,0x4113e71140f77e11,0x142e160e430e4545,0x4033404014cc2df,0x11414144640b4634,0x55115f2f3404040,0x7b0b0e147e141103,0xa7a241f70e130b37,0xe167b1e367892df2,0x7140f1dc2df102f6,0x727b2f0b4b74b0b6,0xf0e1a1f2e17b3372,0x2fdb70bb2f70e140,0x91f5e161f12337bb,0xf7b17b5e120b2db1,0xfe079e1b2f30b3b2,0x404fe0102fe01103,0x716b6b16b6b6e411,0xe040e04be01e7171,0x10e010e0911e0111,0x13e045e060e060e0,0xe100fe062e016e01,0xe305500e3de11e45,0x250b21da59110e50,0xa2b4453a3a334554,0x535e560ba6552b0b,0x2aa13f0ba0ba5535,0x253321c2202204ba,0x62a7227220ca2911,0xa2a221b0ba1b60ba,0x9ba0b2e2a5e26622,0x3445223d2a820ba2,0x51e341145540403e,0x53060ba6151e144,0x21d133e10e303035,0xe15115155153353,0xea621123f0b3e13,0xe17210f0ea72624b,0x3e2126e16a1e36a0,0x13d2e19b3321c22a,0x144f2e19b332e2bc,0x4e1a1233a0e133f1,0x9296626e154f7e12,0x3361172270604b2a,0x4b2aa2a662121e16,0x1c22090220220662,0x220e10c121e15332,0x10b1e20e12112e21,0xe0113d25e139b32,0x34034e016f00ba0a,0x6226002b6b6b2b43,0xf3009900110034e0,0x6f2003d2001100f4,0xe031e03b0e030e0c,0x1513312f233b0e30,0x3e14533450e15aa5,0xe10102e153f111ea,0x2e51e13d0c6e11d0,0x59b51c564f2e1533,0x51e15a5a1e1a1533,0xa0e31e143f35322f,0x342240e3b1f30ba3,0xb4b4b2b640b1e343,0x32064b20b2662322,0x8f3319110e320030,0x232231e232311332,0x343f2e382233230e,0x45333d23820b320e,0xac044551f50ba5a4,0x3445334055ab1df5,0x2b6b6b2b48d3cd,0xf55090553368b8b6,0x31df0b519115005a,0xaf2553d0c5211550,0x84f530035e530307,0x9b32f3c3c225546f,0xdf4c005e99b9b74f,0x4c450e10020f8bc1,0x720e04580f89d1df,0x900990e1724b84b8,0xe0299211e9159959,0x2018f1042f805052,0x20211e011050520,0x1250d264f1594f81,0xf2c7f1a4fc7f56f8,0x53350e100aa2e044,0x11e012c112aa21e1,0x1e13d0c9e1b6f0e,0x118f100e105032e,0x2020110a10305202,0x2a6621e135321e10,0xdf20b066281f20ba,0x40b8b420b7022412,0xb2662001b4b4b1b,0x1253322000e264b2,0x200112238f0b2191,0x2000b0e20202282e,0x20b820b8529b0b0e,0x30f00ba0a0e0223d,0x31e0442df0ac1e0,0x26002b6b6b2b4334,0x9900110054e062,0x20201100231df0b,0x6f3c3c550e035e03,0xba0a0e022b4f29,0xe0a42df00b1e021f,0x1b4b4b1b455400b1,0x11005034e0622600,0x11008af0b009900,0xb1e03d20e082e02,0x23d20b0b820e50e0,0x20ba2a4423342242,0xb44538b30b0e428b,0x206226222b4b4b2,0x231e205c229207e2,0x31df0b2191125232,0x2f0b0e5853311225,0x223d20b0b832232,0x344541e344533055,0x6002b6b6b2b4453e,0x3b0e535303068b8b,0x30035503053535,0x3313115323358f33,0xc33b33532113315f,0x1a0a0b0ea033e4f5,0x2c0ba5e01e143341,0xe101108170ba79a9,0x73f0ba11001e1a2,0x5e13535150b19a0a,0x233f21105f0b1100,0x1e341140ba420b0b,0xe3030445151e164a,0x18184f360ba66390,0x151e1a66f030150b,0x131193030d4f3a0e,0x4f0b1148f0b113be,0x11f0ea41fa30b325,0xa6e16a1e36a0e1aa,0x3396f3ea4b0ea6a1,0x105f0e156f2e132f,0x33a3d0b0b3d1191f,0x1ea3da0e1a6e1a1a,0x3d5c1123f148f4e1,0xbaa003dbe13d30b3,0x110b50ba50e10a00,0x20ba292c9a0b1e0a,0xf805b0df105052e0,0x2c8050520200e142,0xb00a6f2c02c10,0x15f0b5811502022c,0x19825e9f236f26f5,0xc0b0c0b21812190b,0x53a3450e150ba520,0x303452ba112b0b4a,0x8f32e5a0ba0b669a,0xf81eb0df1546f535,0xc586f76f315f3594,0x51d111d853350b55,0xb50b1d0530383f4d,0x19835350e1311559,0xc0b0c30b1810b193,0x13f0e1a90fa31f30,0xca63da11bba01fa,0xfe4fb4fbcaabcbca,0xbb1cb0df1bb74f12,0xbcabc3d0c0c3da4f,0xca3d0cabc11bcbba,0xc3d3dbb11bbbca0,0xe20710c1bb3d3d0c,0x8e1461e3460e1071,0x627271e600e61e10,0x1e32e61e122e1633,0x36365e13e67e1216,0xe42b0e41e13d6ae1,0x1e42f1df0e40490,0xe1540400e4ac1df,0xe170e44b0e492f44,0xe2b12b2b11e43e50,0x515515e414417e41,0x3f811e414144111e,0x2b0e502e5057b819,0x50e1550500e590e5,0xfe520e54b5251d5,0x52b550e11e515510,0x11e52e2b10e2b10e,0x515155111e585155,0x434409b8168f811e,0x4004143e13004304,0x141443434331e433,0x411412e51150e141,0x67b0b0e144e1333e,0x360e360e36360b0b,0x60e363139e13360e,0xf2e162e3cbaa7b33,0x5c0b0b7b17b1e193,0x5c123f5e168f11e3,0x1e3630e134e1a0ba,0xe432e400e40469e1,0xe33e507fe432e436,0x31e410e412e41e61,0xe402e4043e31e61e,0xe41400e414340400,0xe430e4344341410,0x50e35333e50afe43,0x85b0b33b1e3be41e,0xf364e335f8b0e35b,0xe61e35e633636347,0x320e320e360e3631,0x313b3f1b3313114e,0x2e31e7111e3f8f0e,0xfe33e25e33b4e736,0x1e61e35e63363601,0xe363370e39b1e363,0x1e212e3131b31313,0x3d6f3b23b3b262e3,0x23b3b23b9b3b366e,0x26722679e362e33b,0xe272727272722e72,0x23232620e70e2bc0,0xe211221252f1b226,0x7722771210f0e210,0x7a0f2270e2727272,0xfaa0f9bdc9bce272,0x71b7aa0fdcaa9ba3,0x2727e6f77aaf771b,0xf1b0e10eec7b77b7,0xb1beb1bb8fdc2252,0xb77b7272711bdc17,0x212d6f27b17f6f17,0x1b0e717b78f1144f,0xe73f1df0e70790e7,0x7270700e79c1df01,0x23e14b7740e77b74,0xb0e711b1b11e1b3e,0xe25e717717e71b71,0x881772720e712211,0xec711777b77b0e71,0x2fe760e767711ec7,0x76737376722e7bc0,0x71798f1b7717111e,0x7dcce727710e7eaf,0xb9b6e2a8fdc3e21e,0xdcdcaa9b7ba7b9b7,0x61c01fe670e6766a,0xf370e620e720e70e,0x7717111e71e63609,0xe710e78c717baf1b,0x1c77e6f1b4e73e61,0x1c1b5e67e21e60e7,0x622e676674e61c1b,0xe61e70e61c661c8e,0x3e71c77aaf1b4e73,0xe7663630e620e72,0x610e74b7171b7171,0x1c1b1c1b5e67e21e,0x9b29b2e21b21b2e2,0x2451dfcaf2bcfcfc,0x222af22a8f252f1b,0x1b1e12c8f19b207f,0x29b11bdaf19b1beb,0x219b17f11a2129b,0xe290e21b0e202e2,0x4b2250e29b2e2020,0xe15e21221de20e1,0x21b0e211b1b11e1b,0xe21b0e212213e21b,0x29b29b0e218811b4,0x6266211fc2fc2112,0x1c661cce620e622e,0x627272277227714f,0x33e627272272271e,0x210e212121b26636,0x6e21b223e6124b0e,0x5e6a1b1c1b5e621c,0x73632e62e362e363,0x70e3b7363e363272,0x37b2e362e33b7b3b,0xe323b3b207f3b22e,0x2e310e313131b00f,0x27271c771c771e31,0xb0b6715d2e17b337,0x7b33727278c0b674,0x37b2e171e1f6f2e1,0xd8f133f5e1c8f123,0xe12210f0b22151df,0xe13360b3367b17b5,0x20071c0771c7707d,0xb0b7006171e14334,0xe170e14b0b76764,0x2272e21121e70e17,0x8e137b3736360b17,0xb70b6670e15d7117,0xe162e37e674b70b4,0xa3faa7b62e363162,0x17b1e178f2e162e3,0x117f11e388f2e373,0xe122e3e8f3154f5e,0xe00e450e303fe136,0x350e313531310e30,0x42e060e350e3111e,0x30305b5500e5040,0x3030550550304202,0x4343434343402020,0x45e03e325b5b22e3,0xe030e0991e0111e0,0xee0661e04b71e010,0x1e39e4ae06bbe06b,0xe0a12df4003e31e7,0x2e040667e07b1dfe,0x3e01c0df6b6e0be4,0x32b6b3be065e037f,0xf6b0066345f631e6,0xe1df0e04ae0470d,0xdf71e0ec71e010e0,0x6b2b1e44e06b0dd1,0x3b2e049e01e76b2b,0x762f775e49e072e0,0x9a2df662df4e00e,0xc72df0e057e0991e,0xdf21e0fc21e010e0,0x506b6e0500fe0672,0x3b2bc1f2b0e565f5,0x3e21e51e026e01e2,0x16b004ae00e255f,0x2c2df71e030e030e,0x4e047e00c2df71e0,0x1e71e39e408fe02b,0xb6004e2df4ae03e3,0x1b1e0970df6b1e04,0x7e030e030e00c2df,0xe69e404fe06b8e04,0x6b00110044e07e31,0xf5c2df010301c2df,0xc2df7005d7006c2d,0x1e06b0e037f42e07,0x2b6b2b1e46e07303,0xe04ae0677633006b,0x2c2df6b1e04b4b1,0x47e0660030e030e,0x71e39e408fe06b4e,0x2df0e3a0e365e31e,0x2df3b3313114e3d5,0x34b4b1e312e3133c,0x2e327278c2df8b1e,0xb62f3b70e3b7345f,0xe38b8b78b8b71e33,0xf1e323b3b255f3b1,0xe38b6e328b28b312,0x5e0148e06331e3b5,0xe043e04e2df67e03,0x761e39e408fe06b4,0xe0641e04ce03e367,0xe05c0e0991e0111,0xe048e0661e061e01,0xfe067e05c002b4,0x8b3e66b2b6b2bbe4,0x111e040e04be00e6,0xe010e010e0911e0,0x2e014e048e060e06,0x11e45e103fe06001,0x53530e400352e0be,0x33466366338d3533,0x4346496466461e04,0x50550552e066466,0x3505502b5560603,0x31e632b5b3060605,0x5590e595663c3f6,0xe5150e00e4001e50,0x5724b0e5721580f0,0xe9490e5455000e59,0x50540542e029921,0x2050541e04420205,0x7f9c224545454020,0x300440350d6f23b5,0x51e3551e31331511,0x40e30300e5373535,0x35050553553b5400,0xb633005b95b93434,0xf0e3f42df0e368b8,0x3b31313e3633642d,0x8b0e34b0e312e313,0x2e3bc3f2e3cbaacb,0xb3a2e31e8b1e357f,0x1e33ba3b3ba3bbc3,0x3b38ba8ba8b8b3bc,0x6331e3b5e38b6e3,0x3431e00e40300e30,0x5503641e06ce394,0x300446020303055,0x60303505505b5540,0x4343434334354020,0xe2043e365b5b62e3,0x26464360262e4041,0x128b0e210e212129,0x4424424241e60636,0x6426424242242246,0x6e22b22464626446,0x4641b646643e625c,0x63c2b3c2b6646646,0xe1041e5040e68b3e,0x8e19151443303440,0x1e45445445e61e10,0x4334464641e152e1,0x3e13e68e167f1514,0x11900fe134340e16,0x641e11e45454de19,0x16111e61e1433464,0x4b1e33e16343640e,0xb5e322e3c71df3e3,0xb7b608fe34b63e31,0x61e3d3f2e5bbd9b9,0xe31e5b77f5b68b1e,0x5b1e368b1e6343f1,0x51513e365b1e63,0x9a1df5a07bf5a001,0x49a6b95a50050055,0xe45527aa60f0ca74,0x15115172f2b54330,0x3c1e545468b561a5,0x1aa3cabd554a41e5,0xdc1df10190e16b0e,0xd1df10100e100e1,0x71e1ec4b4e192f11,0xc5572f2b0e1ad1df,0xb2b1e142b2b439f3,0x41e11e454547b2be,0x164f1e145547b47b,0xb87f4142e159c57b,0xdf4a004e1d3f5b45,0x32df4a0e04141f32,0x9a6b94a500500441,0xe477aaa2f0ca744,0x4a129f2b40e13e45,0xf53c2e454648b41,0xca7b0e4a41e5e3f5,0x100e1152df101aa3,0x100e190e1862df0e,0xe1fc4b4e11d11a10,0xb5a7f97f5372df21,0xe12e5a55e3f572f2,0x52b2b50e19b59c51,0xe59b2beb2b12b1e1,0x2e1a5a5eba1a1e11,0xe177f5b55bf3f515,0x25348b3252df8b43,0x2b35b2b368b68b23,0xe634b68b630e42b,0x7f2b49c5b2e45454,0x6646648b64340b48,0x51c359c5b5f3f2b4,0xb6464641e6322f0b,0x632b2b5b2b2e3648,0x301106638b631e,0x410318110e3a52df,0xfb2df7335d1c330e,0xf0e34341bf3b75f3,0x35dd579f26f33b69,0x3b30be2f0b40e343,0x8b8b7b33445b3b5b,0x300e3041313047b,0x13931313e3b52df3,0x1e34b4b1e3140433,0xb449f44344545466,0x8b4343459f5b45b5,0xb5b52bf5b43348b4,0x458b58b336f1e355,0xe3438b4334334343,0xe71b0e73e31e5b3,0x270700e7041e7049,0x10e71e1df7174b77,0xb2b1b43e271b70e4,0x1b771b2b1b2b41b2,0x47474474474740e7,0x72e240e247447447,0x4d3f5b45b7b4721e,0x2020e7ec0e744774,0xe290e21b0e202e,0x2d72df2124b1e202,0x1b2b521b0efe210e,0x1e21b2b1b2b1b52b,0x55b9b52e21bbe22b,0xe2fc0e252e277f5b,0x18110e3200303700,0x1e39d2df0b1e3133,0x4340e7344eb2df0b,0x8272e230e23440e3,0x74340e34360b40e3,0x673344874b2b4b2b,0x340e30464b70b76,0xe34b4340e30422e3,0x740e743647471e47,0xe3464464434345b7,0x1b4621e61e34e240,0x4433443343343343,0x43e365b1e62e34b6,0x4247e143341e6466,0x41e1d71df2e11e42,0xe002fe1e71df1433,0x11e0641e03e2df4c,0xe0ec2df0e0991e01,0x9fe0661e061e010,0xbbe4ae03bf1b3e06,0xe60c3e66b1b6b1,0x11e0111e040e04be,0xe070e0111e011e09,0x18e0113e045e060,0x1e45e1ae013e072e,0xe010e0c0f92e0de1,0x2df0e050e052e092,0x21e0fc21e010e0e7,0x81df0e093e0b62df,0x25e0481df0057e02,0x26e01e21e91e5090,0xe2381df3e21e51e0,0x111e0641e04ce00,0x10e0fc2df0e0991e,0x4ae0661e04b61e0,0xe0781df004bf2b4e,0x2b6b2b9e400fe065,0x5050e6681df3e66b,0x13e505051595502e,0x11e5c82dff72df55,0x1e5fc4b5525762df,0x93e5909fe5962df2,0x56bf3e51b8e55e95,0xb1b9b5bf9b1b1b5e,0x272e163e16336e69,0xe1a81df2e1633627,0x1005fe12af163361,0xe191100e1752df,0x50e1472df0e19101,0x162df21e1fc4b4e1,0x9b81df1e9c81df99,0xd1b1e12b3b3b2b1e,0x192e11e90e11b0d0,0xe11e91b9191e15e9,0x23e11b2b3b2b12b1,0x2202112292202e20,0xdf21250e29b2e290,0x99290cfe210e2082,0x9292e20e90b2e99b,0x29b2b82b2e21b8e2,0x10900e2fc0e22b1e,0x5955bbf090f5f090,0x5f3e00e29221e90e,0x391df0e050e0508,0xfe020e020e0c2f0e,0xe2491df3e21e50f,0x2e950e950e9c0f99,0x50090085f0920e92,0x5202089f099f050,0x891df50202090905,0x8bfd5f225eb272f5,0xa2c0a2c0a52f2d5f,0x9a6b945541a1df0,0x51e0272260f2a70,0xe01100391dffb003,0xa004c5e02020e0a1,0xe046e0111e099002,0x70e020f0e010e050,0xbbf094e090e020e0,0x94e072271e94554,0x22e0e91df2e052e,0x2abf27742454549e,0x44e02ca1e011027,0xe010110089ffb003,0xf0a3e0a02070e0a0,0x7009a6b945541a1d,0xdf4c4e0272260f2a,0xe010e02a3e0a0e91,0xe45e091bfe085f96,0xe7a9f3e76b96b99,0x110099f8003041e0,0xb1e0111e00b0e010,0x502c2e02070e02c0,0xf3e02a0a1e06d0e0,0x54542e04a1df3a1d,0x2727a1df006b96b9,0x1df2b54330e45572,0x9bf510b515115189,0x56050335030d91df,0xe50503c3e545468b,0x50506a1df5a1df3,0x6b96b93c3ca5a454,0xa270c0c7a3fcbf44,0x23cb326cbbca9f2a,0xf128bfbb491dfbb6,0xf21abb211090dff0,0xfdb1211fd2f0d2d,0xa9f260f24b0c4b26,0xfbb2cb2cb2abc2a2,0x2bbabfbb2090dff0,0x2cbdb20c2a27a1df,0xbca2bcbb2bcbb2cb,0xbc20c260f0c2bca2,0xacbcbfabbcbf0fcb,0xa60f60f0c0c60fcb,0x260f0c0cbbabbf0f,0x30e041e095f7e00e,0xe010e0111e0991e0,0xf6e060e060e021f0,0x1e0607fe01b9e095,0x1b66466464646464,0xe660f3e66b1b6b,0x11e0911e030e049e,0xe060e010e010e01,0x5e0103fe0101fe02,0xe049e0de134345e1,0x10e0111e0991e030,0xe060e060e030f0e0,0x6464ae02b3e040bf,0x6b2b6b2b64646464,0x142b0e40e6dbf3e6,0x4140e0541e02e494,0xec4b1e410e42e1df,0x5542b4ec1df71e4,0xb71e2b0e42b44550,0x440050e04072b2,0x505400e404040404,0x75e4ebf440207050,0x1147b77bba1df7b7,0xe4111e4012df34,0x2df3413b1140050,0xdf7441c7b4411440,0x44cf434500343cf1,0x5f8b33002b36b31e,0x3b1e4040456633c,0x344353553447b403,0x505590e52b3e50e,0x150e0d32df0e5009,0x4b552210e5182df5,0xb550352df25255fc,0x500500e50bb1df2,0x520205050500550e,0x522b2b21e2b2e52b,0x50209b2050505505,0xb0e255220e50cf0e,0x35114339b29bb9f9,0x5005113434ba2df,0x133192df35191150,0x452df2551c0c521,0x3345330e53030305,0x2b36b344336b1df,0xb5356633c5f8b330,0x3233d9f330330553,0xe433c9f9b33b3,0xed2df0b418114005,0x4111e43341141144,0x54552df7445d7b4,0x444b0df3b437f404,0x503e547b4343040,0x2b7449f75f4e45cf,0x8b67b3cf006b2b6b,0x2df0e6a0e60e368b,0xdf613bb61613e6e3,0xe64b4b1e613661d2,0xb9b9b7b652dfc5f1,0xdf3b7b345f0e366c,0x3cf3ba1dfeb3bf80,0x3366c5f8b8b7b37b,0xdf3b3bb9feb6c3f,0x74f32f9bc9f39bf8,0xe36369b8b8bc5f3,0xb3c5f363663636cf,0x40e63b8b3beb33b3,0x1346146464646433,0x454664664052df66,0x4ebf2b4290df5b45,0x464fbf04304345cf,0x35290df5b50cf2b6,0xcf1cf346f84f5d9f,0x2b5b2b31e658d332,0x30e41e65b332b32b,0x44063631e636cf6,0x112e034345e13004,0xdf1606010107cf10,0x1060601010110eb1,0x89ffb2e1916bee,0xb1143b6b4bf1df6b,0x1b0f117fb6b70e16,0x1df0e16c1df11e01,0xec4b1e10e040e1cd,0xe08cf0cc1df71e1,0x10043b03b40e91df,0x4782f082f701001,0xe10207018f101105,0x971b0e73e1743b41,0xb1b422002271b717,0x1e05e71b771e1b41,0xdf71744777b74427,0x20e071e010e74e1,0x77007708704707b4,0x2707702020204700,0xec0e7447447b4840,0xf090090f5f0900e7,0xe01e71e91e42e085,0xe05e1df0e040e046,0xe049e070e070e010,0x775e49e072e08cf2,0x2b0a5f02b00e7acf,0xae01e71e2b1e44e0,0xe010e06e1df0e04,0xe406fe045e070e07,0x54944940e7bcf775,0x10e4045e9492e43e,0xf411e4540400e404,0xe44b0e410e47e1d,0x5e45e50e4502fe47,0x7b1b7b8c1df7b1b,0xe11e44e010b5f06b,0xf1df4ce01e716b1,0xec71e01007cf41e0,0x12e045e09cf71e0,0x3e11e41e1ce073e,0x1b1e44e01b04b01b,0xe040e04be01e71e,0x45e070010e08e1df,0x777e4de072e082e0,0x2e17e9191e10e7ec,0xe911016b1011e919,0xe16b112b6b6b2b1,0x910100e11b6b6b1b,0xc4b4e140e150f0e1,0x1e11e90c1df71e1e,0xe11b2b3b2b1e11e9,0xe96b993e27977973,0xe7079792e70e96b2,0x472707003fe71700,0x7ae1df71740e77b7,0xb0e72775e20e710e,0x7ec2e77b777b2b82,0x55449491e4940e,0x29921e9491e455,0x444bf4004f1df0e4,0x40404040440442e0,0xe4be1df4140e050e,0xe40070e44b0e410,0x7b25e40202050500,0x119193e17b27bccf,0x2191e15995990099,0x11008d1df100299,0x1101d1df105052e,0xe1fd1df0e1911202,0x71e1ec4b1e10e040,0xe10e0505a81df,0x53b20e1dcf110202,0xe13d1dfa70df0e12,0x20022779791e7971,0x700791e71e959952,0x70707072e077007,0x40e77b74721e7077,0x20e010e7ce1df717,0x85000e70e0202020,0x10e7ec2e77b777b5,0x4c2df12b0e13e50e,0x1e2b1e11e4119191,0xe11e4110141011e4,0x11e4015100e11e41,0x1ec4b4e14111e51e,0x2e42e141d71df71e,0xb0e43e242b43e17b,0x1e71e2b42b3e4942,0x24003fe400e402e4,0xe41e71e20e424404,0x474410e4de1df411,0x7ec771e474487f2e,0x94949955996b990e,0x4546b5e96b992e49,0x412b042b446b445,0x1b46b46b46b42b2b,0x590599050e945954,0x42b42b40e9595959,0xe2b6b2b12b2b42b,0xb1b70e2b4b2b72b1,0x45b4eb1b3bbd1dfe,0x9413e46b44550055,0x72b6b76b2b6b2b44,0x402e40040e040500,0x40447b404403b404,0x705050054004405,0x475e41f1df441e02,0x4b0e410e4fe1df41,0xb73bed1df7b770e4,0x1b0e11e1b3e20e17,0xe10171019e73e191,0x1012100e11e21e73,0x73e1417b0e11e71e,0x4e1ec711ed72e11e,0x2e1991910e96b5e9,0x2b6b6b2b1e96b2e9,0xb06b11016b10e6b1,0x911e91b6b6b1b6b6,0xb811e900e900e919,0xf6b42b6b6b42b12,0xdf810e91b2beb2b5,0xb4b6b71bdc1b13e1,0xb0099f80e171b4b6,0x6b6b1486b4832df6,0x6b76b6b981e16b18,0x2e1001004042e078,0x1d1df10504870780,0x5d1df4d1df042f80,0x148102070020f800,0x59f1bf44fe1df844,0xf71ecf810e0747b4,0xb0e1774b84b877f6,0x4932df3c55891df2,0xb5b92b12b8142b2b,0x45482b82b6b892b6,0x481ebf441f1df445,0xc1df04fe1df5b041,0x14554847b43c1df2,0xdf6d1df194f85dcf,0x9c580580f5b057d1,0x45b45b42e1441415,0x7878f81ee1df810e,0xfbb0e175b4b84b5b,0x1dfbba32df0ebb8b,0xb3e1df18c1dfbbbd,0xbbbacfec4b4bbb1b,0xf62fed1dfbcfabfb,0x4bec1a1fecf1ba1d,0xf1bb57fbbccfec4b,0xbec1a4f56fbb3d1d,0xc193fee1df1bb4b4,0xeced0eec4b4bece,0x9466499009909919,0xf1df04042e01e61e,0x4660ec605f1df06,0x6464640606090906,0x90e100e6ec1e646,0x104042e0be10091,0x2070101030470701,0x71c164e134341e10,0x4200270b6671714b,0x6001b4b4b1b48b8b,0x42000e766774b71c,0x2df1c71fb117433,0x81e77b720011771,0x44271e270707700b,0xe42e0a2c0a71c1c7,0xe7a2f7a7009a6b91,0xf6b0011004042e01,0x707010e0a0e09f1d,0xe0a08cf6b2e0a00,0xdf037a1e0af1df6b,0x2b36b31e42e036c2,0xe06633360df73300,0x30fcf6b00110044,0x306b2e040e070701,0xb5d01c332e0700,0x6001b4b4b1b1e42e,0x4044e066774b71c,0x1c05f1df6b00110,0xe00b06b1e0400701,0x414371c443e01c71,0x30e4141aa2df431,0x8b3300935b31e450,0xb3e40406633260df,0x313b114003440303,0x453550440747b414,0x1a62df0e12c110e3,0xdfa110090101190e,0x50e1572df0e1632,0x2df21e1fc4b1e10e,0xfb0ff1dfef1df0e4,0x500a00af1df089f,0x50e1202010011005,0x52fb82f21e153b3b,0xdf1df20a1011050,0x7a3e1253b21e1a02,0x226671710c7a161,0xb96a8b6732df2a02,0x7066774b7a6009a4,0x433421e70a081e70,0x1df820017a1fb117,0xa1c777b07701e2df,0xfbf432df559bf337,0x4312b112b4113164,0x66902df1e8b60441,0xdf5b5bfbf1e34d4d,0x8b3340e34335b2c1,0x2df76f35ba02df8b,0x35b5b1e3434533d0,0xf1e38b38b33445b3,0x2df0505d91dfa91d,0xf04131344532df70,0xf1393af15b15b93a,0xdf8b67b00e46e02d,0x2df7b4b8b4b4b112,0x44506f406f546680,0xf43af5b3af44343,0xff02df43af3c1df5,0xb48b8b43f2f4312d,0x5b02df3af43347b8,0x66f5c02df353af5b,0x34343458b57b386f,0x5b7b33b5b3343434,0xf7b3212df8b35b8b,0x202290e21b3e288,0x9b0e2332df0e2009,0x10e2282df21250e2,0xe20512df1b221e0,0x2020095f2202020,0xb521b22002200202,0x221b1e21e1b51b1,0x202201b0e2020202,0xe2fc0e251e29b585,0x2626ca2df1c21162,0x2191125332200211,0xc20e01122292df1c,0x2283e2720612df1,0x4b1b48b8b420b202,0x66224b21c6001b4b,0x29b9b2200b202282,0x214f21c1c2a0f1c5,0x1811743342000e72,0x71161177fd2df0b7,0xb772001176764b0b,0xb70b0770880e77,0xb40b4270202e2707,0xb00874b1b4b1b448,0x66064b70b766770,0x42e07e143346006,0x4101019cf100e104,0x1010110912df1030,0x990099099190be10,0x4042e01e61e94664,0x46060fcf0b12df0,0x6464640606090906,0x10900e6c12df0e64,0x42e085f090e092e0,0x40e046e01e71e91e,0xd12df0e0f12df0e0,0x5e40dfe070e070e0,0x991900e7e12df77,0x9971e94994990099,0xdf0022df04042e07,0x70909050470709f1,0x7b429f4122df4020,0xf7b7f222dfb7f774,0xa6b91e45e02c0a98,0x42e01e7a2f7a7009,0xd12df6b00110040,0xe06b4e07071e0a0e,0x9907a1e0322df6b0,0x2d2d160df160df0,0xdf004f0505085f91,0x22df01b2021b0322,0x81df0232df032df6,0x922df0505085f92,0x9722df52020af1df,0xf2b81df9a22df95,0xf2e3f5b22df5297,0x270fc22df70f2257,0xdf6b004042e0a8f,0xa3e0f12df6b00a6,0x6b4e06b4e070701a,0x6b96b91e45e004f,0x4042e02e7d22df0,0xb0e0022df6b00110,0x42e07070aa010e00,0x6b007a0a1e06b0e0,0xb96b91e45e0922df,0x450e42e7e22df006,0xf2b40e14460e430e,0x334040140b1122d,0x8b4522df422df404,0xf540403c4e45464,0xa0e40502e5b22df5,0xdf446b96b93c3ca4,0xf2aa770c0c77bf22,0xb767b3737b67bca9,0xdfbb1711760dfdcb,0x22df17222dfbbe12,0xa2f71a41f73d2dfd,0xabc2a2fdb4b74b0c,0xcbb77b77b7a9f2a7,0xf7bbacfbb7760dfd,0xb27bdb70c7a7e22d,0xc22df760dfbcbb2c,0x2bca2bcabc2bcbb2,0xfabb7bdc7b20c20c,0xc0ca2f7ba7bf22d,0xcbbabbdcaa2fa2f,0x295f0e2000e7dc0c,0x9246363641e60202,0x1281f0e210e21212,0x60202022001e61e0,0x20201b2200e2060,0x332df1b220606606,0xe606066020220220,0x6a0f1e6dc1bdc1ba,0x2c0ea000e6a2f0e,0xe05e1451e3450e10,0xa00624b0ea621e11,0xe1050301a1df00,0x52020101016c1df1,0x110632df1a100e30,0x20732df210100e10,0xe90be135325e1a0,0x29921e959950e901,0x2df05050bbf00900,0x5052020bf1df083,0xf5932df502020909,0x32dfd7f225d7f239,0x30e500b8f2d7fa,0x15159544361e00e4,0x5e61551f0e510e5,0x550550404050050,0xb554060446060505,0xf550550550d32df2,0x464646460606605a,0x3e63c2b3c2b64646,0x2df2b4e00e6e32df,0xdf0e057e0991e0ea,0x20e020e010e0382,0xae059e0542df2b0e,0xe21e2b0e52b5502b,0xdf3e21e51e026e01,0xfa2df33e00e2042,0x9900110032e0111e,0x20201100392df300,0x6b34334033e032e0,0x633360df233002b3,0x233b0e3031e03b06,0x110044e033142df,0x330100b0b12df6b0,0xdf6b0e040e07070,0x1e45e0703032e02b,0x7242df006b2b6b2b,0xbf0e6a0e60e36776,0x12dfbb6616114e6d,0x60e2df4d2df6613c,0xdf0e64b0e611636,0x60e3342df3272736,0x3bcfeb7870df3b76,0x336db78b737242df,0x870df3b2042dfeb6,0xb3b4f96f2142df32,0x363662e363628b2d,0xb3beb33b3b3360df,0xa12df48e00e63b8,0x43e065e07e2df5e,0xfe06ae01b0df6b0e,0x631e632b6b39e400,0xe04b4ce0663342df,0xf0e0991e0111e041,0x60e060e010e05d2d,0xe09c0df6b4e046e0,0xb39e400fe062e036,0x63360df631e631b6,0xe0111e040e04be06,0x70e010e010e0911,0x16e0113e045e060e,0x11e45e100fe072e0,0x111e041e094ce0de,0xe06d2df0e0991e0,0x4e046e060e070e01,0x72e036e05c0df6b,0x36b6b39e4ae06b3e,0x4e0773642df731e7,0x991e01b2dfd62df,0xb1df51e0d82df59e,0xdf21e0fc21e0100e,0xe5016e0100fe0912,0xe11e026e01e21e11,0x12df05fe03e11e21,0x17e04be0812df7,0x5e41e100fe072e01,0x5e2df4ce01e77e1,0xe0991e0111e0641e,0x111e061e010e04b0,0x9c1df1b4e046e0,0x1bbe400fe067e01c,0x61c3e66b1b1b6b1b,0x111e0111e04ce00e,0x1e010e030e0991e0,0xb4e048e0661e04b6,0xfe065e0300ac1df2,0xe03e31e61e39e400,0x11e0641e06e2df4c,0x11e0991e0991e01,0xe048e0661e04b71e,0xfe076e0a0e06b4,0xe7a3e7a6b1ea9e4,0x446440e1445450e4,0x414317f1df2b40e1,0x30e45648b4012df3,0x8b4040334435b2e4,0x33430e4030553554,0x8b3733446b335b5b,0x111e041e011ce03,0x70e010e060e0991e,0xf006b8e046e060e0,0x9e403fe072e0842d,0x742df731e731e6b3,0x1e02b2df1b4e0773,0x52e092e01b0e099,0x10e0482df0e050e,0xf8e0b42df1b0e020,0xb1e501b2e028e095,0xe026e00e21b221e1,0xe2fc2e25221e51,0xe0111e0ab2df1c3e,0x1c00990011005032,0xf1c00201100492df,0x1c20e086e0c42d,0x1b4b4b1b455400b,0x1e08066224b21c60,0xf21ca0f1c20e500b,0x11004044e02214,0xc0b0100b06f1df6b,0x1e086b0e040e0701,0xb3e47e05d700b00b,0x70b670b004b1b4b1,0xa0e0a0a2ca66774b,0xc0ab1df505442df0,0xbc1df4c06c0dfab4,0x2a42df0aa0aa04c,0xa451a1e01a412df2,0x1e09a1a1a9a453a3,0x505624b0ea621a9a,0x502020a0a0aa0aa0,0xea25ac2a5a5ac5ab,0xfe4a20ea224cab21,0x65e43442f1df2b02,0x1400e414340400e4,0x10e43404341410e4,0xe33e51e430e430e4,0x3e31e61e39e41e61,0xdf3e1633627271e6,0x67e16332e62e1cc1,0xe602fe1e42df1633,0xf1df1b4e73e61e70,0xe76673e60e71c773,0xe746363646270700,0x610e74b707971710,0x7e21e616070e6116,0x61c1b1c1bce621e6,0xe30e61c0e61c1e,0x5b55043034050e05,0x3305300e504c0df,0x1e0441e0659b2025,0xe513551515954433,0x4624b0e5621308f0,0x2020503055055030,0x5b33434343434340,0x42df8b328b5b233b,0x45132df40e19b23f,0xf5e14343449a1df5,0x48bc50df43e1dc1d,0x32dfb32dfc50df7b,0x3047bf191df0505c,0xb8b67b110ae1441e,0x2df1433467b4b8b4,0x158b57b153f5e115,0xc71df343252df47e,0xad2e424246464be1,0xdf4ec1df2b4790df,0x46641e6cf1df4552,0xb46640e68d2df3e6,0xf2790df3c2352df2,0x464646427af2452d,0x47740e3ad2bad2b6,0xdf5b77443434427,0xe6443347340e748c,0x304270700e766440,0xf713971710e7441e,0xe40443e613779d2d,0x621e632233e24330,0xb334434434343434,0x3c5f636dc1e631b5,0x81df40be2df44066,0x1400343430402e47,0xd2df0b1e4140b181,0xb4091dff81df1e4c,0xf40502e50440747,0x52df005b95b91e45,0xda2df1e68b8b67b8,0x36cbaa7b66681df6,0xb0df3b7b663952df,0x7b852df3ccfeb3bb,0x60e3260df8b8b7b3,0xad2df613bb61613e,0x60df0e64b0e61366,0xc3babceb660e3a32,0xa8ba0c3bcaabc3ab,0xf363661e3bb36366,0x8b3beb33b3b3260d,0xe41e04004000e63b,0xe404040404404400,0x5e48e2df3e40e030,0x5030550550040046,0xb5b35e492e406060,0x7663952df631e632,0x6323627272207220,0xe31e637232272276,0x1292066332323460,0x4613b1f0e2132212,0x33e2660e3232e606,0x1e31b3635e633223,0x63c1e631b5b33636,0x5aa05663260df63,0x1df2e15332e57bfa,0x450e19b58b51e10d,0xea6a1e108e1051e3,0xa7e1a151e356a4b0,0x35355e1a5a5ba0df,0xe049e03c09fe0de1,0x10e0111e0991e030,0xe020e060e016f0e0,0x3002c0df6b4e033,0x34343434341e072e,0xdf23722733b6b334,0x44004400273d52,0xc4400e4040404004,0x1e430e404040403,0x2df414941410e41e,0x460e44b0e410e4bd,0xe52df50f5500e40,0x39e4020205035055,0xdf8b328b5b233b5b,0x21b2921b27b23f52,0xdf2829b2eb223bf2,0x1b1b21b22fc22df1,0x21b91b91b91b9129,0xb21b21b21b291b1b,0x1b2eb889b9921b21,0xb21bfc1b21b21beb,0x9622df01e9009001,0x52b01e90900232df,0xae2dff62df02b50,0x1b2021b0ef1df03f,0x993b2df9550e00e9,0x1df0e96b2df0e955,0xc0f992299cc922c8,0x90505990019002d,0xe62df5590201b209,0xf55661dffafb72df,0xf782df072df1c62d,0xc221f71dfb31df9a,0x5172df5224bcc4bc,0x272dfcc225eb297f,0x10151019e5caf2cc,0x12b3e11e51e11e51,0x111e51191919c2df,0x19100e11e2b0e12b,0x9b51e11e50167f15,0x1e1fc4b4e15111e5,0x9b2e52e151e71df2,0x1fe200e20ae23e1,0x52b5522922b1e22b,0xe203e22b221e2b0e,0x882df212500fe200,0x252f3f2e50e210e2,0x505505500e2fc4e,0x50502e50050e050,0x95b72df5e55b5202,0xeb23b2b772df2b55,0x52df0e505505522b,0xeb2050595005500e,0xe5e82df550e05020,0x5a82df5152255220,0xf9c0e2554b52210e,0xb2df9507f23b872d,0xb55955722df59953,0xb72df2b05565f552,0x53b5972df52b2b05,0x2e5995950e91b5eb,0x55959b5e9ac2df99,0xb959590519059959,0x5f82df2b51e95951,0x2b1b2b52b2b52b2b,0x22b10e2bb82df2b1,0x2dfeb1b20e2b4b2b,0x12101de2eb1b3ba7,0xe11e1b0e11e23e10,0x100e15e23e1911b0,0x519b0e13e21e1012,0xc211ed22e11e23e1,0xf5b2dff62df01e1f,0x8481df0ce2dfae2d,0x5002c00922df099f,0xe120202e10010050,0x898188158972df50,0x882d81df898782df,0xc2c02ca02c105052,0x2c800362df262df2,0x5158180208292c00,0x22bf69f55a82df85,0x21582df810e0250d,0xf99224b84b822c8f,0xb1e9a22df1e96b2d,0xb18812bc1f772df2,0x2dffb08782df80f,0xdf990e11b0d0d1b4,0xe92e1991910e9ac2,0x100e911e911e90b2,0xb2b82b11e91b900e,0xfb52bb82df852b12,0xe91b2beb2bb71df,0x21bdaf1b1682df81,0xf172df521b4b84b8,0x2df5891df2b58b2d,0x55e82df0e51d55b2,0xa82df5b0515810cf,0x59c5b02dfa02df05,0xf52bf82df2b50e18,0x5b92b12b2b82b16b,0x2be81df892bb82df,0xd11da51d11e582b8,0xb05562df462df1d4,0x1859b58891d051d5,0xe55b55b52e15515,0x5b2817f81982df81,0xf272dfbb25b4b84b,0xbc8bfbb381df9b2d,0x42dfbcbcaac22df,0x82df1b9f55f872df,0xe1fc4b4bfc161f5,0x2df15bfbba72dfbb,0xabcfc4b4bbb1bb68,0xafc0c1bcaabc1abc,0xc168f982df1bca4b,0xfced0efc4b4bfcf,0x101105032e010010,0x2c1120200e11d1df,0x2c103053e10e05e1,0x2002c002c101101,0x135323353351e102,0x51e120c1c0c1c27e,0xe3dcf2e1d9f2e31e,0x1d119b51c5c02df2,0xd11e33e135e142e1,0x59b59b0330333e11,0x130c1e37e11e34e1,0xf33142dfbcaabc1e,0xc0c14f3d1df2e1c9,0xbc14f7e1bc1114f0,0x1a0ca0c3e1bc1a33,0xe114f30c314f5c1e,0x1e62727220722071,0x4e62662727227227,0xe21212924636364,0x1e602616024b0e21,0x621c6e21b223e611,0x1b1c1b1b01fe620e,0x4f61c0e61c1e6a1b,0x5454330453041e61,0x3434554554644344,0xe314330311e46464,0x60e302e313531310,0xe52b5544334460e3,0x3433434343e63e32,0xfe03e31e62e34343,0x11e0991e030e0414,0xe060e02c0e010e01,0xe03c0df3e040e020,0x5454541e070063f6,0xfd0f6bd0fa742454,0x72892df277227ad0,0x60df3a1df2c10102,0xb0b0ea0a04d1dfb,0xe00b112c81184334,0xc262df82c71c1c74,0xb0a6f0b2c0b2c82,0xa2df5071f0b2c2c,0xdf007d6d7d6d79f5,0x2e0fe0f2d8fe92,0x1df002c001a0012c,0xd0b60df7d050504a,0xc2020a02c05d1df6,0xdf3d92df452c71f2,0xd17d17d96d453161,0xe0f621e02c2c1a96,0xc2c0505624be0f4b,0x2c2c0362dfb60df2,0x202073fa2c0a2c0,0xf2a5f92df56d57d5,0x26d7d2a6d7da25e0,0x151df2a1a2dfe0f2,0xf35a1df4d9bf44d4,0x2df3356d1df5b1c,0x1132b112b411433d,0x3368b8b603514453,0xd335b5b462df5b4d,0x4e38b8b53e383f34,0x8b38b1e35b335b5b,0x91df05bb2df4d053,0xa1df551d55d91dfb,0x5b52cf535a2df356,0xdf37d1df3c5190df,0x450e39b58b5353a2,0xd15b15b93c051313,0x8b69b034564d1394,0x3c51e3569b4b8b4b,0xd5b5562df190df1d,0x59b3d4fa1d531d51,0x335352e353550e8b,0xb8b5b9b33c3b5b3c,0xe8f9b34a2df8b35,0x420e7a7a0700e707,0x7676170b18117433,0x82000c0b76760c0b,0xb60b607700202e28,0xb00874b94b977b8,0xe04066774b70b67,0x400e404404400e45,0xbe2df404f1df2b4,0x34004464044044,0x605050550550404,0x941410e41e01e406,0x60e410e4cd2df414,0x6ad2bad2b9e460e4,0x32df00e6da2df3e,0xe9f5f0f5f00f5f,0xdf0bb1df505542df,0xf1df34f0ce2df5b2,0xf512df202b42df0f,0xf01c0f02dc0f2dc0,0x20f5f0f5f0505f5,0xdf5761df4b2df502,0x1dfc31df7b2df0b2,0xf58b2df52cccc208,0xc9b2dfcc225cc2a7,0x12c0e02c0451df2c,0xf1101e105303300e,0xc42df01101108d1d,0x2c002c2c612df202,0x101102c10305002c,0xe1451e3450202010,0x624b1c4b1c621e09,0x20e070be135325e1,0x7077077060600e6,0x6002700776606607,0x6060202022022060,0x71710e7463636460,0x1e01e610e70c7179,0xc1e6dc1bdc1b9e6,0x34e410100e60c0e6,0x40e11e45e5050434,0x47b4334100b119f8,0xb2e4db2df0b440b7,0xcb2df443b2b3b2b0,0xc405c44067b7b67b,0x2420200e43435e45,0xe2df0b418110e45e,0xb1e48b0b1e411441,0xb0b3e40b484348b0,0xb444b2b4b2b44748,0x2e466774b70b670,0x20e42be42b8e4044,0x6e41e632233e20e4,0x8b2e42b2e432e48b,0x1e632b5b31e460e4,0x40043e06638b63,0x4040440440440044,0x34004403400e4040,0x207030305505500,0x1410e435e433e41e,0xe430e410e4341434,0x3e375b6b735b2e30,0xb1df300e302e31e5,0xe39d1df5b55b5b5c,0x30312e3a38b58b51,0x5a5a1e35aa5aa031,0xe3131392e38bbe3,0xe34b0e36310e3031,0x627273e31e5b35b3,0x1e1ad1df2e12e633,0x65e1372df12e6336,0x5b07fe004fe1363,0x34343543340313fe,0x111e09900334324,0x20e060e030e010e,0x4042e03e31e21e30,0x70301c2df0990190,0x903099099030470,0x3434343434340207,0x3c2df8b379973993,0xcf443445454b3f73,0x3e1012df30433044,0x348b48b42e1cd1df,0xf100e303c52df343,0x8b58b1b6f5e1572d,0xe3630ce13434ae15,0xe2df42e0be1334b0,0x970df6b060606404,0x307c2df0dd1df1b0,0x672df1b06060304,0x340c6f030970df6b,0xf631e63434343434,0x3e031b6b3366dd2d,0xe40440044004004,0xe404040405b440,0x5b5500340044034,0xe41e020703035055,0x14341410e435e433,0x2e30e430e410e434,0x16e45443e375b6b7,0x45407e46444e146e,0x7e104e41e65e1510,0x1102e19146e162e4,0x443e0be160e460e4,0xe10440044004400,0xe404010101410,0x1051003400440034,0x4de11e0207010101,0xe430e4de130e430e,0x5c442b02fe4de130,0x67e2042404e465e4,0x1494141ce404e41e,0xb340460e410e48b4,0x50e68b3e6ad2bad2,0x34304403b3e40404,0x505535503043447b,0x4311434334e430e0,0x1e433411410e4311,0x6b2b6b2b343411,0xcb7bcb7b68b8b633,0xf3e3b363e3342df3,0xdf33e8b1e33bed1d,0xba2e3f52df2e3952,0xe4f1e31e3b872df3,0x33b2e38bbe31e8b3,0x1335f2e3111e3131,0x31e3b3e34b0e38b3,0x3036b1df2e31e563,0xd1df2e1fb1df300e,0x2e31d38b58b51e1f,0x8b7e11d100e3031d,0xce11e38b3ce158b5,0x2e0de1334b0e3630,0xbc2df0990110404,0x1099099050470701,0xc2df194940207090,0x79971991747b414c,0x27f71dc2dfc70df1,0xb6b07b1df40342e0,0x3003000e1df6b03,0x8030470701300130,0xf303303b6b0c72df,0x2070016f300330f4,0x4331433433434340,0x313e36b0e3434331,0xf74e30e0786b7139,0xe5661e34b4b1e3f8,0x5303351e34e52e31,0x1e33e51e31e53303,0x18e31e5034301e35,0x35313e35b5e31303,0xe39b7e35b85b0b1,0x60e35]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=[[w2,w3,w0,w4,w1,w161,w5],[w2,w3,w0,w4,w1,w202,w5],[w2,w3,w0,w4,w1,w36,w5],[w2,w3,w0,w4,w1,w90,w5],[w2,w3,w0,w4,w1,w62,w5],[w2,w3,w0,w4,w1,w39,w5],[w2,w3,w0,w4,w1,w487,w9,w5],[w2,w3,w0,w4,w1,w488,w5],[w2,w3,w0,w4,w1,w91,w5],[w2,w3,w0,w4,w1,w9,w13,w5],[w2,w3,w0,w4,w1,w9,w92,w5],[w2,w3,w0,w4,w1,w9,w8],[w2,w3,w0,w4,w1,w133,w5],[w2,w3,w0,w4,w1,w288,w5],[w2,w3,w0,w4,w1,w134,w5],[w2,w3,w0,w4,w1,w13,w8],[w2,w3,w0,w4,w1,w92,w5],[w2,w3,w156,w4,w1,w5],[w2,w3,w27,w4,w1,w13,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 517) (nx := stop_x_7) (decHints stop_P 1558 [0x1b73b5b762e32727,0x2df303371e31e1df,0xb1e365c1e633039d,0xf1e323b5b2d72df1,0xc1e603b1f301e328,0x34b0e311e31ae365,0xb1e6139313e35b5e,0x3313111e3667e363,0x232e0407e52afe04,0x90ad0f0b0bd0fa1e,0x202c01e21012e090,0x20e0601e20d2df0e,0x690df3b2e4545400,0xed2df0b42e1df2b4,0x2df043304002df34,0xb43346464012dfe0,0x35690df3b5182df2,0xdf3031df0b5192df,0x551f0b05692df592,0x4434434434341e60,0xb0b2b33434130413,0x61892b10b92b32b2,0xe631d2df6630e41e,0x27273e64b62d2df4,0xdf1b7590dfdc71e6,0xdf1c7fd2df0b74e1,0x64bdb074b0b07102,0x2282df1b2e6b2f1e,0x2292df1c2590dfdc,0xb02792dfdb238f0b,0x49e6b2f1e60281f0,0xb0b1b1b3e6364636,0x61891b10b91b81b1,0x2f5e6b2f4e6b2f1e,0x6b04043e0661611b,0xb005e1df6b0a60df,0x701a0010b00a000,0xca02c6b02c805047,0x2c0b002c2c02ca02,0xa40b4846b4020700,0x747b430bf4430b44,0x6b90b16b98a0b6ba,0xd2df0b70e0786b71,0x4b0b4b0b67eaf7a3,0xb06407e2df42e067,0x6e1df2b0d80df6,0x60130010b003000b,0x6b0382df2b030460,0xf0b0392df30d80df,0xa92df992df0231d,0x343406060030f0b0,0x3413441344344344,0xb92b32b2b6b2b334,0x630e01e616b92b16,0x78e630e2df64d2df,0x1e2770b710100b2e,0xb60b634341e20207,0x181b0b1b181777b7,0x774b0b770b77010b,0xe3622e766775d70b,0x16334e66e175e161,0x11e6072700e75e12,0xe13636334633465e,0x2e06602e63e1005f,0xdf1b0c80df6b0404,0x10b001c000b008e1,0x6046605d6011c00,0xc80df6b0482df1b,0xdf08af0b0492df1c,0x21f0b00c92dfb92,0x4664664646406060,0xb1b6646643644364,0xb16b91b6b6b1b6b6,0x5d0e60e01e616b91,0x5cf30e616115d5e6,0x842df300e140e181,0x118312df3f02df03,0x3a2df50b5f92df0b,0xe34360b4140e1030,0x12e2df0b1414ae10,0xb60e40400e3630b1,0x343483b30b3760b0,0x3b8312df3f02df0e,0xa2df50b50a2df0b3,0x2e34db2df0b40307,0x332e413185b0b5b8,0x22df30b371e0b0e4,0xf33242df7a1dfaae,0xe140f1e1ecf2e13c,0x2df5d5d0b0b5d5d2,0x5f5e1582df1a3385,0xbaa1a2dfe92df10,0xdf3e1a0ba5daa11f,0xb336cb2df0e12e2,0xfe15d30b35d5c336,0xb0b5d0b5d1140f02,0xdf44545460b4b0b4,0xb40b0df3b46448e2,0xf0b04340b4be1df2,0x302df202df04cd2d,0xd3b51d2b43346464,0x51d4d31da51d351,0x4434434341e600e3,0x2b33434130413443,0x92b10b92b32b2b0b,0x3ad2df630e41e618,0xdfdc71e627277e6,0x7a70b7ce1df1b7fa,0x66502df0c070c0b0,0xa20c0c20c1b4e60c,0xb0b024b0c20ca20c,0x36463649e6a66024,0x10b91ba1b0b1b3e6,0x60c4e60c1e61891b,0x4242406616110c5e,0xdf2b49c3b46448b4,0x45c341e2df0b4de1,0x64602df8b048b0b0,0x882df2b43346648b,0x31df0b25c329c3b2,0x28b0b022a2df8b35,0xb344364434341e60,0x3348b13441366448,0x92b32b2b0b2b0e34,0x630e41e61892b10b,0xe313118b4e638b6,0x6cf2e3cbfaaf22df,0x12e2df11ee1df2e1,0x212df2e3742df30e,0x82df11e38b0b0b8b,0xe34a2df3148f5e19,0x32e135e1a0ba8ba2,0xb3611302fe11e38b,0x5b2e454543360e38,0xf33434fe1df5b45b,0xb43340b48b43012d,0xf1e355b5b5a82df5,0xb00e3038a2df3315,0x41e3434343458b50,0x1e5b10e31393e343,0xe0334b0e364e30e4,0x100f1df101104042,0xd82df10304707010,0x45e1020701010110,0x5b43645454de1343,0x434341f1df5b45b,0xb4334648b4330433,0xf1e355b5b5e82df5,0x8b561e35a2df3358,0x1441344314434346,0xe35b2e3434130431,0xe364e30e465b5b62,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 275 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w26,w2,w3,w0,w4,w1,w5],[w11,w2,w3,w0,w4,w1,w5],[w32,w2,w3,w0,w4,w1,w5],[w17,w2,w3,w0,w4,w1],[w17,w2,w3,w0,w4,w1,w5],[w33,w2,w3,w0,w4,w1,w5],[w58,w2,w3,w0,w4,w1,w5],[w30,w2,w3,w0,w4,w1,w5],[w71,w2,w3,w0,w4,w1,w5],[w25,w2,w3,w0,w4,w1,w5],[w14,w2,w3,w0,w4,w1,w5],[w10,w2,w3,w0,w1,w5],[w16,w2,w3,w0,w4,w1,w5],[w64,w2,w3,w0,w4,w1,w5],[w12,w2,w3,w0,w4,w1,w5],[w21,w2,w3,w0,w4,w1,w5],[w51,w2,w3,w0,w4,w1,w5],[w66,w2,w3,w0,w4,w1,w5],[w2,w49,w3,w0,w4,w1,w5],[w2,w7,w3,w0,w1,w5],[w2,w34,w3,w0,w4,w1,w5],[w2,w106,w3,w0,w4,w1,w5],[w2,w3,w80,w0,w4,w1,w5],[w2,w3,w75,w0,w4,w1,w5],[w2,w3,w0,w27,w4,w1,w5],[w2,w3,w0,w4,w201,w1,w5],[w2,w3,w0,w4,w1,w9,w5],[w2,w3,w0,w4,w1,w13,w5],[w2,w3,w0,w4,w1,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 275) (nx := stop_x_8) (decHints stop_P 2642 [0xc1df0909020f0110,0x9064cd07d1df460a,0xf9e2f6b102d1b5f1,0x760b0f51f31f5e1d,0xf104042e0674b04b,0x51f31f1011f6b0b5,0xb5f05047070121f1,0x7071f010b5f1030f,0x41441f150f114020,0x171b5f11b5f1747b,0xff1f7181fb2f11dc,0xdd80fba1dfa20fd2,0xdfa6a1f0e15a1dfa,0x91e1996a8d01f8d1,0xc6a4b3d4ba6f2f2e,0x3f03f12f44f6c996,0x3f1b1f91aa0df191,0x3d33f16f171f26f4,0x116c996c96c23f3d,0x96c96c191991196c,0xf161f36f64f19119,0x119108f3d3d54f34,0x2f3d22f3d1191919,0xebf46402f40f3d13,0xf36493644a1df464,0x63931e1640e19c1d,0x454546364636492f,0xb1280df1464442f4,0x3464641418f184f2,0x15280df1146f2b43,0x631131141e6161f5,0x6116161e13434161,0xf6b4f66af0e6156f,0xe8ced112e67af62a,0x3f676f2af2af96f0,0x86fed1ed1ed6a4f6,0x666f2af61f1f73f1,0xf2af1eded11c4fed,0x2e16d4f1ed116102,0xe63a1df0e6b9f0e6,0x1e17e68c1df0e690,0x1e627270e14b6696,0x17a6f15af1b1ed17,0x53f1b3e68c68c0e6,0x8c0e6140f212ed11,0x5e616616110e68c6,0x18c6116611b111b1,0xf06606118c68c61e,0xaf05f45cf09090b6,0xf6b102d1a5f6b901,0x6e1df310bd1df928,0xc4b231df76013cd0,0xdd1df6031df64b08,0x5f06c6f405f462e0,0xa5fe4f6b0a5f6ba,0xa5f030460703038f,0x3f030a5f6b0f4f,0x3434343434340206,0xf8b368b6b633b6b3,0x30cf5b6f3a4f638a,0x5939930e6a9f583f,0x8d37e1df31395131,0x61e5664b34b56313,0xdf5b515f63b31df3,0xb63525f358f95580,0xdf6c9696930e658,0x5636c536c56c9558,0x36361e393639666c,0x9af8b3695b6395b3,0xbf0e1c9f0e166f63,0xf117b1df0e190e1a,0x1df61e18c4bce192,0xe16336d6faaa3f9d,0x33668b8b61e152f2,0x8ba6134f5e1e6f16,0x35f363f6f6166e16,0x91df6631cf663de1,0x6636b1df6639663e,0x8e1df31396131663,0xa8f3627270e61363,0xaf1b7180df4b7663,0x23668c1e63798f3b,0x180df4b288f1b663,0x30e68c1e6308f232,0x636635f0e3631b36,0x6368c1e631b4b31e,0x656c09f09906638c,0x1df96083f5ad1df0,0xd10af0af10b3f945,0xdd90fecf0127f902,0x9f0604b24b06210,0xf0af90505096c090,0xf8f045f09eaf900a,0x6c906c905052020,0x950af5020206c06c,0xf92560f2d6f537f5,0x60f22960f20af90a,0x41af6476f260f62f,0x64664891df664966,0x64ae1df614961416,0x4d9f1e648c1e6416,0xfad46c6f46464545,0xf467f447f2b4480d,0x415f0e646464161d,0x7f5480df3c5c3f2b,0xf6464641e6513f55,0xd2b664664664661d,0x2d0e6faf3e6ad2ba,0x1bf999f0e9b3f90e,0x9ec939f92bf987f9,0x9f72feaf9977f97f,0x11f79f29f47fe4f5,0xf3fd3fecece3f19f,0xbf9b1f9a7f958f9,0xf84fb71df75f9ec9,0xc69fbafecec49f52,0x1186f5afecc71dfe,0xe185f0e190e1b0f,0x8c4bce160e1cd1df,0x8faa081dffbf61e1,0x9f3e1161df333bff,0xc1c281df121f3e11,0xf1a33381dff71df1,0xca4bf116f5e1481d,0x66be131c35c5e1a1,0x18e689f0e690e64b,0x10e6be1df6169616,0x1e6295f795f270e6,0xd3f1b7380df4b1b7,0xe6f71df7a81df71b,0xdf4b25bf1b2e68c2,0xc1e6223f26bf2380,0xc1e64b1b4b1bce68,0x9f09900e68c0e68,0x64b6f0ed1df4606c,0xf9102d1160df6b90,0x91df10e81df9d81d,0x1f81df20f0ce1df1,0x9096c0674b04b760,0x60df6b90404009f0,0x81df07bf0977f901,0x60df6c9050470700,0x6c6c06c90091df1,0x1df4946b4020706c,0xb96b9747b4a3f439,0xf491dfa2f7796b76,0x9060a5f6096f7a2,0x2d10e6066465f06,0xe1df610c81df9661,0x1e00e600e601660d,0xdf6b064606d91df4,0xb91df072f2b0470,0x8bf2b060460603bf,0xf0a91df0470df6b0,0x4646464640606044,0xbf3e66b2b6b2b646,0x109010b5f100e69,0xf1df0e1df0e1055f,0xd1e10761df60e109,0xe100e1e71df1e102,0xb81df60e108c4b0,0x1129f100e104042e,0x30470700e101bbf,0x7010101101a1df1,0x4b60de134345e102,0x606460c1f0609060,0xdf966102d10e6064,0x616600f1df610d71,0x4040095f095f000e,0xe3f1b0f70df4b1b0,0x68c6281df0dbf01b,0xcbf1b06040e608c,0x3f09a1df0f70df4b,0x6464646464060603,0xc3e64b1b4b1b6646,0xdaf40d1df4640e68,0xd46444cf44545464,0x42cf4f3f949a0dfa,0x6646c0e6464381df,0x4f1df61496141664,0xe691e640e641664,0x56c56c56c956c964,0x46464649646641e6,0xe63cf3e6ad9ad96,0xf9c8f1d1dfbb1df9,0xf6c6c99091df6cb3,0x1dfc3ff4feb1df8b,0xcbf481df30f8cf1a,0x1df96c2d95bffcfc,0xd8f92c1df917f9fb,0x96c96c96ce8f9fc9,0x6c96c9ab1df6c96c,0xe6f46f3c1dfcb1df,0xc0c1df88ffcfc7cf,0xf0e1c4f53ffc9cff,0xdf6c996c1107f1dc,0x11a7f2e157f33a91,0xf1c1c9a1df0e1acf,0xe14e1df0e16c116b,0x1df61e18c4bce160,0xe194e16c19336c15,0x16c1df3e196c96c2,0xcf14fae131c35c0e,0xcaf63d1df0e61e1b,0xa0df4b71e6272766,0x664bf7ccf70bf978,0x6961618e66c2e68c,0xc94e610e65f1df61,0xc1b26c92ab1df1b6,0x94b901fe69626c26,0x540e68c0e691e64b,0x1148f1fd1df0e154,0x64641e175f2e11e4,0xf143341193f190e1,0x2e16111e65e1cb1d,0xe18c64e168f2e12d,0x43642e162e1b8f61,0xe1df4642424be163,0x6d1df4464531df41,0x9f2b4080df4b4644,0x648c645c45d1df44,0x26464c31df696646,0x80df4b27cf2b646,0x646641e6254f25c2,0x646f1df614961416,0x46641b646640e616,0xb4b2b0e640e6f6f6,0x454540e68c3e64b2,0x46646405f46d91df,0xf59f50f41af5b1af,0x4648b4342e1df41a,0x36cf44b31df334cf,0x5eb1df1af9483f39,0x8b56312f5351af5b,0xdf34343405fa5f46,0x436d1df4342f4af1,0xf31493141394a8f3,0x4b44b3641394f4fc,0xb368b5b633b5b363,0x6272763f633e1df8,0xe1df0e169f2e1633,0xf16332e63e191f1f,0x63e174f194e10c1d,0x136363e16164e11e,0xf1e18c611ed605fe,0xdfb91df45f2c2c7b,0xb0f1b0f67f38f2e1,0xf31f1bbf179fb0f1,0x81df5d5ddbf2e151,0xcfb0f2c25f2c2cfa,0x3f2cacf12cb0f118,0xccc1dfbc1df126f4,0xd2cccf92cdd10f92,0xf1df1b0f11b0f2c5,0x2f1df64d1df118f1,0x1dfaaf78f6c2ffcf,0x9b0f1e198f5d5d5d,0xf15d1b0f119b0f11,0x3f1df5d151fb5f31,0xb5d6ee1df73fa6f1,0x1d391df6e1f4b5d4,0xdf63af1df3637f1d,0xdf92f192f192f661,0x1df141f1f1df1b71,0xdfcd3fcf37a1df6a,0x3668b8b6781df681,0xd92f113c1df92f63,0x136f64f1d6c1df11,0xd8d393ec1dfdc1df,0x3161311668b8b691,0x2f1192f136362e16,0x18b1611931195b19,0xd4f617f1df8b1663,0x491df634b8b4b366,0xf3e1df9bf62fbcbc,0xf9f1f9f1f9ffaf8a,0xc181f3f1df1c71df,0xc9afbc3cf8c4b4b8,0xf1bcf9f119cff9fb,0xb4b8c132f22fbcbc,0xf1df1f9f11f9f8c4,0xc8c4b4b8c8c156f7,0x8ced8c14b14b1e18]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 29 = stop_d_9.length := rfl
def stop_d_10:=[[w2,w3,w0,w4,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 29) (nx := stop_x_9) (decHints stop_P 58 [0x61f30fd2f6c6c21f,0xe2f71f2e2d20f10f,0xf8c8c31ff1fcd40f,0x81f2d6cdd6c41f11,0x1f6c51f6c2d2d6c,0xf1e2d6c8c6c91f6c,0xc8cf2fc2f8d03fa1,0x2f2d8c8c2e2de1f8,0x80f90f8c34f8c0]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 15913628510046392661
def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [0, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 20) (p3 := 21) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127282__k13

theorem PEqualNP.Outside.V_meta_127282__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15913628510046392661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15913628510046392661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127282__k13.upper, PEqualNP.Outside.V_meta_127282__k13.lower⟩
