import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127880__k13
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
def w0:=0xff00ff00ff00ff00
def w1:=0xaaaaaaaaaaaaaaaa
def w2:=0xffff0000ffff0000
def w3:=0xf0f0f0f0f0f0f0f0
def w4:=0xcccccccccccccccc
def w5:=0xff000000ff0000
def w6:=0xfcfcfcfcfcfcfcfc
def w7:=0xf000f000f000f0
def w8:=0xff000000ff000000
def w9:=0xf0f00000f0f00000
def w10:=0xfcfc0000fcfc0000
def w11:=0xf000f000f000f000
def w12:=0x3030303030303030
def w13:=0xcc00cccccc00cccc
def w14:=0xccffccccccffcccc
def w15:=0xfff0fff0fff0fff0
def w16:=0xffffff00ffffff00
def w17:=0xccfcccfcccfcccfc
def w18:=0x3300330033003300
def w19:=0xcccc0000cccc0000
def w20:=0xfafafafafafafafa
def w21:=0xf0f00000f0f0000
def w22:=0xaafaaafaaafaaafa
def w23:=0xff0f0000ff0f0000
def w24:=0xff000000ff00
def w25:=0x8888888888888888
def w26:=0xfff0ff00fff0ff00
def w27:=0x2222222222222222
def w28:=0xcc00cc00cc00cc00
def w29:=0xfff00000fff0000
def w30:=0xf000f000f000f00
def w31:=0xf000f0f0f000f0f0
def w32:=0x3300ff003300ff00
def w33:=0xaaaa0000aaaa0000
def w34:=0x5500550055005500
def w35:=0xffaaffaaffaaffaa
def w36:=0xccff0000ccff0000
def w37:=0xf00ff000f00ff00
def w38:=0xaa0aaa0aaa0aaa0a
def w39:=0x5555000055550000
def w40:=0xfc00fc00fc00fc00
def w41:=0x300ff000300ff00
def w42:=0x3333000033330000
def w43:=0xa0a0a0a0a0a0a0a
def w44:=0x5050505050505050
def w45:=0xfc00fcfcfc00fcfc
def w46:=0xfffcff00fffcff00
def w47:=0xffccffccffccffcc
def w48:=0xf0ff0000f0ff0000
def w49:=0xfcfc0000fcfc
def w50:=0xfff00000fff00000
def w51:=0xfc00fc00fc00fc
def w52:=0xaa00aa00aa00aa00
def w53:=0xf0f0f000f0f0f0
def w54:=0xf0fff0f0f0fff0f0
def w55:=0x5500ff005500ff00
def w56:=0xf0000000f00000
def w57:=0xff00ff00ff00ff0
def w58:=0x30f030f030f030f0
def w59:=0x8a8a8a8a8a8a8a8a
def w60:=0xcc0ccc0ccc0ccc0c
def w61:=0xff0fff00ff0fff00
def w62:=0x88aa88aa88aa88aa
def w63:=0xbabababababababa
def w64:=0xbbaabbaabbaabbaa
def w65:=0xeeeeeeeeeeeeeeee
def w66:=0xc0c0c0c0c0c0c0c
def w67:=0x4444444444444444
def w68:=0xf8f8f8f8f8f8f8f8
def w69:=0x7070707070707070
def w70:=0xf0f000f0f0f000f0
def w71:=0xfcf0fcfcfcf0fcfc
def w72:=0xcc00cc00cc00cc
def w73:=0xf000ff00f000ff00
def w74:=0xf0f00000f0f0
def w75:=0x30ff303030ff3030
def w76:=0x3322332233223322
def w77:=0xfcf0fcf0fcf0fcf0
def w78:=0xcfcf0000cfcf0000
def w79:=0xfafa0000fafa0000
def w80:=0xaa00aa00aa00aa
def w81:=0x30f0303030f03030
def w82:=0x7777000077770000
def w83:=0xaaff0000aaff0000
def w84:=0x7700770077007700
def w85:=0xcf00cf00cf00cf00
def w86:=0xffff0000ffff00
def w87:=0x33ff000033ff0000
def w88:=0x55ff000055ff0000
def w89:=0xaaffaaaaaaffaaaa
def w90:=0xccfc0000ccfc0000
def w91:=0xfc000000fc000000
def w92:=0xcccc0000cccc
def w93:=0xfcfcccccfcfccccc
def w94:=0x30ff000030ff0000
def w95:=0xafaf0000afaf0000
def w96:=0xfc000000fc0000
def w97:=0xf0a0f0a0f0a0f0a
def w98:=0x88f888f888f888f8
def w99:=0xffaa0000ffaa0000
def w100:=0xf0000000f0000
def w101:=0xfa00fa00fa00fa
def w102:=0xa0a0a0a0a0a0a0a0
def w103:=0xffaaff00ffaaff00
def w104:=0xc0c0c0c0c0c0c0c0
def w105:=0xdcdcdcdcdcdcdcdc
def w106:=0xf0000000f0000000
def w107:=0x3030ff303030ff30
def w108:=0xaa00aaaaaa00aaaa
def w109:=0xfcfc00fcfcfc00fc
def w110:=0xff00fff0ff00fff0
def w111:=0xff30ff30ff30ff30
def w112:=0x3ff000003ff0000
def w113:=0xff0aff0aff0aff0a
def w114:=0xfff0f0f0fff0f0f0
def w115:=0x3300ffcc3300ffcc
def w116:=0xf5f0f5f0f5f0f5f0
def w117:=0xffff00f0ffff00f0
def w118:=0xffffaaaaffffaaaa
def w119:=0x88aa00aa88aa00aa
def w120:=0xaafa00f0aafa00f0
def w121:=0xcccc00cccccc00cc
def w122:=0xccfc00f0ccfc00f0
def w123:=0xfa00fa00fa00fa00
def w124:=0xfcccfcccfcccfccc
def w125:=0xfcf00000fcf00000
def w126:=0xffffccccffffcccc
def w127:=0x3000ff003000ff00
def w128:=0xaaaaffaaaaaaffaa
def w129:=0xaf00af00af00af00
def w130:=0xc0f0c0f0c0f0c0f0
def w131:=0xcc00ff00cc00ff00
def w132:=0xcfcfcccccfcfcccc
def w133:=0xf0f0fcfcf0f0fcfc
def w134:=0xfc0c0000fc0c0000
def w135:=0xfcfcf0f0fcfcf0f0
def w136:=0xffcc0000ffcc0000
def w137:=0xfffaff00fffaff00
def w138:=0xff00cc00ff00cc
def w139:=0xf0000000f000000
def w140:=0x3030fcfc3030fcfc
def w141:=0x3300000033000000
def w142:=0x3330333033303330
def w143:=0x33cc33cc33cc33cc
def w144:=0xaafa0000aafa0000
def w145:=0xbbaaffaabbaaffaa
def w146:=0xcc000000cc000000
def w147:=0xdd00dd00dd00dd00
def w148:=0xf3f0f3f0f3f0f3f0
def w149:=0xf4f4f4f4f4f4f4f4
def w150:=0xf5f50000f5f50000
def w151:=0xfafaaaaafafaaaaa
def w152:=0xfafaf0f0fafaf0f0
def w153:=0xffccff00ffccff00
def w154:=0x88ff888888ff8888
def w155:=0xaaaa00aaaaaa00aa
def w156:=0xbafabababafababa
def w157:=0xcc88cc88cc88cc88
def w158:=0xccccffccccccffcc
def w159:=0xeeee0000eeee0000
def w160:=0xf0f0f000f0f0f000
def w161:=0xffcfff00ffcfff00
def w162:=0xf0c0f0c0f0c0f0c
def w163:=0xfff00f00fff00f0
def w164:=0x3030f0f03030f0f0
def w165:=0x30fc30fc30fc30fc
def w166:=0x5000ff005000ff00
def w167:=0x5050f0f05050f0f0
def w168:=0x50ff505050ff5050
def w169:=0x88ff000088ff0000
def w170:=0xaaaa2222aaaa2222
def w171:=0xccfc00fcccfc00fc
def w172:=0xcf000000cf000000
def w173:=0xcfcccfcccfcccfcc
def w174:=0xcfcfcf00cfcfcf00
def w175:=0xdddd0000dddd0000
def w176:=0xf0c0f0c0f0c0f0c0
def w177:=0xfa00fafafa00fafa
def w178:=0xfaf0faf0faf0faf0
def w179:=0xfcff0000fcff0000
def w180:=0xff00ffaaff00ffaa
def w181:=0xff22ff22ff22ff22
def w182:=0xaaaa0000aaaa
def w183:=0xcf000000cf0000
def w184:=0xff00aa00ff00aa
def w185:=0x500ff000500ff00
def w186:=0xa0aaaaa0a0aaaaa
def w187:=0xe0e0e0e0e0e0e0e
def w188:=0xf0affaa0f0affaa
def w189:=0xf0f0a0a0f0f0a0a
def w190:=0xfff0f000fff0f00
def w191:=0x3000303030003030
def w192:=0x30f0f0f030f0f0f0
def w193:=0x50f050f050f050f0
def w194:=0x5500000055000000
def w195:=0x55aa55aa55aa55aa
def w196:=0x88fa88fa88fa88fa
def w197:=0x8c8c8c8c8c8c8c8c
def w198:=0xaa000000aa000000
def w199:=0xaafaaaaaaafaaaaa
def w200:=0xccfcccccccfccccc
def w201:=0xccfcfcfcccfcfcfc
def w202:=0xccffcc00ccffcc00
def w203:=0xcececececececece
def w204:=0xcf0f0000cf0f0000
def w205:=0xe0e0e0e0e0e0e0e0
def w206:=0xee00ee00ee00ee00
def w207:=0xf0f03030f0f03030
def w208:=0xf0fff000f0fff000
def w209:=0xf3f0fff0f3f0fff0
def w210:=0xf500f500f500f500
def w211:=0xf8f80000f8f80000
def w212:=0xfcf0cc00fcf0cc00
def w213:=0xfcfc00f0fcfc00f0
def w214:=0xfcfcfc00fcfcfc00
def w215:=0xff330000ff330000
def w216:=0xff50ff50ff50ff50
def w217:=0xff550000ff550000
def w218:=0xffafff00ffafff00
def w219:=0x55000000550000
def w220:=0xaf000000af0000
def w221:=0xfa000000fa0000
def w222:=0xfafafa00fafafa
def w223:=0xaaa0aaa0aaa0aaa
def w224:=0xf00fff00f00fff0
def w225:=0xf0ff0f00f0ff0f0
def w226:=0x3232323232323232
def w227:=0x5050ff505050ff50
def w228:=0x50ff000050ff0000
def w229:=0x55f055f055f055f0
def w230:=0x55f5000055f50000
def w231:=0x8f8f00008f8f0000
def w232:=0xa0f0a0f0a0f0a0f0
def w233:=0xc0f000f0c0f000f0
def w234:=0xccccfcfcccccfcfc
def w235:=0xf030f030f030f030
def w236:=0xf0a0f0a0f0a0f0a0
def w237:=0xf0f0fff0f0f0fff0
def w238:=0xf0faf0faf0faf0fa
def w239:=0xf0fcf0fcf0fcf0fc
def w240:=0xf8f88888f8f88888
def w241:=0xfaaafaaafaaafaaa
def w242:=0xfcf0f0f0fcf0f0f0
def w243:=0xfcfffcfcfcfffcfc
def w244:=0xff000f00ff000f00
def w245:=0xff00fffcff00fffc
def w246:=0xff300000ff300000
def w247:=0xff88ff88ff88ff88
def w248:=0xffccccccffcccccc
def w249:=0xfffcfffcfffcfffc
def w250:=0x33000000330000
def w251:=0xaa000000aa0000
def w252:=0xaaaaaa00aaaaaa
def w253:=0xcc000000cc0000
def w254:=0xf0fff000f0fff0
def w255:=0xfc00cc00fc00cc
def w256:=0xff00f000ff00f0
def w257:=0x300030003000300
def w258:=0x303000003030000
def w259:=0x3f0fff003f0fff0
def w260:=0x5ff000005ff0000
def w261:=0xaff00000aff0000
def w262:=0xaff0a0a0aff0a0a
def w263:=0xcff00000cff0000
def w264:=0x3302330233023302
def w265:=0x3330fff03330fff0
def w266:=0x3333222233332222
def w267:=0x7700000077000000
def w268:=0x8a0a8a0a8a0a8a0a
def w269:=0x8a0a8a8a8a0a8a8a
def w270:=0xa8aa00aaa8aa00aa
def w271:=0xaa00ff00aa00ff00
def w272:=0xaaaaeeeeaaaaeeee
def w273:=0xaaffaa00aaffaa00
def w274:=0xabaaffaaabaaffaa
def w275:=0xaf000000af000000
def w276:=0xb0b0b0b0b0b0b0b0
def w277:=0xbafabafabafabafa
def w278:=0xbb00bb00bb00bb00
def w279:=0xcccfcccccccfcccc
def w280:=0xcceecceecceeccee
def w281:=0xecececececececec
def w282:=0xf00ff0f0f00ff0f0
def w283:=0xf050f050f050f050
def w284:=0xf0f0a0a0f0f0a0a0
def w285:=0xf0fa00aaf0fa00aa
def w286:=0xf0fc00ccf0fc00cc
def w287:=0xf2f2f2f2f2f2f2f2
def w288:=0xf300f300f300f300
def w289:=0xfafa0a0afafa0a0a
def w290:=0xfafafa00fafafa00
def w291:=0xfc0cfc0cfc0cfc0c
def w292:=0xff000300ff000300
def w293:=0xff0cff0cff0cff0c
def w294:=0xff303030ff303030
def w295:=0xff33ff00ff33ff00
def w296:=0xff55ff00ff55ff00
def w297:=0xffaaaaaaffaaaaaa
def w298:=0xfff000f0fff000f0
def w299:=0xffff3030ffff3030
def w300:=0xfffff000fffff000
def w301:=0xfffff0f0fffff0f0
def w302:=0xee00ee00ee00ee
def w303:=0xf0fcfc00f0fcfc
def w304:=0xf800f800f800f8
def w305:=0xfcfcfc00fcfcfc
def w306:=0xff003000ff0030
def w307:=0x3fcff0003fcff00
def w308:=0xc0ccccc0c0ccccc
def w309:=0xc0f0c0c0c0f0c0c
def w310:=0xf0aff0a0f0aff0a
def w311:=0xf0f0c0c0f0f0c0c
def w312:=0xff000000ff00000
def w313:=0x1100ff001100ff00
def w314:=0x22ff000022ff0000
def w315:=0x3000300030003000
def w316:=0x3030000030300000
def w317:=0x3c3c3c3c3c3c3c3c
def w318:=0x5550fff05550fff0
def w319:=0x55f500f055f500f0
def w320:=0x5a5a5a5a5a5a5a5a
def w321:=0x70ff707070ff7070
def w322:=0x88aaaaaa88aaaaaa
def w323:=0x88f8f8f888f8f8f8
def w324:=0xa0ffa0a0a0ffa0a0
def w325:=0xaaaa0a0aaaaa0a0a
def w326:=0xaaaafafaaaaafafa
def w327:=0xaafafafaaafafafa
def w328:=0xafafaf00afafaf00
def w329:=0xbbaaffeebbaaffee
def w330:=0xbbbb0000bbbb0000
def w331:=0xc0c0f0f0c0c0f0f0
def w332:=0xc0f0c0c0c0f0c0c0
def w333:=0xcc00cc88cc00cc88
def w334:=0xcc0fcccccc0fcccc
def w335:=0xcc44cccccc44cccc
def w336:=0xcccc0c0ccccc0c0c
def w337:=0xcccc8888cccc8888
def w338:=0xcf0fcc00cf0fcc00
def w339:=0xcf8acf8acf8acf8a
def w340:=0xcfccffcccfccffcc
def w341:=0xcfffcccccfffcccc
def w342:=0xd0d0d0d0d0d0d0d0
def w343:=0xdc50dcdcdc50dcdc
def w344:=0xdcdcfcfcdcdcfcfc
def w345:=0xdcfcdcfcdcfcdcfc
def w346:=0xddccddccddccddcc
def w347:=0xeeeecccceeeecccc
def w348:=0xf00f0000f00f0000
def w349:=0xf050f0f0f050f0f0
def w350:=0xf0f0c0c0f0f0c0c0
def w351:=0xf0faf0f0f0faf0f0
def w352:=0xf4f40000f4f40000
def w353:=0xf5f00000f5f00000
def w354:=0xf5f05500f5f05500
def w355:=0xfa000000fa000000
def w356:=0xfaaa0000faaa0000
def w357:=0xfafa00fafafa00fa
def w358:=0xfc00cc00fc00cc00
def w359:=0xff030000ff030000
def w360:=0xff050000ff050000
def w361:=0xff500000ff500000
def w362:=0xff505050ff505050
def w363:=0xff70ff70ff70ff70
def w364:=0xccfc0000ccfc
def w365:=0xcccccc00cccccc
def w366:=0xf000fc00f000fc
def w367:=0xf0ccfc00f0ccfc
def w368:=0xfa00aa00fa00aa
def w369:=0x333000003330000
def w370:=0x555000005550000
def w371:=0x7ff000007ff0000
def w372:=0xa0f0a0a0a0f0a0a
def w373:=0xaaa00000aaa0000
def w374:=0xccc00000ccc0000
def w375:=0xccc0ccc0ccc0ccc
def w376:=0xcfc00000cfc0000
def w377:=0xcff0c0c0cff0c0c
def w378:=0xf000f0a0f000f0a
def w379:=0xf00cf000f00cf00
def w380:=0xf0a0a0a0f0a0a0a
def w381:=0xf0f0f000f0f0f00
def w382:=0xfaa0faa0faa0faa
def w383:=0xff0f0f00ff0f0f0
def w384:=0xfff0aaa0fff0aaa
def w385:=0xfff0ccc0fff0ccc
def w386:=0xfffff000fffff00
def w387:=0x22aa222222aa2222
def w388:=0x22ff222222ff2222
def w389:=0x3000fcfc3000fcfc
def w390:=0x3033303030333030
def w391:=0x30f000f030f000f0
def w392:=0x30fc000030fc0000
def w393:=0x30ff30f030ff30f0
def w394:=0x3300332233003322
def w395:=0x3303000033030000
def w396:=0x3322222233222222
def w397:=0x3330330033303300
def w398:=0x3330fffc3330fffc
def w399:=0x33f033f033f033f0
def w400:=0x33f0fff033f0fff0
def w401:=0x33ff00cc33ff00cc
def w402:=0x3f003f003f003f00
def w403:=0x4455000044550000
def w404:=0x44ff000044ff0000
def w405:=0x50f0505050f05050
def w406:=0x5f005f005f005f00
def w407:=0x70ff000070ff0000
def w408:=0x7400fcfc7400fcfc
def w409:=0x7530753075307530
def w410:=0x7707000077070000
def w411:=0x7770770077707700
def w412:=0x7770777077707770
def w413:=0x80f080f080f080f0
def w414:=0x888a88aa888a88aa
def w415:=0x88a888a888a888a8
def w416:=0x88aa002288aa0022
def w417:=0x88aa888888aa8888
def w418:=0x88c888c888c888c8
def w419:=0x88f8000088f80000
def w420:=0x88f8888888f88888
def w421:=0x8aaa8a8a8aaa8a8a
def w422:=0x8caf8c8c8caf8c8c
def w423:=0x8cff8c8c8cff8c8c
def w424:=0x8f008f008f008f00
def w425:=0x8f8f88888f8f8888
def w426:=0xa000aaaaa000aaaa
def w427:=0xa0f000f0a0f000f0
def w428:=0xaa0a0a0aaa0a0a0a
def w429:=0xaa0aaaaaaa0aaaaa
def w430:=0xaafa00faaafa00fa
def w431:=0xafaaffaaafaaffaa
def w432:=0xafffaaaaafffaaaa
def w433:=0xbbaaaaaabbaaaaaa
def w434:=0xc000ccccc000cccc
def w435:=0xc0f00000c0f00000
def w436:=0xcc0000cccc0000cc
def w437:=0xcc0c0000cc0c0000
def w438:=0xcc0ccc00cc0ccc00
def w439:=0xcc0ccccccc0ccccc
def w440:=0xcc0f0000cc0f0000
def w441:=0xcc33cccccc33cccc
def w442:=0xcc88cccccc88cccc
def w443:=0xccc00000ccc00000
def w444:=0xccc0cc00ccc0cc00
def w445:=0xccc0ccccccc0cccc
def w446:=0xccddccccccddcccc
def w447:=0xcceecccccceecccc
def w448:=0xccefccccccefcccc
def w449:=0xccf0cc00ccf0cc00
def w450:=0xccf0ccccccf0cccc
def w451:=0xccfccc00ccfccc00
def w452:=0xccffccfcccffccfc
def w453:=0xccffffccccffffcc
def w454:=0xcf00ff00cf00ff00
def w455:=0xcfcf8a8acfcf8a8a
def w456:=0xdcffccccdcffcccc
def w457:=0xdcffdcdcdcffdcdc
def w458:=0xee00eeeeee00eeee
def w459:=0xeeaaeeeeeeaaeeee
def w460:=0xeecceecceecceecc
def w461:=0xeeffcccceeffcccc
def w462:=0xf00000f0f00000f0
def w463:=0xf000f0a0f000f0a0
def w464:=0xf000f500f000f500
def w465:=0xf000faaaf000faaa
def w466:=0xf000fc00f000fc00
def w467:=0xf0c0f0f0f0c0f0f0
def w468:=0xf0f05050f0f05050
def w469:=0xf0f0fafaf0f0fafa
def w470:=0xf0f3f0f0f0f3f0f0
def w471:=0xf0f5f0f0f0f5f0f0
def w472:=0xf0fa0000f0fa0000
def w473:=0xf0fc0000f0fc0000
def w474:=0xf0ffff00f0ffff00
def w475:=0xf100f100f100f100
def w476:=0xf3f03300f3f03300
def w477:=0xf3f30000f3f30000
def w478:=0xf5005500f5005500
def w479:=0xf5550000f5550000
def w480:=0xf5f0fff0f5f0fff0
def w481:=0xf800f800f800f800
def w482:=0xf800f8f8f800f8f8
def w483:=0xf888f888f888f888
def w484:=0xf8faf8f8f8faf8f8
def w485:=0xfa00aa00fa00aa00
def w486:=0xfaaaf000faaaf000
def w487:=0xfaf0aa00faf0aa00
def w488:=0xfaf0fafafaf0fafa
def w489:=0xfafaaafafafaaafa
def w490:=0xfc00fcf0fc00fcf0
def w491:=0xfc00ff00fc00ff00
def w492:=0xfcccf000fcccf000
def w493:=0xfcccfcfcfcccfcfc
def w494:=0xfcfcccfcfcfcccfc
def w495:=0xff003000ff003000
def w496:=0xff00aa00ff00aa00
def w497:=0xff00cc00ff00cc00
def w498:=0xff00ffccff00ffcc
def w499:=0xff0a0000ff0a0000
def w500:=0xff0a0a0aff0a0a0a
def w501:=0xff0affaaff0affaa
def w502:=0xff0faa0aff0faa0a
def w503:=0xff0fff0aff0fff0a
def w504:=0xff44ff44ff44ff44
def w505:=0xff880000ff880000
def w506:=0xffa0ffa0ffa0ffa0
def w507:=0xffeeff00ffeeff00
def w508:=0xfff0ff30fff0ff30
def w509:=0xfff8ff00fff8ff00
def w510:=0xfffc0000fffc0000
def w511:=0xffff3300ffff3300
def w512:=0xff000000ff0
def w513:=0xffcc0000ffcc
def w514:=0xfff00000fff0
def w515:=0xf00f0000f00f0
def w516:=0x30003000300030
def w517:=0x77000000770000
def w518:=0x8f0000008f0000
def w519:=0xcf00cc00cf00cc
def w520:=0xf000fa00f000fa
def w521:=0xf0aafa00f0aafa
def w522:=0xf0fcf000f0fcf0
def w523:=0xf200f200f200f2
def w524:=0xf3000000f30000
def w525:=0xf300f000f300f0
def w526:=0xf400f400f400f4
def w527:=0xf5000000f50000
def w528:=0xf500f000f500f0
def w529:=0xf8000000f80000
def w530:=0xf8f8f800f8f8f8
def w531:=0xfa00f000fa00f0
def w532:=0xfc00f000fc00f0
def w533:=0x303ff000303ff00
def w534:=0x3f003f003f003f0
def w535:=0x3ff030003ff0300
def w536:=0x500f5f00500f5f0
def w537:=0x5f5000005f50000
def w538:=0x5faff0005faff00
def w539:=0x777000007770000
def w540:=0xa00aaaa0a00aaaa
def w541:=0xaa00aa00aa00aa0
def w542:=0xaaa00aa0aaa00aa
def w543:=0xafa00000afa0000
def w544:=0xafa00f00afa00f0
def w545:=0xafa0afa0afa0afa
def w546:=0xbff00000bff0000
def w547:=0xc00cccc0c00cccc
def w548:=0xcfc0cfc0cfc0cfc
def w549:=0xdff00000dff0000
def w550:=0xeff00000eff0000
def w551:=0xf00af000f00af00
def w552:=0xf00afaa0f00afaa
def w553:=0xf00cfcc0f00cfcc
def w554:=0xf00f0000f00f000
def w555:=0xf02ff220f02ff22
def w556:=0xf0a0f000f0a0f00
def w557:=0xf0aff000f0aff00
def w558:=0xf0cffcc0f0cffcc
def w559:=0xfaa00000faa0000
def w560:=0xfaa0f000faa0f00
def w561:=0xfaaaaaa0faaaaaa
def w562:=0xfaaffaa0faaffaa
def w563:=0xfaf00000faf0000
def w564:=0xfaf00aa0faf00aa
def w565:=0xfcc0fcc0fcc0fcc
def w566:=0xfcf00000fcf0000
def w567:=0xfcf00cc0fcf00cc
def w568:=0xff000f00ff000f0
def w569:=0xff0fff00ff0fff0
def w570:=0x11ff000011ff0000
def w571:=0x2200222222002222
def w572:=0x2233000022330000
def w573:=0x2233222222332222
def w574:=0x2322332223223322
def w575:=0x2323000023230000
def w576:=0x2333222223332222
def w577:=0x3000f0f03000f0f0
def w578:=0x3000fc003000fc00
def w579:=0x3020ffaa3020ffaa
def w580:=0x3030003030300030
def w581:=0x3075000030750000
def w582:=0x30cfff0030cfff00
def w583:=0x30ff20aa30ff20aa
def w584:=0x30ff300030ff3000
def w585:=0x30ff30ba30ff30ba
def w586:=0x30fff0f030fff0f0
def w587:=0x3300333033003330
def w588:=0x3300f3f03300f3f0
def w589:=0x3303ff003303ff00
def w590:=0x3310331033103310
def w591:=0x3322000033220000
def w592:=0x3330303033303030
def w593:=0x3330ff003330ff00
def w594:=0x3333303033333030
def w595:=0x3333330033333300
def w596:=0x33cc00cc33cc00cc
def w597:=0x33cccccc33cccccc
def w598:=0x33fc33fc33fc33fc
def w599:=0x3f0fff003f0fff00
def w600:=0x3f3f00003f3f0000
def w601:=0x4454445444544454
def w602:=0x4455444444554444
def w603:=0x44c444c444c444c4
def w604:=0x44f444f444f444f4
def w605:=0x44ff444444ff4444
def w606:=0x4545000045450000
def w607:=0x4c4c4c4c4c4c4c4c
def w608:=0x5000f0f05000f0f0
def w609:=0x50a050a050a050a0
def w610:=0x50afff0050afff00
def w611:=0x50f0f0f050f0f0f0
def w612:=0x50ff40cc50ff40cc
def w613:=0x50ff50dc50ff50dc
def w614:=0x50fff0f050fff0f0
def w615:=0x5500555055005550
def w616:=0x5500f5f05500f5f0
def w617:=0x5505000055050000
def w618:=0x5510551055105510
def w619:=0x5550550055505500
def w620:=0x55aa000055aa0000
def w621:=0x55aaaaaa55aaaaaa
def w622:=0x55f0000055f00000
def w623:=0x55f0550055f05500
def w624:=0x55f0f0f055f0f0f0
def w625:=0x55f0fff055f0fff0
def w626:=0x5a0aff0a5a0aff0a
def w627:=0x5f0fff005f0fff00
def w628:=0x5f5f00005f5f0000
def w629:=0x7050707070507070
def w630:=0x7077000070770000
def w631:=0x7350735073507350
def w632:=0x7530000075300000
def w633:=0x7707770077077700
def w634:=0x7755000077550000
def w635:=0x7770000077700000
def w636:=0x7f0f77007f0f7700
def w637:=0x888a000a888a000a
def w638:=0x888f0000888f0000
def w639:=0x88fc888888fc8888
def w640:=0x8a0a0a0a8a0a0a0a
def w641:=0x8a8a008a8a8a008a
def w642:=0x8a8acf8a8a8acf8a
def w643:=0x8a8aff8a8a8aff8a
def w644:=0x8acf00008acf0000
def w645:=0x8b88ff888b88ff88
def w646:=0x8bff88888bff8888
def w647:=0x8c008c8c8c008c8c
def w648:=0x8c00cccc8c00cccc
def w649:=0x8c8c008c8c8c008c
def w650:=0x8caf00008caf0000
def w651:=0x8ccc88888ccc8888
def w652:=0x8f888f888f888f88
def w653:=0x8fff88888fff8888
def w654:=0xa00aa00aa00aa00a
def w655:=0xa050a050a050a050
def w656:=0xa0a0f0f0a0a0f0f0
def w657:=0xa0aa0000a0aa0000
def w658:=0xa0aa00aaa0aa00aa
def w659:=0xa0f00000a0f00000
def w660:=0xa0f0a0a0a0f0a0a0
def w661:=0xa0f0f0f0a0f0f0f0
def w662:=0xa0ff0000a0ff0000
def w663:=0xa2a2a2a2a2a2a2a2
def w664:=0xa555aaaaa555aaaa
def w665:=0xaa0a0000aa0a0000
def w666:=0xaa0aaa00aa0aaa00
def w667:=0xaa0f0000aa0f0000
def w668:=0xaa0faaaaaa0faaaa
def w669:=0xaa550000aa550000
def w670:=0xaa55aaaaaa55aaaa
def w671:=0xaaa00000aaa00000
def w672:=0xaaa0aa00aaa0aa00
def w673:=0xaaaa000aaaaa000a
def w674:=0xaaaaa00aaaaaa00a
def w675:=0xaaaaeefeaaaaeefe
def w676:=0xaaaaffeeaaaaffee
def w677:=0xaaf0aa00aaf0aa00
def w678:=0xaaff88ccaaff88cc
def w679:=0xaaffaaeeaaffaaee
def w680:=0xaaffffaaaaffffaa
def w681:=0xaf000f00af000f00
def w682:=0xaf0f0000af0f0000
def w683:=0xaf0faa00af0faa00
def w684:=0xaf23af00af23af00
def w685:=0xaf8caf8caf8caf8c
def w686:=0xafaa0f00afaa0f00
def w687:=0xafaf8c8cafaf8c8c
def w688:=0xba30ff30ba30ff30
def w689:=0xba8aff8aba8aff8a
def w690:=0xbaaabababaaababa
def w691:=0xbaaafafabaaafafa
def w692:=0xbaaaffaabaaaffaa
def w693:=0xbabaffbababaffba
def w694:=0xbafafafabafafafa
def w695:=0xbaff3030baff3030
def w696:=0xbbaabbbabbaabbba
def w697:=0xbbbabbaabbbabbaa
def w698:=0xbbbafffabbbafffa
def w699:=0xbfaf3300bfaf3300
def w700:=0xc030c030c030c030
def w701:=0xc0cc0000c0cc0000
def w702:=0xc0f00030c0f00030
def w703:=0xc0f0f0f0c0f0f0f0
def w704:=0xc0ff0000c0ff0000
def w705:=0xc0ffc0c0c0ffc0c0
def w706:=0xc333ccccc333cccc
def w707:=0xc400ccccc400cccc
def w708:=0xc444ccccc444cccc
def w709:=0xcc00cc0ccc00cc0c
def w710:=0xcc00ccfccc00ccfc
def w711:=0xcc08cc08cc08cc08
def w712:=0xcc0c0c0ccc0c0c0c
def w713:=0xcc0fcc0ccc0fcc0c
def w714:=0xcc330000cc330000
def w715:=0xcc888888cc888888
def w716:=0xccaaccccccaacccc
def w717:=0xcccc000ccccc000c
def w718:=0xccccc00cccccc00c
def w719:=0xcccceeeecccceeee
def w720:=0xcccf0000cccf0000
def w721:=0xcccfcc00cccfcc00
def w722:=0xcceeeeeecceeeeee
def w723:=0xccfc88a8ccfc88a8
def w724:=0xccfc88f8ccfc88f8
def w725:=0xccff88aaccff88aa
def w726:=0xccffcceeccffccee
def w727:=0xccffff00ccffff00
def w728:=0xceeeccccceeecccc
def w729:=0xceffccccceffcccc
def w730:=0xcf000300cf000300
def w731:=0xcf000f00cf000f00
def w732:=0xcf00cc00cf00cc00
def w733:=0xcf030000cf030000
def w734:=0xcf45cf00cf45cf00
def w735:=0xcf8a0000cf8a0000
def w736:=0xcfcc0000cfcc0000
def w737:=0xcfcc0f00cfcc0f00
def w738:=0xcfff0000cfff0000
def w739:=0xcfffcc00cfffcc00
def w740:=0xcfffcf00cfffcf00
def w741:=0xdc00dcdcdc00dcdc
def w742:=0xdc00dcfcdc00dcfc
def w743:=0xdc00fcfcdc00fcfc
def w744:=0xdc50ff50dc50ff50
def w745:=0xdcccfcfcdcccfcfc
def w746:=0xdcccffccdcccffcc
def w747:=0xdcdcffdcdcdcffdc
def w748:=0xdcfcdcdcdcfcdcdc
def w749:=0xdcfcfcfcdcfcfcfc
def w750:=0xdcff5050dcff5050
def w751:=0xddddccccddddcccc
def w752:=0xdfcf5500dfcf5500
def w753:=0xeaeaeaeaeaeaeaea
def w754:=0xee00fef0ee00fef0
def w755:=0xeecceeeeeecceeee
def w756:=0xeefe00f0eefe00f0
def w757:=0xeeff2222eeff2222
def w758:=0xeeffaaaaeeffaaaa
def w759:=0xeeffeeeeeeffeeee
def w760:=0xefaaefaaefaaefaa
def w761:=0xefefaaaaefefaaaa
def w762:=0xefefccccefefcccc
def w763:=0xf0000f00f0000f00
def w764:=0xf000f030f000f030
def w765:=0xf000f050f000f050
def w766:=0xf000f300f000f300
def w767:=0xf000fa00f000fa00
def w768:=0xf000fcccf000fccc
def w769:=0xf0303030f0303030
def w770:=0xf030f0f0f030f0f0
def w771:=0xf0505050f0505050
def w772:=0xf0550000f0550000
def w773:=0xf055f0f0f055f0f0
def w774:=0xf0a00000f0a00000
def w775:=0xf0a0a0a0f0a0a0a0
def w776:=0xf0a0f000f0a0f000
def w777:=0xf0a0f0f0f0a0f0f0
def w778:=0xf0a0ff00f0a0ff00
def w779:=0xf0aa00aaf0aa00aa
def w780:=0xf0f00030f0f00030
def w781:=0xf0f30000f0f30000
def w782:=0xf0f50000f0f50000
def w783:=0xf0f5f000f0f5f000
def w784:=0xf0fafafaf0fafafa
def w785:=0xf0fcf0f0f0fcf0f0
def w786:=0xf0fcfcfcf0fcfcfc
def w787:=0xf0fe00eef0fe00ee
def w788:=0xf0fffff0f0fffff0
def w789:=0xf1f10000f1f10000
def w790:=0xf200f200f200f200
def w791:=0xf2f20000f2f20000
def w792:=0xf3000000f3000000
def w793:=0xf300f000f300f000
def w794:=0xf300ff00f300ff00
def w795:=0xf3f00000f3f00000
def w796:=0xf3f0f0f0f3f0f0f0
def w797:=0xf3f0ff00f3f0ff00
def w798:=0xf3f3f0f0f3f3f0f0
def w799:=0xf400f400f400f400
def w800:=0xf400f4f4f400f4f4
def w801:=0xf4f44444f4f44444
def w802:=0xf5000000f5000000
def w803:=0xf500f000f500f000
def w804:=0xf500ff00f500ff00
def w805:=0xf5050000f5050000
def w806:=0xf555f000f555f000
def w807:=0xf5f000f0f5f000f0
def w808:=0xf5f055f0f5f055f0
def w809:=0xf5f0f0f0f5f0f0f0
def w810:=0xf5f0f500f5f0f500
def w811:=0xf5f0ff00f5f0ff00
def w812:=0xf5f5f0f0f5f5f0f0
def w813:=0xf7f07700f7f07700
def w814:=0xf7f0f7f0f7f0f7f0
def w815:=0xf888f8f8f888f8f8
def w816:=0xf8ff8888f8ff8888
def w817:=0xfa00f000fa00f000
def w818:=0xfa00f0f0fa00f0f0
def w819:=0xfa00faf0fa00faf0
def w820:=0xfa0a0000fa0a0000
def w821:=0xfa0afa0afa0afa0a
def w822:=0xfaf00000faf00000
def w823:=0xfaf0f0f0faf0f0f0
def w824:=0xfafff000fafff000
def w825:=0xfbf0bb00fbf0bb00
def w826:=0xfc0000fcfc0000fc
def w827:=0xfc00f000fc00f000
def w828:=0xfc00f0f0fc00f0f0
def w829:=0xfccc0000fccc0000
def w830:=0xfcf0fff0fcf0fff0
def w831:=0xfcfc0c0cfcfc0c0c
def w832:=0xfcfcf000fcfcf000
def w833:=0xfcfcff00fcfcff00
def w834:=0xfcfcfffcfcfcfffc
def w835:=0xfcffcc00fcffcc00
def w836:=0xfcffccccfcffcccc
def w837:=0xfcfff000fcfff000
def w838:=0xfcfffc00fcfffc00
def w839:=0xfdf0dd00fdf0dd00
def w840:=0xfeeef000feeef000
def w841:=0xfef0ee00fef0ee00
def w842:=0xff003300ff003300
def w843:=0xff005500ff005500
def w844:=0xff00f000ff00f000
def w845:=0xff03ff00ff03ff00
def w846:=0xff070000ff070000
def w847:=0xff0c0000ff0c0000
def w848:=0xff0c0c0cff0c0c0c
def w849:=0xff0eff0eff0eff0e
def w850:=0xff0fcc0cff0fcc0c
def w851:=0xff0ff000ff0ff000
def w852:=0xff0fff0cff0fff0c
def w853:=0xff0ffff0ff0ffff0
def w854:=0xff110000ff110000
def w855:=0xff220000ff220000
def w856:=0xff30ff00ff30ff00
def w857:=0xff30fff0ff30fff0
def w858:=0xff440000ff440000
def w859:=0xff50fff0ff50fff0
def w860:=0xff700000ff700000
def w861:=0xff707070ff707070
def w862:=0xff888888ff888888
def w863:=0xff8fff00ff8fff00
def w864:=0xffa00000ffa00000
def w865:=0xffaa00aaffaa00aa
def w866:=0xffaa0f0affaa0f0a
def w867:=0xffaacc88ffaacc88
def w868:=0xffc00000ffc00000
def w869:=0xffc0ffc0ffc0ffc0
def w870:=0xffcc00ccffcc00cc
def w871:=0xffcc0f0cffcc0f0c
def w872:=0xffccaa88ffccaa88
def w873:=0xffcf0000ffcf0000
def w874:=0xfff00f00fff00f00
def w875:=0xfff030f0fff030f0
def w876:=0xfff03330fff03330
def w877:=0xfff05550fff05550
def w878:=0xfff0ff50fff0ff50
def w879:=0xffff0f00ffff0f00
def w880:=0xffff0ff0ffff0ff0
def w881:=0xffffaf00ffffaf00
def w882:=0xffffcf00ffffcf00
def w883:=0xfffffa00fffffa00
def w884:=0xfffffc00fffffc00
def w885:=0xffffffff00000000

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w4,w287],[w203,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w43,w4,w3],[w27,w4,w3],[w4,w65,w3],[w4,w3,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [1]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [786]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 3327647950551526958
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32]
def s1_QM : List Nat := [1,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2:=[[w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 13599952493558414524
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,128]
def s2_QM : List Nat := [1,2,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1:=[[w607,w3],[w69,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2:=[[w67,w4,w3],[w44,w4,w3],[w25,w4,w3],[w102,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3:=[[w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x1302]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 7668058320836127338
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64]
def s3_QM : List Nat := [1,4,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_1:=[[w1,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2:=[[w66,w1,w4],[w12,w1,w3],[w1,w104],[w1,w104,w4],[w1,w104,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 2 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 5 = s3_d_2.length := rfl
def s3_d_3:=[[w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 5) (nx := s3_x_2) (decHints s3_P 5 [0x10243]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 9404222468949967490
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,128]
def s4_QM : List Nat := [1,4,8,16,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1:=[[w43,w25],[w27,w102]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2:=[[w43,w1,w4],[w27,w1,w3],[w25,w1,w3],[w102,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [0x1010]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3:=[[w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [786]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2:=[[w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 1880844493789993498
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16]
def s6_QM : List Nat := [1,4,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1:=[[w1,w276],[w753,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2:=[[w12,w1,w3],[w67,w1,w3],[w1,w104,w3],[w1,w65,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3:=[[w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [531]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3182967604875373612
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32]
def s7_QM : List Nat := [1,2,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1:=[[w4,w205],[w105,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2:=[[w27,w4,w3],[w44,w4,w3],[w102,w4,w3],[w4,w65,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [1]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3:=[[w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x1203]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 12154274953883855020
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s8_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3:=[[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 623758066183571624
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,32,128,2048]
def s9_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3:=[[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 252768386025653122
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true),(71777214294589695,4,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,7,8,9],[0,2,3,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,128,256,512]
def s10_QM : List Nat := [1,4,8,16,32,64,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,4,2,3,5,6]]
def s10_d_3:=[[w59,w4,w3,w0],[w663,w4,w3,w0],[w1,w104,w6,w0],[w1,w4,w3,w293],[w1,w4,w3,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 5 = s10_d_3.length := rfl
def s10_d_4:=[[w66,w1,w4,w3,w0],[w12,w1,w4,w3,w0],[w1,w104,w4,w3,w0],[w1,w4,w3,w6,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 5) (nx := s10_x_3) (decHints s10_P 10 [0x2216301540]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 4 = s10_d_4.length := rfl
def s10_d_5:=[[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 4) (nx := s10_x_4) (decHints s10_P 10 [0x5e14352019e0]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 12461087360084258030
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(18374966859414961920,3,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6,7,10,11,13,15],[0,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,1024,2048,8192,32768]
def s11_QM : List Nat := [1,16,256,512,4096,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 12605767705760411376
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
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
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,9,10,11,13,15],[0,1,2,3,8,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,512,1024,2048,8192,32768]
def s12_QM : List Nat := [1,2,4,8,256,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4:=[[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x5e0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 4390513680654941422
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (3689348814741910323,3,[2,0,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[3,2,1],true),(17361641481138401520,4,[0,1,3],false),(3689348814741910323,3,[2,0,3],false)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(0,[(0,1,2)]),(1,[]),(1,[(0,0,1)]),(3,[]),(1,[(2,0,2)]),(1,[(0,0,1),(2,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,7,10,11,12,13],[0,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,1024,2048,4096,8192]
def s13_QM : List Nat := [1,16,256,512,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 8 8 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,4,8,9,5,10,6,7]]
def s13_d_3:=[[w18,w1,w4,w11],[w1,w4,w11,w47],[w1,w4,w176,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 3 [674]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 3 = s13_d_3.length := rfl
def s13_d_4:=[[w18,w1,w4,w3,w0],[w1,w4,w11,w0],[w1,w4,w3,w0,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 3) (nx := s13_x_3) (decHints s13_P 21 [0x1560e24224245903,0x186031]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 3 = s13_d_4.length := rfl
def s13_d_5:=[[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 3) (nx := s13_x_4) (decHints s13_P 18 [0x7871e10e036e0300,0x1e1615]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 10086528223656184826
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[0,2,3],false),(18374966859414961920,3,[2,1,0],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(3,1,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6,7,8,9,11,15],[0,2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,64,128,256,512,2048,32768]
def s14_QM : List Nat := [1,4,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,4,3,5,6]]
def s14_d_3:=[[w18,w1,w11,w3],[w18,w64,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4:=[[w30,w1,w4,w3,w0],[w18,w1,w3,w0],[w1,w4,w11,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 9 [0x323421145]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5:=[[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decHints s14_P 9 [0x322656e19e0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 10371948205204082672
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,6,7,8,9,10,11,15],[0,1,2,3,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,64,128,256,512,1024,2048,32768]
def s15_QM : List Nat := [1,2,4,8,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4:=[[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0xae0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 1941081057943100144
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s6_B s6_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(1,0,1),(0,3,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,32,64,128,512,2048,4096]
def s16_QM : List Nat := [1,2,4,8,256,1024,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,6,3,4,5,7,8,9]]
def s16_d_3:=[[w1,w4,w3,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [6]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
def s16_d_4:=[[w43,w1,w4,w3,w0],[w44,w1,w4,w3,w0],[w102,w1,w4,w3,w0],[w1,w4,w3,w20,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 12 [0x132040220502]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 4 = s16_d_4.length := rfl
def s16_d_5:=[[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 4) (nx := s16_x_4) (decHints s16_P 18 [0x2e03e173980e0200,0x2e12e02]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 10086654701853146882
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (12297829382473034410,6,[2,3,4,1],true) := mkSlice (w := 1) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (1085102592571150095,5,[0,3,4,1],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (71777214294589695,4,[4,0,2,1],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (2459565876494606882,4,[2,3,4],true) := mkSlice (w := 1) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (6148820867675914240,4,[2,1,3],false) := mkSlice (w := 16) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SliceProp true s17_R s17_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SliceProp true s17_R s17_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_17 : SliceProp true s17_R s17_T (14355442858917939,3,[4,0,2],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_18 : SliceProp true s17_R s17_T (18374686483949813760,3,[2,1,0],true) := mkSlice (w := 24) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,6,[2,1,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(3689348814741910323,6,[0,3,4,2],false),(12297829382473034410,6,[2,3,4,1],true),(14757395258967641292,5,[0,2,3,4],false),(1085102592571150095,5,[0,3,4,1],false),(17361641481138401520,5,[0,1,3,4],false),(71777214294589695,4,[4,0,2,1],false),(18374966859414961920,4,[4,2,1,0],true),(1229782938247303441,4,[3,2,4],false),(2459565876494606882,4,[2,3,4],true),(4919131752989213764,4,[2,3,4],false),(11574427654092267680,4,[1,3,4],false),(13889313184910721216,4,[0,3,4],false),(6148820867675914240,4,[2,1,3],false),(3689292520605548544,4,[0,2,3],false),(868082074056920076,3,[0,3,4],false),(14355442858917939,3,[4,0,2],false),(18374686483949813760,3,[2,1,0],true)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_18
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(4,[]),(6,[]),(1,[]),(2,[]),(13,[]),(0,[]),(3,[]),(12,[]),(8,[]),(7,[]),(15,[]),(11,[]),(10,[]),(14,[]),(9,[]),(18,[]),(16,[]),(17,[]),(2,[(3,1,3)]),(3,[(3,1,2)]),(1,[(0,2,3)]),(0,[(2,0,2)]),(3,[(0,1,2)]),(11,[(2,0,1)]),(2,[(0,2,3)]),(1,[(3,2,3)]),(0,[(0,0,2)]),(1,[(3,1,3)]),(12,[(3,0,1)]),(2,[(1,1,3)]),(3,[(1,1,2)]),(14,[(1,0,1)]),(9,[(0,1,2)]),(3,[(2,1,2)]),(11,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,2)]),(10,[(0,0,2)]),(14,[(3,1,2)]),(15,[(1,0,1)]),(11,[(1,0,1)]),(11,[(3,0,2)]),(2,[(3,1,3),(0,2,3)]),(9,[(3,1,2)]),(3,[(3,1,2),(1,4,3)]),(10,[(0,0,1)]),(10,[(2,0,1)]),(3,[(3,1,2),(3,4,0)]),(2,[(1,1,3),(0,2,3)]),(2,[(1,3,1),(0,4,2)]),(15,[(1,0,2)]),(10,[(2,0,2)]),(13,[(3,0,1)]),(12,[(0,0,2)]),(13,[(0,0,2)]),(1,[(0,2,3),(3,1,3)]),(1,[(3,1,3),(1,4,0)]),(3,[(2,1,2),(3,4,0)]),(12,[(3,0,2)]),(0,[(1,0,2),(0,4,3)]),(14,[(3,0,1)]),(3,[(1,1,2),(0,1,2)]),(11,[(1,0,1),(0,3,2)]),(14,[(0,1,2)]),(10,[(2,0,1),(0,0,2)]),(13,[(3,0,2)]),(15,[(2,0,1)]),(3,[(2,1,2),(1,4,3)]),(11,[(3,0,2),(1,3,1)]),(12,[(0,0,1)]),(13,[(0,0,1)]),(15,[(2,0,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,8,10,11,12,13,14,15,17,19,20,21,22,23,24,25,27,31],[0,2,3,4,5,6,7,16,18,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,256,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728,2147483648]
def s17_QM : List Nat := [1,4,8,16,32,64,128,65536,262144,67108864,268435456,536870912,1073741824]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 73 73 8191 18 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,2199291723780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,5,1,2,8,11,3,4,9,6,7,10,16,12,14,13],[17,18,15,19,20,21,26,23,24,25,22,28,30,32,27,29],[31,33,34,35,39,38,36,40,37,41,42,45,43,86,44,50],[241,109,238,277,79,80,46,47,48,74,77,78,87,75,90,117],[230,425,532,591,49,81,82,93,115,138,146,182,229,309,410,1336],[1343,51,76,88,128,134,141,159,162,188,233,243,260,489,730,761],[1256,89,96,97,98,99,100,101,102,104,106,120,126,129,130,140],[142,144,148,152,171,173,183,194,207,240,242,249,269,291,292,505],[774,1270,1277,53,94,103,105,107,108,111,114,116,118,119,121,122],[125,133,135,139,147,150,153,163,168,169,174,186,190,191,198,200],[201,219,225,228,231,237,239,246,257,258,261,263,265,267,268,270],[271,273,393,413,529,544,570,586,672,1846,1851,52,56,58,73,83],[84,91,95,110,112,113,123,136,137,149,154,155,164,166,170,172],[176,177,178,179,185,189,192,199,203,205,206,208,209,210,211,214],[220,223,227,232,235,245,247,248,250,255,256,259,264,272,321,322],[331,350,369,395,531,564,574,641,729,996,1106,1132,54,57,85,92],[124,127,131,132,143,145,151,156,158,160,161]]
def s17_d_3:=[[w41,w98,w1,w10],[w41,w22,w17,w10],[w259,w1,w4,w46],[w408,w20,w0,w2],[w82,w20,w45,w0],[w98,w1,w10,w46],[w323,w1,w10,w0],[w38,w4,w134,w46],[w1,w17,w134,w46],[w22,w17,w10,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 10 = s17_d_3.length := rfl
def s17_d_4:=[[w74,w115,w329,w3,w0],[w49,w7,w32,w1,w6],[w49,w58,w1,w40,w0],[w49,w32,w1,w3,w40],[w49,w1,w4,w40,w26],[w24,w18,w22,w6,w2],[w56,w32,w1,w6,w2],[w7,w41,w27,w1,w10],[w7,w41,w25,w1,w10],[w7,w41,w270,w4,w10],[w7,w41,w38,w4,w10],[w7,w41,w1,w60,w10],[w7,w41,w1,w121,w10],[w7,w41,w1,w4,w10],[w7,w41,w1,w4,w46],[w7,w41,w1,w17,w10],[w7,w41,w1,w340,w10],[w7,w41,w22,w4,w10],[w7,w41,w274,w4,w10],[w7,w259,w1,w4,w10],[w7,w27,w1,w10,w46],[w7,w140,w1,w10,w0],[w7,w165,w1,w10,w0],[w7,w32,w119,w6,w2],[w7,w32,w38,w6,w2],[w7,w32,w1,w132,w2],[w7,w32,w1,w10,w6],[w7,w32,w1,w93,w2],[w7,w32,w22,w6,w2],[w7,w32,w145,w6,w2],[w7,w400,w1,w6,w2],[w7,w25,w1,w10,w46],[w7,w98,w1,w10,w0],[w7,w38,w4,w10,w46],[w7,w1,w60,w10,w46],[w7,w1,w4,w134,w46],[w7,w1,w4,w10,w46],[w7,w1,w4,w213,w46],[w7,w1,w17,w10,w46],[w7,w22,w4,w10,w46],[w53,w41,w1,w4,w10],[w53,w32,w1,w6,w2],[w53,w25,w1,w10,w0],[w53,w1,w4,w10,w46],[w303,w1,w4,w10,w0],[w254,w1,w4,w10,w0],[w101,w84,w6,w0,w2],[w101,w82,w6,w0,w2],[w101,w196,w6,w0,w2],[w222,w25,w6,w0,w2],[w51,w37,w1,w19,w9],[w51,w58,w1,w10,w0],[w51,w32,w119,w3,w2],[w51,w32,w1,w3,w10],[w51,w32,w145,w3,w2],[w51,w1,w4,w10,w26],[w5,w76,w82,w3,w0],[w5,w82,w20,w6,w0],[w5,w62,w71,w0,w2],[w5,w269,w71,w0,w2],[w5,w59,w71,w0,w2],[w86,w1,w105,w3,w0],[w86,w63,w4,w3,w0],[w41,w259,w1,w4,w10],[w259,w1,w4,w10,w0],[w307,w1,w4,w3,w10],[w307,w1,w4,w3,w0],[w307,w1,w4,w3,w2],[w538,w1,w4,w3,w2],[w97,w88,w4,w9,w0],[w188,w88,w4,w3,w0],[w57,w155,w4,w3,w2],[w57,w674,w4,w3,w2],[w57,w1,w13,w3,w2],[w57,w1,w121,w3,w2],[w57,w1,w718,w3,w2],[w191,w156,w13,w0,w2],[w389,w1,w36,w9,w0],[w12,w1,w13,w0,w50],[w12,w1,w4,w8,w137],[w140,w1,w9,w40,w0],[w107,w1,w4,w79,w0],[w107,w22,w4,w0,w2],[w582,w1,w4,w3,w2],[w81,w1,w13,w0,w50],[w81,w1,w450,w0,w2],[w81,w1,w45,w0,w2],[w58,w1,w45,w0,w2],[w94,w1,w71,w0,w2],[w75,w1,w71,w0,w2],[w75,w199,w4,w0,w2],[w75,w22,w4,w0,w2],[w75,w156,w13,w0,w2],[w75,w156,w4,w0,w2],[w393,w277,w4,w0,w2],[w18,w1,w6,w23,w16],[w18,w22,w6,w2,w16],[w32,w1,w3,w45,w2],[w32,w1,w6,w23,w2],[w32,w1,w6,w61,w2],[w32,w22,w17,w3,w2],[w115,w416,w9,w3,w0],[w115,w329,w9,w3,w0],[w398,w1,w9,w0],[w87,w1,w6,w0,w23],[w87,w1,w6,w0,w50],[w166,w1,w448,w3,w2],[w166,w1,w14,w3,w2],[w610,w1,w4,w3,w2],[w55,w22,w17,w3,w2],[w55,w4,w31,w20,w2],[w626,w4,w3,w0,w2],[w69,w1,w45,w0,w2],[w321,w4,w20,w0,w2],[w408,w1,w3,w0,w2],[w267,w20,w6,w0,w2],[w84,w196,w6,w0,w2],[w84,w1,w6,w26,w2],[w410,w1,w6,w0,w2],[w411,w1,w6,w0,w2],[w82,w1,w3,w45,w0],[w25,w20,w45,w0,w2],[w414,w6,w0,w26,w2],[w119,w233,w6,w0,w2],[w119,w171,w3,w0,w2],[w119,w209,w6,w0,w2],[w62,w3,w45,w0,w2],[w62,w6,w0,w23,w2],[w62,w6,w0,w26,w2],[w419,w1,w6,w0,w2],[w420,w1,w6,w0,w2],[w98,w1,w10,w0],[w98,w1,w10,w0,w2],[w323,w1,w6,w0,w2],[w196,w6,w0,w2],[w639,w1,w3,w10,w0],[w169,w20,w6,w0,w2],[w154,w20,w6,w0,w2],[w59,w3,w45,w0,w2],[w421,w3,w45,w0,w2],[w645,w1,w3,w10,w0],[w646,w1,w3,w0,w2],[w664,w4,w3,w0,w2],[w270,w4,w70,w10,w0],[w270,w4,w209,w10,w0],[w38,w4,w134,w10,w0],[w38,w4,w10,w0,w23],[w1,w706,w3,w0,w2],[w1,w436,w462,w3,w0],[w1,w13,w31,w125,w0],[w1,w13,w45,w125,w0],[w1,w13,w71,w0,w50],[w1,w440,w6,w0,w2],[w1,w334,w71,w0,w2],[w1,w19,w9,w45,w0],[w1,w19,w6,w8,w26],[w1,w4,w3,w826,w0],[w1,w4,w3,w134,w46],[w1,w4,w68,w8,w509],[w1,w4,w79,w109,w0],[w1,w4,w91,w15,w46],[w1,w4,w45,w125,w0],[w1,w4,w45,w0,w50],[w1,w4,w45,w26,w2],[w1,w4,w134,w6,w46],[w1,w4,w10,w0,w298],[w1,w4,w6,w8,w137],[w1,w4,w6,w23,w46],[w1,w449,w6,w0,w2],[w1,w90,w6,w0,w23],[w1,w171,w3,w10,w0],[w1,w17,w134,w10,w0],[w1,w17,w212,w0,w2],[w1,w17,w10,w0,w23],[w1,w36,w3,w286,w0],[w1,w36,w3,w109,w0],[w1,w36,w6,w0,w23],[w1,w204,w10,w6,w0],[w1,w742,w3,w0,w2],[w1,w743,w3,w0,w2],[w1,w343,w31,w0,w2],[w1,w343,w54,w0,w2],[w199,w4,w45,w0,w2],[w22,w131,w6,w0,w2],[w22,w4,w45,w0,w2],[w22,w4,w10,w213,w0],[w22,w4,w213,w0,w2],[w22,w4,w109,w0,w2],[w22,w90,w6,w0,w2],[w22,w122,w6,w0,w2],[w22,w17,w40,w0,w2],[w22,w17,w10,w0],[w22,w17,w10,w0,w2],[w22,w36,w6,w0,w2],[w89,w14,w484,w0,w2],[w274,w4,w70,w10,w0],[w274,w340,w3,w10,w0],[w689,w4,w3,w0,w2],[w156,w13,w31,w0,w2],[w156,w13,w54,w0,w2],[w64,w4,w3,w23,w16],[w145,w171,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 10) (nx := s17_x_3) (decHints s17_P 75 [0xf38f140df4b4b08f,0x140dfeded20f140d,0xf4bac4b4bacdbac5,0xfa0fad4addb4c00,0x5b4b9d4bb0f1a0fb,0xdf4b8c20f20ffd2b,0xdfd5b71f8c1cf730,0xfdb4cdb4c5b4c1f,0x12b71f5b5b9d38f0,0x4b4b5a0f120fad41,0x4bedb0f5b4c]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 202 = s17_d_4.length := by decide +kernel
def s17_d_5_0:=[[w512,w57,w1,w4,w3,w2],[w92,w142,w1,w9,w0],[w364,w1,w17,w9,w0],[w74,w260,w1,w4,w3,w0],[w49,w7,w1,w28,w6,w0],[w49,w7,w1,w19,w6,w0],[w49,w7,w1,w4,w40,w0],[w49,w7,w1,w4,w10,w0],[w49,w303,w1,w4,w6,w0],[w49,w41,w1,w4,w3,w0],[w49,w112,w1,w4,w3,w0],[w49,w58,w1,w6,w0],[w49,w32,w1,w3,w6,w0],[w49,w1,w28,w11,w3,w0],[w49,w1,w28,w3,w40,w0],[w49,w1,w19,w3,w40,w0],[w49,w1,w4,w9,w40,w0],[w49,w1,w4,w3,w91,w0],[w49,w1,w4,w3,w40,w292],[w49,w1,w4,w3,w40,w245],[w49,w1,w4,w3,w45,w0],[w49,w1,w4,w6,w0,w23],[w49,w1,w4,w6,w0,w26],[w24,w7,w18,w1,w6,w2],[w24,w7,w1,w4,w10,w0],[w24,w7,w64,w4,w3,w2],[w24,w5,w1,w105,w3,w0],[w24,w5,w63,w4,w3,w0],[w24,w57,w1,w4,w3,w2],[w24,w12,w1,w4,w79,w0],[w24,w12,w22,w4,w0,w2],[w24,w18,w22,w4,w3,w2],[w24,w76,w1,w11,w3,w2],[w24,w34,w1,w17,w3,w2],[w24,w1,w13,w31,w3,w0],[w24,w1,w4,w90,w3,w0],[w24,w1,w4,w36,w3,w35],[w24,w1,w4,w3,w177,w0],[w24,w1,w4,w3,w45,w0],[w24,w1,w4,w79,w6,w0],[w24,w1,w4,w10,w0,w15],[w24,w1,w90,w17,w3,w0],[w24,w1,w36,w3,w6,w0],[w24,w22,w4,w6,w0,w2],[w100,w12,w1,w13,w0,w2],[w100,w81,w1,w13,w0,w2],[w100,w81,w1,w4,w0,w2],[w100,w75,w1,w4,w0,w2],[w100,w1,w13,w71,w0,w2],[w100,w1,w13,w6,w0,w2],[w100,w1,w4,w45,w0,w2],[w515,w225,w1,w4,w3,w0],[w518,w69,w1,w4,w0,w2],[w220,w12,w1,w4,w0,w2],[w220,w166,w1,w4,w3,w2],[w220,w1,w4,w6,w0,w2],[w72,w62,w36,w3,w0,w2],[w72,w1,w36,w9,w3,w0],[w72,w64,w36,w3,w0,w2],[w183,w127,w1,w4,w3,w2],[w183,w59,w4,w3,w0,w2],[w183,w63,w4,w3,w0,w2],[w56,w12,w1,w13,w0,w2],[w56,w81,w1,w13,w0,w2],[w56,w75,w1,w4,w0,w2],[w56,w32,w1,w4,w3,w2],[w56,w55,w1,w4,w3,w2],[w56,w25,w1,w6,w0,w2],[w56,w1,w28,w6,w0,w2],[w56,w1,w13,w71,w0,w2],[w56,w1,w13,w6,w0,w2],[w56,w1,w19,w6,w0,w2],[w56,w1,w4,w149,w0,w2],[w56,w1,w4,w68,w0,w2],[w56,w1,w4,w45,w0,w2],[w56,w1,w4,w77,w0,w2],[w56,w1,w4,w71,w0,w2],[w56,w1,w4,w135,w0,w2],[w7,w96,w1,w4,w10,w0],[w7,w51,w1,w4,w10,w0],[w7,w5,w1,w4,w10,w0],[w7,w41,w1,w4,w3,w10],[w7,w41,w1,w4,w3,w2],[w7,w41,w1,w4,w10],[w7,w41,w1,w4,w10,w6],[w7,w41,w1,w4,w10,w0],[w7,w41,w1,w4,w10,w2],[w7,w41,w1,w4,w6,w2],[w7,w112,w1,w4,w0,w2],[w7,w185,w1,w4,w3,w2],[w7,w30,w155,w4,w3,w2],[w7,w30,w1,w13,w3,w2],[w7,w30,w1,w121,w3,w2],[w7,w21,w32,w1,w4,w2],[w7,w21,w55,w1,w4,w2],[w7,w313,w1,w4,w3,w2],[w7,w27,w32,w1,w3,w2],[w7,w27,w1,w40,w0,w2],[w7,w27,w1,w10,w0],[w7,w27,w1,w10,w0,w2],[w7,w12,w128,w4,w0,w2],[w7,w140,w1,w6,w0,w2],[w7,w107,w1,w4,w0,w2],[w7,w165,w1,w6,w0,w2],[w7,w94,w1,w4,w0,w2],[w7,w75,w1,w4,w0,w2],[w7,w18,w1,w6,w2,w16],[w7,w32,w119,w4,w3,w2],[w7,w32,w38,w4,w3,w2],[w7,w32,w1,w4,w9,w2],[w7,w32,w1,w17,w3,w2],[w7,w32,w1,w3,w6,w2],[w7,w32,w1,w6,w0,w2],[w7,w32,w1,w6,w2],[w7,w32,w22,w4,w3,w2],[w7,w32,w145,w4,w3,w2],[w7,w400,w1,w4,w3,w2],[w7,w87,w1,w6,w0,w2],[w7,w55,w1,w60,w3,w2],[w7,w55,w1,w4,w9,w2],[w7,w55,w1,w17,w3,w2],[w7,w55,w22,w4,w3,w2],[w7,w55,w4,w3,w20,w2],[w7,w625,w1,w4,w3,w2],[w7,w88,w1,w4,w9,w0],[w7,w84,w1,w6,w0,w2],[w7,w82,w1,w6,w0,w2],[w7,w25,w1,w10,w0],[w7,w25,w1,w10,w0,w2],[w7,w62,w6,w0,w2],[w7,w98,w1,w6,w0,w2],[w7,w425,w1,w4,w0,w2],[w7,w38,w28,w6,w0,w2],[w7,w38,w19,w6,w0,w2],[w7,w38,w4,w40,w0,w2],[w7,w38,w4,w77,w0,w2],[w7,w38,w4,w10,w0],[w7,w38,w4,w10,w0,w2],[w7,w38,w4,w135,w0,w2],[w7,w1,w28,w132,w0,w2],[w7,w1,w28,w10,w6,w0],[w7,w1,w28,w93,w0,w2],[w7,w1,w131,w6,w0,w2],[w7,w1,w60,w10,w0],[w7,w1,w60,w10,w0,w2],[w7,w1,w19,w132,w0,w2],[w7,w1,w19,w10,w6,w0],[w7,w1,w19,w93,w0,w2],[w7,w1,w4,w338,w0,w2],[w7,w1,w4,w339,w0,w2],[w7,w1,w4,w455,w0,w2],[w7,w1,w4,w174,w0,w2],[w7,w1,w4,w3,w10,w46],[w7,w1,w4,w352,w0,w2],[w7,w1,w4,w211,w0,w2],[w7,w1,w4,w240,w0,w2],[w7,w1,w4,w91,w10,w0],[w7,w1,w4,w40,w10,w0],[w7,w1,w4,w45,w0,w2],[w7,w1,w4,w134,w10,w0],[w7,w1,w4,w125,w0,w2],[w7,w1,w4,w212,w0,w2],[w7,w1,w4,w10,w213,w0],[w7,w1,w4,w10,w6,w46],[w7,w1,w4,w10,w8,w0],[w7,w1,w4,w10,w0],[w7,w1,w4,w10,w0,w23],[w7,w1,w4,w10,w0,w46],[w7,w1,w4,w10,w0,w2],[w7,w1,w4,w10,w0,w117],[w7,w1,w4,w10,w0,w16],[w7,w1,w4,w10,w46],[w7,w1,w4,w10,w46,w2],[w7,w1,w4,w213,w0,w2],[w7,w1,w4,w109,w0,w2],[w7,w1,w4,w214,w0,w2],[w7,w1,w4,w6,w46,w2],[w7,w1,w4,w179,w0],[w7,w1,w4,w179,w0,w2],[w7,w1,w90,w6,w0,w2],[w7,w1,w122,w6,w0,w2],[w7,w1,w17,w40,w0,w2],[w7,w1,w17,w10,w0],[w7,w1,w17,w10,w0,w2],[w7,w1,w36,w6,w0,w2],[w7,w1,w147,w6,w0,w2],[w7,w1,w175,w6,w0,w2],[w7,w22,w28,w6,w0,w2],[w7,w22,w19,w6,w0,w2],[w7,w22,w4,w40,w0,w2],[w7,w22,w4,w10,w0],[w7,w22,w4,w10,w0,w2],[w7,w64,w4,w3,w2,w16],[w367,w1,w4,w9,w0],[w53,w32,w1,w4,w3,w2],[w53,w55,w1,w4,w3,w2],[w53,w88,w1,w4,w3,w0],[w53,w25,w1,w6,w0,w2],[w53,w1,w146,w6,w0,w2],[w53,w1,w28,w6,w0,w2],[w53,w1,w19,w6,w0,w2],[w53,w1,w4,w149,w0,w2],[w53,w1,w4,w68,w0,w2],[w53,w1,w4,w91,w10,w0],[w53,w1,w4,w242,w0,w2],[w53,w1,w4,w77,w0,w2],[w53,w1,w4,w10,w8,w0],[w53,w1,w4,w10,w0],[w53,w1,w4,w10,w0,w2],[w53,w1,w4,w135,w0,w2],[w522,w1,w4,w77,w0,w2],[w303,w1,w4,w6,w0,w2],[w254,w12,w1,w4,w0,w2],[w254,w1,w4,w6,w0,w2],[w529,w1,w4,w68,w0,w2],[w304,w1,w4,w211,w0,w2],[w530,w1,w4,w68,w0,w2],[w221,w185,w1,w4,w3,w2],[w221,w12,w1,w4,w0,w2],[w221,w1,w4,w6,w0,w2],[w368,w37,w1,w4,w3,w2],[w101,w37,w1,w4,w3,w2],[w101,w84,w4,w3,w0,w2],[w101,w82,w4,w3,w0,w2],[w101,w25,w6,w0,w2],[w101,w196,w4,w3,w0,w2],[w222,w12,w1,w4,w0,w2],[w222,w25,w4,w3,w0,w2],[w222,w1,w4,w6,w0,w2],[w96,w41,w1,w4,w3,w10],[w96,w41,w1,w4,w3,w0],[w96,w41,w1,w4,w3,w2],[w96,w27,w1,w3,w10,w0],[w96,w25,w1,w3,w10,w0],[w96,w1,w13,w3,w10,w0],[w96,w1,w4,w3,w91,w0],[w96,w1,w4,w3,w10,w0],[w96,w1,w4,w3,w10,w46],[w96,w1,w4,w10,w0,w15],[w96,w1,w200,w3,w10,w0],[w255,w37,w1,w4,w3,w2],[w255,w1,w19,w9,w3,w0],[w51,w41,w1,w4,w3,w10],[w51,w41,w1,w4,w3,w2],[w51,w37,w1,w4,w9,w2],[w51,w37,w1,w4,w3,w2],[w51,w58,w1,w6,w0,w2],[w51,w32,w1,w3,w6,w2],[w51,w32,w1,w3,w2],[w51,w1,w28,w3,w10,w0],[w51,w1,w19,w9,w3,w0],[w51,w1,w19,w9,w6,w0],[w51,w1,w19,w9,w0],[w51,w1,w19,w3,w10,w0],[w51,w1,w4,w9,w10,w0],[w51,w1,w4,w3,w10,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 202) (nx := s17_x_4) (decHints s17_P 743 [0x1b59f11b73f1acf4,0x8f150e10e1b1e11b,0x440f1334ed508f10,0x662b425440f541db,0x20fdb1155b5b13e5,0x20f11b71fed1b2b1,0x35fd5151171f5112,0xf8b5fd53532232,0x75fa1f11d1db415f,0x3b4b4f8f95f163f4,0xf4b4b5bdb4009f,0x4b411f5b2cd2b1bd,0xb5b27d90f1ec48af,0xf12f44b5bdb4caf5,0x5bd90df5bbcf5b00,0xb75b0e0df2e0df07,0x9f5b0df771519af5,0xcf2cf1baf9c9c7b8,0x4b14b74b24b2ccf2,0xb99d74bc5f1dcf7b,0x4b17b4b5d4b4d9f2,0x3eaf71947a9d74b1,0x4717b4717b4ce0df,0xf331d131d46d1d17,0x8f81f48f30fc8f4c,0x10f3cf62fb0f68f5,0x1d1db4d8fada0f6d,0x2f95ff0f63f2d10f,0x415b71b4b4bfc3b9,0xadc0f4db1140e15b,0xb94fdb4b740b4db,0x5f19f78f6b4b109f,0x7b4b72f4b4b1d5fe,0x4b8b7a3f1bb2f82f,0xf1ca4fdb4b1c1b6b,0xf9d6b6b82f0e4bc2,0xa3feda2f72fd2f93,0x4fd2fcd4b4bc2f4b,0xf8c3b2b7b69f4b1a,0x8c3b3c2b01f92b01,0xbb4f4b26f14b1c0b,0x1e1db4dbdbcc0dfd,0xbe9fa0fe2fdb4db4,0xb0e15b5b4bd3fdb5,0x1b4f6bdb4c1146f5,0xbec4482f7b4bec4b,0xad0df5b6c1e5b447,0x5b6c48ff2f5bdb44,0x178f1ac15b7b466f,0x55116cdb0e5b1faf,0x556c58fc4f5bdb11,0xdb2fa2f94f5ac92f,0x3b513b3350f54413,0xad0df3d6f32d558c,0xb16cd4f2d34f0df,0x2d388f5e6f1aaf6c,0x14335b15b47d3a6f,0x98f10fc6f66f2d6d,0x3d4f88fc4fe4ff2f,0x50bf10f2dc0fe2f3,0x5b46de3f0e3512f3,0x8bf3f7f6f14335b1,0xb1107f8b6b7601df,0xdf5b10e5b1bfdb5,0x17f81fe4f1db114f,0xf76fa01dfc6f5b6b,0x1df4c4b4b14b8b04,0xb45b4407fc2f4b60,0x45be6f5b5b1bf5b5,0x5b0bf17f30f98f1e,0x5b0e1b661e1b167f,0x4f9f2b92b9f4f74b,0xf74b14bf4f14bd0f,0x17b4a8f371947af4,0xd0f331e5b3717b47,0x17b45b74a8f05f5b,0x9415f7440b40f747,0xbb1f71941d513b71,0xb35f03f25f4b7007,0xe4b14b114b4bd3f4,0xb035f1103f4b25f0,0xf85fe0f45f7045f5,0x50e22b450af2ac43,0xb8f43242d1590f12,0xcf1c1b1b13f8b5cf,0xb1e15cf21b1b55f6,0x1cf1b11551b1d3b3,0xb13f02fb8f1b1d1b,0x26d91f1b5111]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1:=[[w51,w1,w4,w6,w26,w2],[w305,w1,w4,w3,w10,w0],[w5,w41,w1,w4,w3,w10],[w5,w41,w1,w4,w3,w2],[w5,w185,w1,w4,w3,w2],[w5,w43,w197,w3,w0,w2],[w5,w66,w62,w3,w0,w2],[w5,w66,w59,w3,w0,w2],[w5,w37,w1,w13,w3,w2],[w5,w37,w1,w14,w3,w2],[w5,w57,w1,w4,w3,w2],[w5,w313,w1,w4,w3,w2],[w5,w27,w1,w3,w10,w0],[w5,w27,w1,w77,w0,w2],[w5,w27,w1,w71,w0,w2],[w5,w387,w1,w71,w0,w2],[w5,w127,w1,w4,w3,w2],[w5,w12,w1,w4,w0,w23],[w5,w12,w1,w4,w0,w50],[w5,w12,w1,w4,w61,w2],[w5,w12,w1,w4,w26,w2],[w5,w12,w1,w71,w0,w2],[w5,w12,w199,w4,w0,w2],[w5,w12,w22,w4,w0,w2],[w5,w81,w269,w13,w0,w2],[w5,w81,w269,w4,w0,w2],[w5,w81,w1,w14,w0,w2],[w5,w81,w1,w71,w0,w2],[w5,w81,w1,w6,w0,w2],[w5,w81,w156,w13,w0,w2],[w5,w81,w156,w4,w0,w2],[w5,w58,w268,w4,w0,w2],[w5,w58,w1,w14,w0,w2],[w5,w58,w1,w6,w0,w2],[w5,w58,w277,w4,w0,w2],[w5,w18,w1,w68,w0,w2],[w5,w18,w1,w71,w0,w2],[w5,w32,w119,w4,w3,w2],[w5,w32,w1,w3,w6,w2],[w5,w32,w145,w4,w3,w2],[w5,w76,w25,w3,w0,w2],[w5,w317,w1,w3,w0,w2],[w5,w166,w1,w4,w3,w2],[w5,w55,w1,w13,w3,w2],[w5,w55,w1,w14,w3,w2],[w5,w55,w4,w3,w20,w2],[w5,w320,w4,w3,w0,w2],[w5,w629,w1,w14,w0,w2],[w5,w69,w1,w14,w0,w2],[w5,w69,w1,w6,w0,w2],[w5,w69,w4,w20,w0,w2],[w5,w634,w1,w14,w3,w0],[w5,w82,w1,w14,w3,w0],[w5,w82,w1,w3,w6,w0],[w5,w82,w4,w3,w20,w0],[w5,w82,w4,w3,w0,w35],[w5,w25,w1,w3,w10,w0],[w5,w25,w20,w6,w0,w2],[w5,w62,w13,w3,w0,w2],[w5,w62,w14,w3,w0,w2],[w5,w62,w3,w6,w0,w2],[w5,w322,w14,w3,w0,w2],[w5,w269,w13,w3,w0,w2],[w5,w59,w13,w3,w0,w2],[w5,w59,w4,w3,w8,w0],[w5,w59,w14,w3,w0,w2],[w5,w59,w3,w6,w0,w2],[w5,w421,w14,w3,w0,w2],[w5,w422,w1,w3,w0,w2],[w5,w423,w1,w3,w0,w2],[w5,w1,w13,w73,w3,w2],[w5,w1,w13,w3,w150,w0],[w5,w1,w13,w3,w125,w0],[w5,w1,w13,w3,w10,w0],[w5,w1,w13,w125,w71,w0],[w5,w1,w19,w9,w6,w0],[w5,w1,w4,w454,w3,w2],[w5,w1,w4,w3,w352,w0],[w5,w1,w4,w3,w353,w0],[w5,w1,w4,w3,w491,w2],[w5,w1,w4,w3,w125,w0],[w5,w1,w4,w3,w10,w0],[w5,w1,w4,w3,w10,w46],[w5,w1,w4,w3,w109,w0],[w5,w1,w4,w3,w179,w0],[w5,w1,w4,w125,w77,w0],[w5,w1,w4,w125,w71,w0],[w5,w1,w4,w10,w0,w15],[w5,w1,w4,w6,w0,w23],[w5,w1,w4,w6,w0,w50],[w5,w1,w4,w6,w61,w2],[w5,w1,w4,w6,w26,w2],[w5,w1,w14,w73,w3,w2],[w5,w1,w14,w3,w150,w0],[w5,w1,w14,w3,w10,w0],[w5,w1,w14,w3,w179,w0],[w5,w1,w14,w68,w0,w2],[w5,w1,w14,w484,w0,w2],[w5,w1,w14,w77,w0,w2],[w5,w1,w14,w71,w0,w2],[w5,w1,w741,w3,w0,w2],[w5,w1,w343,w3,w0,w2],[w5,w1,w105,w3,w8,w0],[w5,w1,w344,w3,w0,w2],[w5,w1,w748,w3,w0,w2],[w5,w1,w345,w3,w0,w2],[w5,w1,w457,w3,w0,w2],[w5,w199,w4,w6,w0,w2],[w5,w22,w4,w6,w0,w2],[w5,w89,w4,w3,w150,w0],[w5,w690,w14,w3,w0,w2],[w5,w63,w13,w3,w0,w2],[w5,w63,w4,w3,w8,w0],[w5,w63,w14,w3,w0,w2],[w5,w156,w13,w3,w0,w2],[w5,w433,w14,w3,w0,w2],[w5,w64,w13,w3,w0,w2],[w5,w64,w14,w3,w0,w2],[w306,w1,w4,w85,w3,w2],[w306,w63,w4,w3,w0,w2],[w86,w12,w1,w4,w3,w0],[w86,w44,w1,w4,w3,w0],[w86,w1,w89,w4,w3,w0],[w86,w1,w680,w4,w3,w0],[w86,w1,w436,w3,w0],[w86,w1,w13,w3,w0],[w86,w1,w4,w14,w3,w0],[w86,w1,w4,w453,w3,w0],[w86,w1,w4,w65,w3,w0],[w86,w1,w4,w462,w3,w0],[w86,w1,w4,w31,w3,w0],[w86,w1,w4,w3,w54,w0],[w86,w1,w4,w3,w788,w0],[w86,w1,w4,w3,w20,w0],[w86,w1,w4,w3,w6,w0],[w86,w1,w14,w3,w0],[w86,w1,w453,w3,w0],[w41,w27,w1,w3,w10,w0],[w41,w27,w1,w3,w0,w2],[w41,w25,w1,w3,w10,w0],[w41,w270,w4,w3,w10,w0],[w41,w1,w121,w3,w10,w0],[w41,w1,w4,w11,w3,w10],[w41,w1,w4,w70,w10,w0],[w41,w1,w4,w3,w91,w10],[w41,w1,w4,w3,w40,w10],[w41,w1,w4,w3,w10,w8],[w41,w1,w4,w3,w10,w0],[w41,w1,w4,w3,w0,w46],[w41,w1,w4,w209,w10,w0],[w41,w1,w4,w10,w0,w15],[w41,w1,w340,w3,w10,w0],[w41,w274,w4,w3,w10,w0],[w533,w1,w4,w3,w10,w0],[w369,w1,w434,w3,w0,w2],[w534,w1,w4,w0,w2],[w112,w27,w1,w3,w0,w2],[w112,w25,w1,w3,w0,w2],[w112,w1,w13,w3,w0,w2],[w112,w1,w4,w3,w10,w0],[w112,w1,w4,w3,w0,w2],[w112,w1,w4,w77,w0,w2],[w112,w1,w4,w0,w15,w2],[w112,w1,w341,w3,w0,w2],[w535,w1,w4,w3,w0,w2],[w536,w1,w4,w9,w0,w2],[w185,w1,w4,w3,w79,w8],[w370,w426,w4,w3,w0,w2],[w537,w1,w4,w3,w0,w2],[w260,w1,w4,w9,w3,w0],[w539,w1,w4,w3,w0,w2],[w371,w1,w4,w3,w0,w2],[w371,w1,w4,w68,w0,w2],[w43,w166,w4,w3,w0,w2],[w43,w228,w4,w3,w0,w2],[w43,w168,w4,w3,w0,w2],[w43,w197,w3,w8,w0,w2],[w43,w83,w4,w3,w8,w0],[w43,w89,w14,w3,w0,w2],[w43,w275,w4,w3,w0,w2],[w372,w1,w4,w31,w0,w2],[w541,w57,w1,w4,w0,w2],[w373,w432,w4,w3,w0,w2],[w223,w57,w1,w4,w0,w2],[w543,w1,w4,w3,w0,w2],[w544,w1,w4,w11,w0,w2],[w261,w1,w707,w3,w0,w2],[w261,w1,w729,w3,w0,w2],[w262,w1,w13,w3,w0,w2],[w262,w1,w14,w3,w0,w2],[w546,w1,w4,w3,w0,w2],[w66,w94,w1,w3,w0,w2],[w66,w75,w1,w3,w0,w2],[w66,w59,w3,w8,w0,w2],[w309,w1,w13,w3,w0,w2],[w374,w1,w341,w3,w0,w2],[w376,w1,w4,w3,w10,w0],[w376,w1,w4,w3,w0,w2],[w263,w27,w1,w3,w0,w2],[w263,w1,w14,w3,w0,w2],[w549,w1,w4,w3,w0,w2],[w550,w1,w4,w3,w0,w2],[w139,w428,w4,w3,w0,w2],[w30,w57,w38,w4,w0,w2],[w30,w1,w120,w4,w0,w2],[w30,w1,w4,w3,w23,w16],[w30,w22,w17,w0,w2],[w378,w1,w333,w3,w0,w2],[w554,w225,w1,w4,w3,w0],[w37,w386,w1,w4,w3,w2],[w37,w574,w1,w3,w0,w2],[w37,w76,w1,w3,w0,w2],[w37,w1,w19,w9,w6,w0],[w37,w1,w4,w9,w133,w0],[w37,w1,w4,w9,w113,w2],[w37,w1,w4,w3,w10,w0],[w37,w1,w4,w3,w113,w2],[w37,w1,w4,w3,w501,w2],[w37,w1,w4,w3,w61,w2],[w37,w1,w4,w289,w0,w2],[w37,w1,w4,w152,w0,w2],[w37,w1,w14,w3,w0,w2],[w224,w1,w19,w4,w9,w0],[w555,w1,w4,w3,w0,w2],[w380,w198,w4,w3,w0,w2],[w97,w55,w4,w3,w0,w2],[w97,w88,w4,w3,w0,w2],[w97,w52,w4,w9,w0,w2],[w97,w33,w4,w9,w0,w2],[w97,w1,w4,w70,w0,w2],[w97,w1,w4,w160,w0,w2],[w97,w1,w4,w3,w8,w16],[w557,w1,w4,w3,w0,w2],[w310,w1,w4,w9,w0,w2],[w310,w1,w4,w70,w0,w2],[w310,w1,w4,w3,w0,w2],[w188,w25,w4,w3,w0,w2],[w188,w52,w4,w3,w0,w2],[w188,w33,w4,w3,w0,w2],[w162,w87,w1,w3,w0,w2],[w21,w163,w38,w4,w0,w2],[w21,w163,w1,w60,w0,w2],[w21,w75,w1,w4,w0,w2],[w21,w32,w1,w6,w0,w2],[w21,w98,w1,w4,w0,w2],[w21,w38,w60,w0,w2],[w21,w38,w4,w73,w0,w2],[w21,w38,w17,w0,w2],[w21,w1,w120,w4,w0,w2],[w21,w1,w13,w31,w0,w2],[w21,w1,w13,w9,w3,w0],[w21,w1,w13,w54,w0,w2],[w21,w1,w4,w122,w0,w2],[w21,w1,w4,w3,w8,w26],[w21,w1,w4,w45,w0,w2],[w21,w1,w14,w31,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 202) (nx := s17_x_4) (decHints s17_P 423 [0x5b15b4b5b25b291f,0x4b14b2acf0f118f1,0xf1d1f14d7b4b14b1,0x5b019f4b5b0c5f65,0xd1f574b5b8cf5b4b,0xdfc1f5b8cfc1f5b1,0x4b5b029f5be8f5a0,0x7a0dfecf1574b5b,0x39f9d4b7cf554b5b,0x2b4b0df15b23f4b5,0xf99f177b4b1b3f2b,0x3f1c0df7554b1006,0x2af2523f0b933f93,0xb4b7cf233fc3f12b,0x5f28cf2b7bc9f215,0xb1757b3af2104b06,0xb6bed0df7bac1575,0xac3527af16af6b16,0x1356b211f2252523,0xf19af390fae0df35,0xb27f76b2517bce0d,0xdfef0df4b22777b2,0xdf24b2cf0df20df0,0xb5beaf44b5b4bbf0,0xf5b4b024bacd6f44,0x5f4b224b24b57f2b,0x51b0b85a1f0b83b7,0xdf1e51b55dd0df1b,0x2ac0e51b11f1bdd0,0xd0df2a4bad5b12b4,0xf6c2b4a0f512b455,0x6cacb0f8d0df9d0d,0xdf37f2d33cf590f2,0xd24a8f22d355b8d0,0xf22d53522b4a8f22,0x42d590f19d0df410,0x152b14f2d590f1ec,0x37f4ac14f2b62f5b,0x145b15b45af5568f,0x802773717054af4b,0xe4b8b0df307d0df,0x77b237207d0df6b1,0x35215af85b5b751,0xb1b005b5b32174b3,0x5352b8f5b511b5b1,0x91b11b51b3b1b35b,0x9cf201b3053f53f,0x5b0db1b1b2c49f70,0x800771e05b]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2:=[[w21,w22,w17,w0,w2],[w225,w1,w4,w763,w3,w0],[w225,w1,w4,w3,w0,w853],[w559,w1,w4,w3,w0,w2],[w560,w1,w4,w11,w3,w2],[w561,w1,w4,w3,w0,w2],[w562,w1,w4,w3,w0,w2],[w312,w57,w1,w4,w3,w2],[w312,w57,w1,w4,w0,w2],[w312,w1,w4,w3,w0,w2],[w568,w1,w4,w0,w2],[w57,w29,w1,w4,w0,w2],[w57,w654,w1,w4,w0,w2],[w57,w38,w1,w4,w0,w2],[w57,w38,w4,w0,w2],[w57,w33,w1,w4,w0,w2],[w57,w1,w60,w0,w2],[w57,w1,w4,w348,w3,w2],[w57,w1,w4,w348,w0,w2],[w57,w1,w4,w3,w8,w2],[w57,w1,w4,w3,w2,w880],[w57,w1,w4,w3,w2,w16],[w57,w1,w4,w48,w0,w2],[w57,w1,w4,w0,w2],[w57,w1,w17,w0,w2],[w57,w22,w4,w0,w2],[w383,w1,w4,w3,w0,w2],[w383,w1,w4,w0,w2],[w569,w1,w4,w0,w2],[w29,w386,w1,w4,w3,w0],[w29,w576,w1,w3,w0,w2],[w29,w32,w1,w4,w3,w2],[w29,w76,w1,w3,w0,w2],[w29,w55,w1,w4,w3,w2],[w29,w82,w1,w4,w3,w0],[w29,w62,w4,w3,w0,w2],[w29,w651,w1,w3,w0,w2],[w29,w1,w708,w3,w0,w2],[w29,w1,w13,w3,w0,w2],[w29,w1,w157,w3,w0,w2],[w29,w1,w4,w3,w48,w0],[w29,w1,w4,w3,w794,w2],[w29,w1,w4,w3,w804,w2],[w29,w1,w4,w3,w479,w0],[w29,w1,w4,w3,w150,w0],[w29,w1,w4,w3,w356,w0],[w29,w1,w4,w3,w79,w0],[w29,w1,w4,w3,w10,w0],[w29,w1,w4,w3,w0,w215],[w29,w1,w4,w3,w0,w217],[w29,w1,w4,w3,w0,w99],[w29,w1,w4,w3,w0,w50],[w29,w1,w4,w3,w103,w2],[w29,w1,w4,w3,w153,w2],[w29,w1,w4,w148,w0,w2],[w29,w1,w4,w116,w0,w2],[w29,w1,w4,w68,w0,w2],[w29,w1,w4,w178,w0,w2],[w29,w1,w4,w152,w0,w2],[w29,w1,w4,w77,w0,w2],[w29,w1,w14,w3,w0,w2],[w29,w1,w728,w3,w0,w2],[w29,w64,w4,w3,w0,w2],[w163,w22,w4,w0,w2],[w385,w1,w28,w3,w0,w2],[w190,w1,w13,w3,w0,w2],[w190,w1,w14,w3,w0,w2],[w27,w32,w1,w11,w3,w2],[w27,w87,w1,w3,w8,w0],[w27,w403,w36,w3,w0,w2],[w27,w1,w122,w3,w0,w2],[w27,w1,w36,w3,w8,w0],[w27,w1,w3,w91,w10,w0],[w27,w1,w3,w91,w0,w2],[w27,w1,w3,w45,w0,w2],[w27,w1,w3,w492,w0,w2],[w27,w1,w3,w212,w0,w2],[w27,w1,w3,w10,w8,w0],[w27,w1,w3,w10,w0,w46],[w27,w1,w242,w8,w0,w2],[w27,w1,w77,w8,w0,w2],[w27,w1,w6,w0,w23,w2],[w27,w1,w6,w0,w26,w2],[w314,w1,w461,w3,w0,w2],[w314,w1,w3,w6,w0,w2],[w388,w1,w14,w3,w0,w2],[w191,w81,w1,w13,w0,w2],[w191,w1,w13,w3,w0,w2],[w191,w1,w3,w45,w0,w2],[w578,w1,w3,w6,w0,w2],[w389,w1,w36,w3,w0,w2],[w127,w59,w4,w3,w0,w2],[w127,w1,w4,w3,w111,w2],[w127,w1,w4,w3,w35,w2],[w127,w1,w3,w6,w0,w2],[w127,w63,w4,w3,w0,w2],[w579,w1,w4,w3,w0,w2],[w580,w1,w3,w109,w0,w2],[w12,w227,w1,w4,w0,w2],[w12,w642,w4,w3,w0,w2],[w12,w643,w4,w3,w0,w2],[w12,w1,w328,w4,w0,w2],[w12,w1,w4,w9,w0,w99],[w12,w1,w4,w354,w0,w2],[w12,w1,w4,w79,w8,w0],[w12,w1,w4,w357,w0,w2],[w12,w1,w4,w290,w0,w2],[w12,w1,w4,w8,w61,w2],[w12,w1,w4,w8,w26,w2],[w12,w1,w4,w8,w15,w16],[w12,w1,w4,w0,w360,w2],[w12,w1,w4,w0,w23,w16],[w12,w1,w4,w0,w502,w2],[w12,w1,w4,w0,w361,w2],[w12,w1,w4,w0,w362,w2],[w12,w1,w4,w0,w218,w2],[w12,w1,w4,w0,w50,w16],[w12,w1,w4,w0,w298,w2],[w12,w1,w4,w0,w137,w2],[w12,w1,w3,w45,w0,w2],[w12,w1,w3,w109,w0,w2],[w12,w22,w4,w8,w0,w2],[w12,w22,w4,w0,w2,w16],[w12,w327,w4,w8,w0,w2],[w164,w1,w4,w0,w61,w2],[w164,w1,w4,w0,w50,w2],[w140,w1,w9,w6,w0],[w140,w1,w9,w6,w0,w2],[w140,w1,w3,w40,w0,w2],[w140,w1,w3,w10,w0],[w140,w1,w3,w10,w0,w2],[w107,w44,w1,w4,w0,w2],[w107,w641,w4,w3,w0,w2],[w107,w59,w4,w3,w0,w2],[w107,w1,w4,w20,w0,w2],[w107,w1,w4,w0,w15,w2],[w107,w1,w3,w6,w0,w2],[w107,w1,w3,w834,w0,w2],[w107,w63,w4,w3,w0,w2],[w107,w693,w4,w3,w0,w2],[w390,w1,w13,w3,w0,w2],[w581,w1,w4,w3,w0,w2],[w391,w1,w4,w0,w35,w2],[w81,w75,w1,w13,w0,w2],[w81,w75,w1,w4,w0,w2],[w81,w1,w13,w31,w0,w2],[w81,w1,w13,w54,w0,w2],[w81,w1,w4,w54,w0,w2],[w81,w1,w14,w0,w2],[w58,w94,w1,w4,w0,w2],[w58,w393,w1,w4,w0,w2],[w58,w268,w4,w8,w0,w2],[w58,w1,w4,w48,w0,w2],[w58,w1,w4,w0,w61,w2],[w58,w1,w4,w0,w50,w2],[w58,w1,w4,w0,w875,w2],[w58,w1,w14,w0,w2],[w58,w1,w40,w6,w0,w2],[w58,w1,w10,w6,w0],[w58,w1,w10,w6,w0,w2],[w58,w1,w6,w8,w0,w2],[w58,w277,w4,w8,w0,w2],[w192,w640,w4,w8,w0,w2],[w192,w1,w4,w0,w114,w2],[w192,w1,w6,w8,w0,w2],[w192,w694,w4,w8,w0,w2],[w392,w1,w3,w10,w6,w0],[w392,w1,w3,w6,w0,w2],[w165,w1,w9,w6,w0,w2],[w165,w1,w3,w40,w0,w2],[w165,w1,w3,w10,w0],[w165,w1,w3,w10,w0,w2],[w94,w39,w1,w4,w3,w0],[w94,w59,w4,w3,w0,w2],[w94,w1,w13,w3,w0,w2],[w94,w1,w4,w78,w3,w0],[w94,w1,w4,w3,w0,w2],[w94,w1,w4,w3,w0,w299],[w94,w1,w4,w3,w0,w118],[w94,w1,w4,w0,w15,w2],[w94,w1,w3,w6,w0,w2],[w94,w1,w3,w836,w0,w2],[w94,w63,w4,w3,w0,w2],[w583,w1,w4,w3,w0,w2],[w584,w1,w4,w3,w0,w2],[w75,w44,w1,w4,w0,w2],[w75,w59,w4,w3,w0,w2],[w75,w1,w13,w3,w0,w2],[w75,w1,w4,w9,w0,w2],[w75,w1,w4,w3,w0,w2],[w75,w1,w4,w20,w0,w2],[w75,w1,w4,w0,w15,w2],[w75,w1,w14,w3,w0,w2],[w75,w1,w3,w6,w0,w2],[w75,w1,w3,w243,w0,w2],[w75,w63,w4,w3,w0,w2],[w585,w1,w4,w3,w0,w2],[w586,w1,w4,w3,w0,w2],[w18,w98,w1,w3,w0,w2],[w18,w154,w1,w3,w0,w2],[w18,w1,w4,w3,w23,w16],[w18,w1,w4,w3,w218,w2],[w18,w1,w3,w286,w0,w2],[w18,w1,w3,w240,w0,w2],[w18,w1,w3,w45,w0,w2],[w18,w1,w3,w109,w0,w2],[w18,w1,w6,w0,w23,w2],[w18,w1,w6,w0,w26,w2],[w18,w22,w4,w3,w2,w16],[w18,w22,w6,w0,w2],[w32,w119,w3,w6,w0,w2],[w32,w1,w233,w6,w0,w2],[w32,w1,w4,w31,w3,w2],[w32,w1,w4,w3,w23,w2],[w32,w1,w4,w3,w61,w2],[w32,w1,w171,w3,w0,w2],[w32,w1,w17,w3,w0,w2],[w32,w1,w132,w3,w0,w2],[w32,w1,w11,w3,w6,w2],[w32,w1,w9,w6,w0,w2],[w32,w1,w3,w40,w6,w2],[w32,w1,w3,w10,w6,w0],[w32,w1,w3,w93,w0,w2],[w32,w1,w3,w6,w8,w2],[w32,w1,w209,w6,w0,w2],[w32,w1,w6,w0,w15,w2],[w32,w145,w3,w6,w0,w2],[w115,w416,w3,w0,w2],[w115,w62,w3,w0,w2],[w115,w1,w702,w3,w0,w2],[w115,w1,w9,w3,w0],[w115,w64,w3,w0,w2],[w115,w329,w3,w0,w2],[w264,w39,w3,w0,w2],[w264,w1,w9,w0,w2],[w395,w1,w6,w0,w23,w2],[w589,w1,w4,w3,w0,w2],[w76,w82,w3,w0,w2],[w76,w33,w11,w3,w0,w2],[w76,w33,w9,w3,w0,w2],[w76,w1,w11,w3,w2,w16],[w76,w1,w70,w0,w2],[w397,w1,w6,w0,w26,w2],[w593,w1,w4,w3,w0,w2],[w265,w637,w4,w3,w0,w2],[w265,w1,w4,w9,w0,w2],[w265,w698,w4,w3,w0,w2],[w398,w1,w3,w0,w2],[w42,w98,w1,w3,w0,w2],[w42,w1,w3,w483,w0,w2],[w42,w1,w3,w45,w0,w2],[w42,w1,w6,w0,w23,w2],[w42,w1,w6,w0,w26,w2],[w42,w22,w6,w0,w2],[w596,w1,w3,w0,w2],[w143,w62,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 202) (nx := s17_x_4) (decHints s17_P 460 [0x11b1b0e01b1b5b5b,0x7100175b5b1b1b5b,0x5b14b21132e051e0,0x5b11b2b4b74bbd5b,0x4bc0f42b5b1774b7,0xf7b4b7cf0df074b4,0x4d0df17b4b1e8fc1,0x47fa5f212b1b2b17,0x14b2ba1b2b914b29,0x3b33b2c4a4a562ca,0x3af383f53b3b83f3,0x58c1158c1cf62c37,0x5f172beb02c1b5f1,0xb2b1510e2b1cf2bb,0xb2ba51eb2b94f11e,0x62bf8f914b29a3b3,0x570344b914b9a62b,0x5b29f5bd1f5a0df1,0x5b45b2bfc1f757f7,0x5b1717a0df71552e,0x550e5b20f555b15b,0xaf5b705cf1151db1,0x2b2b17eb05055b5d,0x1eb78f11eb2b11eb,0xb7506b70fcf04b29,0x7b907d1f704b2704,0x4c07004b75b70570,0x540dfd5f67f0d76b,0xaf1b2c278c9f7baf,0x6fd5f104f76f46fc,0x3f4b5b4b4be5f5d5,0x5ba01df5b4b4b00d,0x4c0df36f00fe5f1e,0xdf9c55f72f5c0df,0x211df49f493f8b4c,0x41b1b2b4c1b5c0df,0x1b2c18f8b8b92f1b,0xf2b71f1b8b51b9d1,0xb2f1b2b13f5a2f02,0xbec8b36f51bf4f1b,0x6cfd2f211df2b8b8,0x7b6b730df2b4b2cf,0x12b4b9cf5f1e2b4b,0xb5b1f5ffa0df5b1e,0x12b2b4b2b1b11515,0xe2b38ffa0df2b2b1,0xf7111b1b3e11b1b3,0x23f9c2e2b4baa6f3,0x69a3c0df1b1b5b5b,0x22b1cf4b91b3b3ba,0x77577db1159f1b12,0xb4b4bfaf5b004b4b,0x115b5]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3:=[[w143,w1,w700,w3,w0,w2],[w143,w1,w714,w3,w0,w2],[w143,w1,w36,w3,w0,w2],[w143,w1,w9,w3,w0,w2],[w143,w64,w3,w0,w2],[w597,w1,w3,w0,w2],[w399,w1,w6,w0,w2],[w598,w1,w3,w0,w2],[w87,w1,w4,w3,w0,w23],[w87,w1,w4,w3,w0,w50],[w87,w1,w17,w3,w0,w2],[w87,w1,w173,w3,w0,w2],[w87,w1,w3,w124,w0,w2],[w87,w1,w3,w10,w6,w0],[w87,w1,w3,w6,w8,w0],[w87,w1,w6,w0,w15,w2],[w401,w1,w11,w3,w0,w2],[w317,w1,w3,w8,w0,w2],[w599,w1,w4,w3,w0,w2],[w67,w4,w9,w0,w113,w2],[w67,w4,w3,w285,w0,w2],[w67,w4,w3,w0,w500,w2],[w404,w1,w4,w9,w3,w0],[w44,w1,w13,w31,w0,w2],[w44,w1,w13,w54,w0,w2],[w44,w1,w4,w45,w0,w2],[w44,w1,w4,w109,w0,w2],[w167,w1,w4,w73,w0,w2],[w167,w1,w4,w48,w0,w2],[w227,w649,w1,w3,w0,w2],[w227,w1,w4,w6,w0,w2],[w227,w1,w747,w3,w0,w2],[w609,w195,w4,w3,w0,w2],[w405,w1,w4,w54,w0,w2],[w193,w1,w4,w48,w0,w2],[w228,w648,w1,w3,w0,w2],[w228,w1,w456,w3,w0,w2],[w612,w1,w4,w3,w0,w2],[w168,w647,w1,w3,w0,w2],[w168,w1,w13,w3,w0,w2],[w168,w1,w14,w3,w0,w2],[w168,w1,w457,w3,w0,w2],[w613,w1,w4,w3,w0,w2],[w614,w1,w4,w3,w0,w2],[w194,w1,w201,w3,w0,w2],[w194,w1,w14,w3,w0,w2],[w34,w1,w4,w3,w23,w16],[w34,w1,w4,w3,w161,w2],[w34,w1,w17,w9,w0,w2],[w34,w1,w17,w3,w2,w16],[w34,w4,w9,w289,w0,w2],[w34,w4,w3,w285,w0,w2],[w55,w427,w4,w20,w0,w2],[w55,w1,w4,w31,w3,w2],[w55,w1,w4,w3,w23,w2],[w55,w1,w4,w3,w61,w2],[w55,w430,w4,w3,w0,w2],[w55,w4,w11,w3,w20,w2],[w55,w4,w3,w20,w8,w2],[w55,w4,w480,w20,w0,w2],[w318,w1,w4,w11,w0,w2],[w318,w1,w4,w9,w0,w2],[w39,w1,w17,w9,w0,w2],[w620,w195,w4,w3,w0,w2],[w195,w655,w4,w3,w0,w2],[w195,w669,w4,w3,w0,w2],[w195,w4,w9,w3,w0,w2],[w621,w4,w3,w0,w2],[w622,w1,w4,w3,w0,w2],[w623,w1,w4,w3,w0,w2],[w229,w1,w60,w3,w0,w2],[w229,w1,w4,w9,w0,w2],[w229,w1,w17,w3,w0,w2],[w624,w1,w4,w3,w0,w2],[w230,w38,w4,w3,w0,w23],[w230,w1,w4,w3,w0,w23],[w230,w22,w4,w3,w0,w2],[w319,w1,w60,w3,w0,w2],[w319,w1,w17,w3,w0,w2],[w88,w1,w4,w9,w0,w15],[w88,w1,w4,w3,w48,w0],[w88,w1,w4,w3,w0,w23],[w88,w1,w4,w3,w0,w50],[w88,w4,w9,w3,w151,w0],[w88,w4,w9,w3,w20,w0],[w88,w4,w9,w3,w0,w35],[w88,w4,w3,w20,w8,w0],[w320,w4,w3,w8,w0,w2],[w627,w1,w4,w3,w0,w2],[w69,w407,w1,w4,w0,w2],[w69,w321,w1,w4,w0,w2],[w69,w1,w4,w48,w0,w2],[w69,w1,w4,w0,w61,w2],[w69,w1,w4,w0,w860,w2],[w69,w1,w4,w0,w861,w2],[w69,w1,w4,w0,w863,w2],[w69,w1,w4,w0,w50,w2],[w69,w1,w6,w8,w0,w2],[w69,w4,w20,w8,w0,w2],[w630,w1,w4,w3,w0,w2],[w407,w1,w4,w3,w0,w2],[w321,w1,w4,w3,w0,w2],[w632,w1,w4,w3,w0,w2],[w409,w1,w4,w9,w0,w2],[w267,w1,w3,w6,w0,w2],[w267,w4,w3,w20,w0,w2],[w84,w413,w1,w6,w0,w2],[w84,w196,w4,w3,w0,w2],[w84,w1,w4,w3,w61,w2],[w84,w1,w4,w3,w26,w2],[w84,w1,w9,w6,w0,w2],[w84,w20,w6,w0,w2],[w410,w1,w4,w3,w0,w2],[w633,w1,w4,w3,w0,w2],[w635,w1,w4,w3,w0,w2],[w411,w1,w4,w3,w0,w2],[w412,w1,w4,w9,w0,w2],[w82,w1,w4,w3,w48,w0],[w82,w20,w6,w0,w2],[w636,w1,w4,w3,w0,w2],[w25,w1,w36,w9,w3,w0],[w25,w1,w3,w476,w0,w2],[w25,w1,w3,w91,w10,w0],[w25,w1,w3,w45,w0,w2],[w25,w1,w3,w10,w8,w0],[w25,w1,w3,w10,w0,w46],[w25,w1,w6,w0,w23,w2],[w25,w1,w6,w0,w26,w2],[w25,w22,w17,w3,w0,w2],[w25,w4,w31,w20,w0,w2],[w25,w36,w3,w0,w35,w2],[w25,w3,w151,w93,w0,w2],[w25,w20,w6,w8,w0,w2],[w414,w4,w3,w0,w26,w2],[w638,w1,w4,w3,w0,w2],[w415,w22,w17,w3,w0,w2],[w119,w233,w4,w3,w0,w2],[w119,w4,w3,w209,w0,w2],[w417,w89,w14,w3,w0,w2],[w62,w4,w202,w3,w0,w2],[w62,w4,w3,w0,w23,w2],[w62,w4,w3,w0,w26,w2],[w62,w9,w6,w0,w2],[w62,w3,w6,w8,w0,w2],[w322,w3,w6,w8,w0,w2],[w418,w22,w17,w3,w0,w2],[w419,w1,w4,w3,w0,w2],[w420,w1,w4,w3,w0,w2],[w98,w1,w4,w9,w0,w2],[w98,w1,w17,w3,w0,w2],[w98,w1,w6,w0,w2],[w98,w22,w4,w3,w0,w2],[w98,w22,w17,w3,w0,w2],[w98,w4,w3,w0,w35,w2],[w323,w1,w4,w3,w0,w2],[w196,w4,w3,w0,w2],[w169,w1,w14,w3,w0,w2],[w169,w1,w3,w6,w0,w2],[w169,w4,w3,w20,w0,w2],[w169,w4,w3,w0,w35,w2],[w154,w1,w14,w3,w0,w2],[w154,w1,w3,w6,w0,w2],[w154,w4,w3,w20,w0,w2],[w154,w4,w3,w0,w35,w2],[w268,w4,w204,w0,w2],[w59,w4,w172,w3,w0,w2],[w59,w4,w174,w3,w0,w2],[w59,w4,w3,w0,w246,w2],[w59,w4,w3,w0,w294,w2],[w59,w4,w3,w0,w161,w2],[w59,w3,w6,w8,w0,w2],[w644,w1,w4,w3,w0,w2],[w650,w1,w4,w3,w0,w2],[w422,w1,w3,w0,w2],[w423,w1,w3,w0,w2],[w231,w1,w4,w0,w363,w2],[w231,w1,w4,w0,w15,w2],[w231,w1,w6,w0,w2],[w653,w1,w4,w3,w0,w2],[w324,w1,w13,w3,w0,w2],[w324,w1,w14,w3,w0,w2],[w52,w22,w17,w3,w0,w2],[w52,w4,w31,w20,w0,w2],[w108,w1,w4,w3,w0,w50],[w108,w4,w31,w20,w0,w2],[w108,w4,w3,w471,w0,w2],[w108,w4,w54,w20,w0,w2],[w271,w1,w17,w3,w0,w2],[w38,w144,w4,w3,w0,w2],[w38,w4,w122,w3,w0,w2],[w38,w4,w73,w3,w0,w2],[w38,w4,w3,w48,w0,w2],[w38,w4,w6,w0,w23,w2],[w429,w4,w3,w54,w0,w2],[w667,w1,w4,w3,w0,w2],[w668,w1,w4,w3,w0,w2],[w670,w4,w3,w0,w2],[w33,w1,w4,w3,w8,w26],[w33,w22,w17,w3,w0,w2],[w33,w89,w14,w3,w0,w2],[w33,w4,w31,w20,w0,w2],[w33,w4,w3,w177,w0,w2],[w155,w4,w11,w3,w15,w2],[w170,w4,w3,w0,w50],[w1,w677,w4,w3,w0,w2],[w1,w144,w4,w3,w0,w23],[w1,w144,w4,w3,w0,w117],[w1,w144,w17,w3,w0,w2],[w1,w120,w60,w3,w0,w2],[w1,w120,w4,w11,w0,w2],[w1,w120,w4,w9,w0,w2],[w1,w120,w17,w3,w0,w2],[w1,w83,w4,w3,w0,w23],[w1,w83,w17,w3,w0,w2],[w1,w83,w14,w3,w0,w2],[w1,w83,w745,w3,w0,w2],[w1,w273,w13,w3,w0,w2],[w1,w273,w14,w3,w0,w2],[w1,w89,w200,w3,w0,w2],[w1,w89,w14,w3,w0,w2],[w1,w275,w4,w3,w218,w2],[w1,w129,w14,w3,w0,w2],[w1,w129,w456,w3,w0,w2],[w1,w684,w4,w3,w0,w2],[w1,w431,w4,w70,w0,w2],[w1,w95,w448,w3,w0,w2],[w1,w95,w14,w3,w0,w2],[w1,w95,w746,w3,w0,w2],[w1,w328,w4,w6,w0,w2],[w1,w688,w4,w3,w0,w2],[w1,w695,w4,w3,w0,w2],[w1,w699,w4,w3,w0,w2],[w1,w104,w3,w45,w0,w2],[w1,w435,w36,w6,w0,w2],[w1,w332,w13,w3,w0,w2],[w1,w146,w201,w3,w0,w2],[w1,w146,w6,w0,w114,w2],[w1,w28,w17,w9,w0,w2],[w1,w28,w3,w45,w0,w2],[w1,w28,w6,w0,w23,w2],[w1,w28,w6,w0,w61,w2],[w1,w28,w6,w0,w50,w2],[w1,w28,w6,w0,w26,w2],[w1,w333,w463,w3,w0,w2],[w1,w13,w334,w3,w0,w2],[w1,w13,w4,w3,w0,w50],[w1,w13,w279,w3,w0,w2],[w1,w13,w450,w3,w0,w2],[w1,w13,w200,w3,w0,w2],[w1,w13,w11,w3,w15,w2],[w1,w13,w31,w9,w0,w2],[w1,w13,w31,w3,w8,w0],[w1,w13,w31,w3,w0,w2],[w1,w13,w31,w20,w0,w2],[w1,w13,w31,w71,w0,w2],[w1,w13,w467,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 202) (nx := s17_x_4) (decHints s17_P 383 [0x76f5b005b5b2b2b7,0xf0869f011b11c1e1,0x79f5b555b5510879,0xdf8df0df8c32b5b,0x72b7554b23b57bef,0x2277270e2724b2b1,0x33b8e06fbb3f07,0x6f711b53f9cf0e3b,0xf240006f01e71710,0x4ca9f4b5be1f5be1,0xa9f4b4b16f4b116f,0xb1afe1f1e2bd3f4b,0x6f2c2c1e2b25f0e4,0x311b9f2b30df24c2,0xb2b2ce1f2b2b4b4b,0x2c2b2b4b4b03f4b2,0x9fd0f12b4a21133f,0xf12b47c3f1c0df9,0xb9f16f26fe2f2b4d,0x1e1f2b44010404c4,0x4c1cf7023c0df45f,0xb36f4c0df4b2bdb0,0xb2c56f46f227f0b4,0xb15b2e15b56f15b5,0xac0df7300404c5,0x4c8b101ddb50d9f3,0x5b26fac0df6b6b5b,0xfe9fdb6b6bdb4c5b,0xc04c4c40dbdbcc0d,0xf9f30084f5bcd4c4,0xb0df54b4bd3f5b4b,0x2af0b91af901af7b,0x10e03d3d4b4b2af0,0xb112b1fc7029200e,0xb975fc00771e55b5,0x8066f7b4045b0901,0xb4d4d63fb3f801f8,0x2b02b002b00801e1,0x89f85b55b0df102b,0x5b501e10a74b0df8,0x1169f127ecf50aaf,0x375b2e0df5b79f5b,0xf0f017dcf15b3bcf,0xed0df187]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4:=[[w1,w13,w9,w3,w8,w0],[w1,w13,w9,w54,w0,w2],[w1,w13,w3,w470,w0,w2],[w1,w13,w3,w48,w0,w2],[w1,w13,w3,w208,w0,w2],[w1,w13,w3,w54,w0,w2],[w1,w13,w3,w177,w0,w2],[w1,w13,w3,w45,w0,w2],[w1,w13,w3,w493,w0,w2],[w1,w13,w3,w243,w0,w2],[w1,w13,w3,w0,w50],[w1,w13,w54,w20,w0,w2],[w1,w13,w54,w71,w0,w2],[w1,w13,w45,w71,w0,w2],[w1,w13,w71,w243,w0,w2],[w1,w710,w17,w3,w0,w2],[w1,w437,w6,w0,w23,w2],[w1,w438,w6,w0,w61,w2],[w1,w60,w90,w3,w0,w2],[w1,w60,w3,w48,w0,w2],[w1,w60,w6,w0,w23,w2],[w1,w439,w3,w54,w0,w2],[w1,w440,w4,w3,w0,w2],[w1,w713,w3,w0,w2],[w1,w334,w3,w0,w2],[w1,w441,w14,w3,w0,w2],[w1,w441,w3,w0,w2],[w1,w335,w31,w3,w0,w2],[w1,w335,w3,w54,w0,w2],[w1,w157,w31,w3,w0,w2],[w1,w442,w31,w3,w0,w2],[w1,w716,w14,w3,w0,w2],[w1,w443,w6,w0,w50,w2],[w1,w444,w6,w0,w26,w2],[w1,w445,w31,w3,w0,w2],[w1,w19,w4,w3,w8,w26],[w1,w19,w17,w9,w0],[w1,w19,w17,w9,w0,w2],[w1,w19,w9,w40,w6,w0],[w1,w19,w9,w6,w8,w0],[w1,w19,w9,w6,w0,w26],[w1,w19,w9,w0,w249],[w1,w19,w3,w45,w0,w2],[w1,w19,w6,w0,w23,w2],[w1,w19,w6,w0,w61,w2],[w1,w19,w6,w0,w50],[w1,w19,w6,w0,w50,w2],[w1,w19,w6,w0,w26,w2],[w1,w121,w11,w3,w15,w2],[w1,w121,w3,w48,w0],[w1,w4,w721,w3,w0,w2],[w1,w4,w449,w3,w0,w2],[w1,w4,w90,w3,w8,w0],[w1,w4,w90,w3,w0,w23],[w1,w4,w90,w3,w0,w117],[w1,w4,w122,w9,w0,w2],[w1,w4,w451,w3,w0,w2],[w1,w4,w36,w727,w3,w0],[w1,w4,w36,w70,w0],[w1,w4,w36,w3,w0,w23],[w1,w4,w36,w3,w0,w99],[w1,w4,w172,w3,w161,w2],[w1,w4,w85,w3,w161,w2],[w1,w4,w204,w0,w15,w2],[w1,w4,w734,w3,w0,w2],[w1,w4,w735,w3,w0,w2],[w1,w4,w339,w9,w0,w2],[w1,w4,w78,w3,w0,w246],[w1,w4,w174,w0,w15,w2],[w1,w4,w739,w3,w0,w2],[w1,w4,w740,w3,w0,w2],[w1,w4,w744,w3,w0,w2],[w1,w4,w750,w3,w0,w2],[w1,w4,w752,w3,w0,w2],[w1,w4,w754,w3,w0,w2],[w1,w4,w756,w3,w0,w2],[w1,w4,w106,w3,w103,w2],[w1,w4,w106,w152,w0,w2],[w1,w4,w11,w3,w10,w46],[w1,w4,w11,w3,w507,w2],[w1,w4,w11,w3,w137,w2],[w1,w4,w11,w3,w46,w2],[w1,w4,w11,w148,w2,w16],[w1,w4,w31,w282,w0,w2],[w1,w4,w31,w3,w0,w99],[w1,w4,w31,w3,w103,w2],[w1,w4,w31,w3,w153,w2],[w1,w4,w31,w351,w0,w2],[w1,w4,w31,w238,w0,w2],[w1,w4,w31,w116,w0,w2],[w1,w4,w31,w68,w0,w2],[w1,w4,w31,w178,w0,w2],[w1,w4,w31,w488,w0,w2],[w1,w4,w31,w79,w0,w2],[w1,w4,w31,w152,w0,w2],[w1,w4,w31,w77,w0,w2],[w1,w4,w31,w71,w0,w2],[w1,w4,w73,w3,w474,w2],[w1,w4,w73,w3,w103,w2],[w1,w4,w73,w3,w26,w2],[w1,w4,w348,w3,w0,w2],[w1,w4,w282,w3,w0,w2],[w1,w4,w282,w54,w0,w2],[w1,w4,w282,w0,w2],[w1,w4,w349,w54,w0,w2],[w1,w4,w772,w3,w0,w2],[w1,w4,w773,w3,w0,w2],[w1,w4,w778,w3,w0,w2],[w1,w4,w779,w3,w0,w2],[w1,w4,w9,w3,w8,w103],[w1,w4,w9,w3,w0,w499],[w1,w4,w9,w3,w0,w505],[w1,w4,w9,w133,w0,w26],[w1,w4,w9,w45,w0,w2],[w1,w4,w70,w808,w0,w2],[w1,w4,w70,w116,w0,w2],[w1,w4,w70,w10,w0],[w1,w4,w160,w3,w0,w99],[w1,w4,w160,w116,w0,w2],[w1,w4,w3,w783,w0,w2],[w1,w4,w3,w472,w8,w0],[w1,w4,w3,w473,w8,w0],[w1,w4,w3,w787,w0,w2],[w1,w4,w3,w48,w474,w0],[w1,w4,w3,w48,w0,w23],[w1,w4,w3,w48,w0,w215],[w1,w4,w3,w48,w0,w217],[w1,w4,w3,w475,w2,w16],[w1,w4,w3,w797,w0,w2],[w1,w4,w3,w800,w0,w2],[w1,w4,w3,w478,w26,w2],[w1,w4,w3,w210,w26,w2],[w1,w4,w3,w805,w0,w2],[w1,w4,w3,w353,w0,w16],[w1,w4,w3,w807,w0,w2],[w1,w4,w3,w810,w0,w2],[w1,w4,w3,w116,w8,w16],[w1,w4,w3,w811,w0,w2],[w1,w4,w3,w150,w0,w23],[w1,w4,w3,w813,w0,w2],[w1,w4,w3,w482,w0,w2],[w1,w4,w3,w815,w0,w2],[w1,w4,w3,w211,w8,w0],[w1,w4,w3,w816,w0,w2],[w1,w4,w3,w355,w137,w2],[w1,w4,w3,w485,w26,w2],[w1,w4,w3,w818,w0,w2],[w1,w4,w3,w123,w110,w2],[w1,w4,w3,w123,w26,w2],[w1,w4,w3,w819,w0,w2],[w1,w4,w3,w177,w8,w0],[w1,w4,w3,w820,w0,w2],[w1,w4,w3,w356,w0,w300],[w1,w4,w3,w79,w8,w137],[w1,w4,w3,w79,w0,w23],[w1,w4,w3,w290,w8,w0],[w1,w4,w3,w824,w0,w2],[w1,w4,w3,w825,w0,w2],[w1,w4,w3,w91,w45,w0],[w1,w4,w3,w91,w10,w0],[w1,w4,w3,w91,w10,w46],[w1,w4,w3,w91,w0,w46],[w1,w4,w3,w91,w46,w2],[w1,w4,w3,w358,w26,w2],[w1,w4,w3,w828,w0,w2],[w1,w4,w3,w40,w10,w46],[w1,w4,w3,w40,w110,w2],[w1,w4,w3,w40,w245,w2],[w1,w4,w3,w40,w26,w2],[w1,w4,w3,w40,w46,w2],[w1,w4,w3,w490,w0,w2],[w1,w4,w3,w45,w10,w0],[w1,w4,w3,w45,w8,w0],[w1,w4,w3,w45,w0,w2],[w1,w4,w3,w134,w10,w0],[w1,w4,w3,w10,w213,w0],[w1,w4,w3,w10,w109,w0],[w1,w4,w3,w10,w832,w0],[w1,w4,w3,w10,w214,w0],[w1,w4,w3,w10,w833,w0],[w1,w4,w3,w10,w8,w0],[w1,w4,w3,w10,w8,w46],[w1,w4,w3,w10,w292,w0],[w1,w4,w3,w10,w244,w0],[w1,w4,w3,w10,w0,w110],[w1,w4,w3,w10,w0,w245],[w1,w4,w3,w10,w0,w359],[w1,w4,w3,w10,w0,w23],[w1,w4,w3,w10,w0,w26],[w1,w4,w3,w10,w0,w46],[w1,w4,w3,w214,w8,w0],[w1,w4,w3,w179,w0,w16],[w1,w4,w3,w835,w0,w2],[w1,w4,w3,w837,w0,w2],[w1,w4,w3,w838,w0,w2],[w1,w4,w3,w839,w0,w2],[w1,w4,w3,w840,w0,w2],[w1,w4,w3,w841,w0,w2],[w1,w4,w3,w8,w137],[w1,w4,w149,w0,w23,w2],[w1,w4,w149,w0,w26,w2],[w1,w4,w482,w68,w0,w2],[w1,w4,w211,w68,w8,w0],[w1,w4,w240,w0,w15,w2],[w1,w4,w68,w0,w846,w2],[w1,w4,w68,w0,w23,w2],[w1,w4,w68,w0,w26,w2],[w1,w4,w68,w0,w509,w2],[w1,w4,w79,w6,w8,w0],[w1,w4,w357,w6,w0,w2],[w1,w4,w489,w494,w0,w2],[w1,w4,w290,w6,w0,w2],[w1,w4,w20,w45,w0,w2],[w1,w4,w20,w109,w0,w2],[w1,w4,w91,w242,w10,w0],[w1,w4,w91,w10,w0,w15],[w1,w4,w40,w6,w26,w2],[w1,w4,w40,w15,w2,w16],[w1,w4,w490,w77,w0,w2],[w1,w4,w45,w71,w0,w2],[w1,w4,w45,w0,w15,w2],[w1,w4,w134,w10,w6,w0],[w1,w4,w212,w0,w15,w2],[w1,w4,w77,w0,w23,w2],[w1,w4,w77,w0,w26,w2],[w1,w4,w10,w6,w0,w23],[w1,w4,w10,w6,w0,w26],[w1,w4,w10,w8,w0,w114],[w1,w4,w10,w8,w0,w15],[w1,w4,w10,w0,w15,w46],[w1,w4,w10,w0,w15,w16],[w1,w4,w109,w0,w15,w2],[w1,w4,w135,w0,w23,w2],[w1,w4,w135,w0,w26,w2],[w1,w4,w214,w0,w15,w2],[w1,w4,w6,w8,w61,w2],[w1,w4,w6,w8,w26,w2],[w1,w4,w6,w8,w15,w16],[w1,w4,w6,w0,w360,w2],[w1,w4,w6,w0,w23,w2],[w1,w4,w6,w0,w23,w16],[w1,w4,w6,w0,w361,w2],[w1,w4,w6,w0,w362,w2],[w1,w4,w6,w0,w218,w2],[w1,w4,w6,w0,w50,w16],[w1,w4,w6,w0,w298,w2],[w1,w4,w6,w0,w26,w2],[w1,w4,w6,w0,w137,w2],[w1,w90,w17,w9,w0],[w1,w90,w17,w9,w0,w2],[w1,w90,w17,w3,w8,w0],[w1,w90,w17,w3,w0,w23],[w1,w90,w17,w3,w0,w117],[w1,w90,w201,w3,w8,w0],[w1,w122,w17,w3,w0,w2],[w1,w122,w3,w6,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 202) (nx := s17_x_4) (decHints s17_P 291 [0x4d56b5b5057c1f88,0xb6af5c1f17d1f84d,0x15b93f0156bd1f5,0x10e5b176f025b0e7,0x151e11b13b86f15b,0xb1b186f11bb5f61b,0x15b59f190f13b511,0xf793f27af739f11b,0x86f0e14d1cf4d749,0x3f235d020b0b95f1,0x5b55b5b52005b08f,0xbccf0004f0b0b5,0x3883016d23ec2009,0x3ce0df37af5b1538,0x30331e0280e35b5,0xf5b328083b1f80e3,0xd343f85ff1fe0f05,0x550f35b237223536,0x5b325b305f25b30e,0x35b085b05b23535b,0x81b83fb6f0e21b6d,0xf171717178c96f35,0xf52c52cb6f34b396,0xf1fd8f5b8af52cc3,0x59afae0df3170bfd,0x1f40fe3f5a6f340f,0xb0b6df1f15f5b59,0xdfd5f770b86f133,0x18c3b6f7d0b4d754,0xf0821b1b15b1e11b,0x1b1b25bf3]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5:=[[w1,w171,w17,w3,w0,w2],[w1,w171,w3,w6,w0,w2],[w1,w171,w3,w0,w2],[w1,w723,w3,w0,w2],[w1,w724,w3,w0,w2],[w1,w451,w17,w3,w0,w2],[w1,w17,w291,w0,w2],[w1,w17,w6,w0,w23,w2],[w1,w36,w14,w3,w8,w0],[w1,w36,w757,w3,w0,w2],[w1,w36,w9,w6,w0],[w1,w36,w9,w6,w0,w2],[w1,w36,w3,w6,w8,w0],[w1,w36,w68,w0,w2],[w1,w202,w3,w6,w0,w2],[w1,w14,w458,w3,w0,w2],[w1,w14,w459,w3,w0,w2],[w1,w14,w31,w20,w0,w2],[w1,w14,w3,w208,w0,w2],[w1,w14,w3,w177,w0,w2],[w1,w14,w3,w45,w0,w2],[w1,w172,w3,w6,w0,w2],[w1,w730,w3,w6,w0,w2],[w1,w733,w3,w6,w0,w2],[w1,w204,w6,w0,w2],[w1,w338,w6,w0,w2],[w1,w174,w3,w6,w0,w2],[w1,w105,w3,w8,w0,w16],[w1,w344,w3,w8,w0,w2],[w1,w345,w3,w8,w0,w2],[w1,w749,w3,w8,w0,w2],[w1,w147,w9,w6,w0,w2],[w1,w175,w9,w6,w0],[w272,w17,w3,w0,w2],[w675,w17,w3,w0,w2],[w128,w130,w4,w3,w0,w2],[w128,w4,w17,w3,w0,w2],[w128,w17,w3,w0,w2],[w144,w22,w4,w3,w0,w23],[w144,w22,w4,w3,w0,w117],[w144,w22,w17,w3,w0,w2],[w120,w22,w4,w3,w0,w2],[w120,w4,w65,w3,w0,w2],[w120,w4,w3,w20,w0,w2],[w430,w4,w3,w0,w2],[w199,w14,w3,w0,w2],[w22,w28,w17,w3,w0,w2],[w22,w131,w4,w3,w0,w2],[w22,w19,w17,w3,w0,w2],[w22,w4,w90,w3,w0,w2],[w22,w4,w122,w3,w0,w2],[w22,w4,w36,w3,w0,w2],[w22,w4,w6,w8,w0,w2],[w22,w4,w6,w0,w23,w2],[w22,w4,w6,w0,w2,w117],[w22,w4,w6,w0,w2,w16],[w22,w158,w3,w0,w2],[w22,w90,w17,w3,w0,w2],[w22,w17,w6,w0,w2],[w22,w14,w3,w0,w2],[w327,w4,w6,w8,w0,w2],[w691,w4,w36,w3,w0,w2],[w692,w4,w78,w3,w0,w2],[w63,w4,w172,w3,w0,w2],[w63,w4,w174,w3,w0,w2],[w63,w4,w3,w8,w0,w16],[w63,w4,w3,w495,w0,w2],[w63,w4,w3,w0,w246,w2],[w63,w4,w3,w0,w294,w2],[w63,w4,w3,w0,w161,w2],[w64,w4,w202,w3,w0,w2],[w64,w4,w11,w3,w2,w16],[w64,w4,w70,w0,w2],[w64,w4,w3,w0,w110,w2],[w64,w4,w3,w0,w23,w2],[w64,w4,w3,w0,w26,w2],[w696,w4,w3,w0,w110,w2],[w145,w233,w4,w3,w0,w2],[w145,w4,w36,w3,w0,w2],[w697,w4,w3,w0,w26,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 202) (nx := s17_x_4) (decHints s17_P 143 [0xb6b3e1bcd1b1b02f,0xe18c52c6f6bf3f75,0x771b511b1151a5f0,0x70e021787556b1e1,0xa1f1100775daf007,0xb01f8084e1b15110,0xb4b04c1b85b5bdbd,0xb4ba3f804cfaf041,0x4601df04b04f6f05,0x5b4b4b04a01df84b,0x4be5f0bf5b4b5b4b,0x5bf6fa3f804c0e5b,0xf5bf6f4b4b005b4c,0x1e5b1bf17f5b5b07,0x6b275f05b5b4b1b8,0xd4c67f15b]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 : List (List Nat) := ((s17_d_5_0 ++ (s17_d_5_1 ++ s17_d_5_2)) ++ (s17_d_5_3 ++ (s17_d_5_4 ++ s17_d_5_5)))
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append s17_l_5_0 (LevelN_append s17_l_5_1 s17_l_5_2)) (LevelN_append s17_l_5_3 (LevelN_append s17_l_5_4 s17_l_5_5)))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 1360 = s17_d_5.length := by decide +kernel
def s17_d_6_0:=[[w182,w1,w4,w3,w0,w50],[w92,w7,w1,w4,w9,w0],[w92,w37,w1,w4,w9,w3,w0],[w92,w18,w62,w3,w0,w2],[w92,w18,w1,w9,w3,w0],[w92,w18,w64,w3,w0,w2],[w92,w142,w1,w3,w0,w2],[w92,w1,w4,w9,w3,w0,w26],[w92,w1,w4,w9,w0,w15],[w92,w1,w4,w3,w48,w0],[w92,w1,w4,w3,w0,w50],[w92,w1,w17,w3,w0,w2],[w364,w1,w17,w3,w0,w2],[w74,w76,w1,w3,w0,w2],[w74,w1,w19,w3,w6,w0],[w74,w1,w19,w3,w0,w47],[w74,w1,w4,w36,w3,w0],[w74,w1,w4,w206,w3,w0,w2],[w74,w1,w4,w159,w3,w0],[w74,w1,w4,w3,w123,w0,w2],[w74,w1,w4,w3,w40,w0,w2],[w74,w1,w4,w3,w10,w0],[w74,w1,w4,w3,w0,w99],[w74,w1,w4,w3,w0,w136],[w74,w64,w4,w3,w0,w2],[w49,w7,w1,w4,w3,w0],[w49,w7,w1,w4,w6,w0],[w49,w7,w1,w4,w6,w0,w2],[w49,w51,w1,w4,w3,w0],[w49,w5,w1,w4,w3,w6,w0],[w49,w18,w1,w3,w0],[w49,w1,w28,w3,w6,w0],[w49,w1,w28,w3,w0],[w49,w1,w19,w3,w6,w0],[w49,w1,w4,w11,w3,w0],[w49,w1,w4,w9,w6,w0],[w49,w1,w4,w3,w40,w0],[w49,w1,w4,w3,w40,w0,w2],[w49,w1,w4,w3,w10,w0],[w49,w1,w4,w3,w6,w8,w0],[w49,w1,w4,w3,w6,w292,w0],[w49,w1,w4,w3,w6,w0,w245],[w24,w7,w30,w1,w4,w3,w2],[w24,w7,w12,w1,w4,w0,w2],[w24,w7,w18,w1,w4,w3,w2],[w24,w7,w34,w1,w4,w3,w2],[w24,w7,w1,w4,w6,w0,w2],[w24,w5,w12,w1,w4,w3,w0],[w24,w5,w44,w1,w4,w3,w0],[w24,w5,w1,w89,w4,w3,w0],[w24,w5,w1,w13,w3,w0],[w24,w5,w1,w4,w14,w3,w0],[w24,w5,w1,w4,w65,w3,w0],[w24,w5,w1,w4,w31,w3,w0],[w24,w5,w1,w4,w3,w54,w0],[w24,w5,w1,w4,w3,w20,w0],[w24,w5,w1,w4,w3,w6,w0],[w24,w5,w1,w14,w3,w0],[w24,w187,w1,w4,w3,w0,w2],[w24,w97,w1,w4,w3,w0,w2],[w24,w29,w1,w4,w3,w0],[w24,w12,w44,w1,w4,w0,w2],[w24,w12,w59,w4,w3,w0,w2],[w24,w12,w1,w4,w20,w0,w2],[w24,w12,w1,w4,w0,w15,w2],[w24,w12,w1,w3,w6,w0,w2],[w24,w12,w63,w4,w3,w0,w2],[w24,w226,w1,w4,w3,w0,w2],[w24,w18,w1,w4,w3,w35,w2],[w24,w18,w1,w3,w6,w0,w2],[w24,w76,w1,w4,w3,w0,w2],[w24,w76,w1,w3,w0,w2],[w24,w142,w1,w4,w3,w0,w2],[w24,w44,w1,w4,w6,w0,w2],[w24,w232,w1,w4,w3,w0,w2],[w24,w1,w83,w4,w3,w0],[w24,w1,w130,w4,w3,w0,w2],[w24,w1,w4,w17,w3,w0,w2],[w24,w1,w4,w36,w3,w0],[w24,w1,w4,w105,w3,w0,w2],[w24,w1,w4,w205,w3,w0,w2],[w24,w1,w4,w11,w3,w35,w2],[w24,w1,w4,w11,w3,w15,w2],[w24,w1,w4,w236,w3,w0,w2],[w24,w1,w4,w3,w48,w0],[w24,w1,w4,w3,w148,w0,w2],[w24,w1,w4,w3,w116,w0,w2],[w24,w1,w4,w3,w79,w0],[w24,w1,w4,w3,w10,w6,w0],[w24,w1,w4,w3,w10,w0],[w24,w1,w4,w20,w6,w0,w2],[w24,w1,w4,w6,w0,w15,w2],[w24,w1,w17,w3,w0,w2],[w24,w1,w105,w3,w0,w2],[w24,w22,w4,w3,w0,w2],[w24,w63,w4,w3,w0,w2],[w24,w64,w4,w3,w0,w2],[w100,w5,w12,w1,w4,w0,w2],[w100,w5,w1,w4,w6,w0,w2],[w100,w108,w1,w4,w3,w0,w2],[w100,w1,w13,w4,w3,w0,w2],[w100,w1,w13,w3,w0,w2],[w100,w1,w4,w31,w3,w0,w2],[w100,w1,w4,w31,w0,w2],[w250,w1,w89,w4,w3,w0,w2],[w250,w1,w13,w3,w0,w2],[w219,w108,w4,w3,w0,w2],[w219,w1,w4,w14,w3,w0,w2],[w219,w1,w4,w31,w3,w0,w2],[w219,w1,w14,w3,w0,w2],[w517,w1,w4,w3,w0,w2],[w251,w1,w4,w31,w3,w0,w2],[w251,w1,w4,w3,w54,w0,w2],[w251,w89,w4,w3,w0,w2],[w80,w7,w67,w4,w3,w0,w2],[w80,w5,w67,w4,w3,w0,w2],[w80,w37,w1,w4,w3,w0,w2],[w80,w29,w1,w4,w3,w0,w2],[w80,w67,w4,w9,w3,w0,w2],[w80,w34,w4,w9,w3,w0,w2],[w80,w39,w4,w11,w3,w0,w2],[w80,w1,w4,w106,w3,w0,w2],[w80,w1,w4,w31,w3,w0,w2],[w80,w1,w4,w73,w3,w0,w2],[w80,w1,w4,w3,w48,w0,w2],[w80,w83,w4,w3,w0,w2],[w252,w139,w1,w4,w3,w0,w2],[w252,w194,w4,w3,w0,w2],[w252,w1,w4,w106,w3,w0,w2],[w220,w1,w95,w4,w3,w0,w2],[w220,w1,w4,w3,w0,w2],[w253,w1,w4,w31,w3,w0,w2],[w253,w1,w4,w3,w54,w0,w2],[w253,w1,w14,w3,w0,w2],[w72,w29,w1,w4,w3,w0,w2],[w72,w141,w1,w3,w0,w2],[w72,w18,w62,w3,w0,w2],[w72,w18,w1,w36,w3,w0,w2],[w72,w18,w1,w9,w3,w0,w2],[w72,w18,w64,w3,w0,w2],[w72,w142,w1,w3,w0,w2],[w72,w42,w1,w11,w3,w0,w2],[w72,w1,w4,w31,w3,w0,w2],[w72,w1,w4,w3,w48,w0,w2],[w72,w1,w17,w3,w0,w2],[w72,w1,w36,w3,w0,w2],[w72,w1,w14,w3,w0,w2],[w365,w141,w1,w3,w0,w2],[w183,w12,w1,w4,w3,w0,w2],[w183,w1,w4,w78,w3,w0,w2],[w183,w1,w4,w3,w0,w2],[w519,w1,w4,w3,w0,w2],[w302,w1,w4,w11,w3,w0,w2],[w302,w1,w4,w9,w3,w0,w2],[w56,w5,w12,w1,w4,w0,w2],[w56,w5,w1,w4,w6,w0,w2],[w56,w67,w1,w4,w3,w0,w2],[w56,w34,w1,w4,w3,w0,w2],[w56,w39,w1,w4,w3,w0,w2],[w56,w25,w1,w4,w3,w0,w2],[w56,w52,w1,w4,w3,w0,w2],[w56,w108,w1,w4,w3,w0,w2],[w56,w33,w1,w4,w3,w0,w2],[w56,w1,w89,w4,w3,w0,w2],[w56,w1,w28,w4,w3,w0,w2],[w56,w1,w13,w4,w3,w0,w2],[w56,w1,w13,w3,w0,w2],[w56,w1,w19,w4,w3,w0,w2],[w56,w1,w4,w3,w54,w0,w2],[w56,w1,w4,w54,w0,w2],[w56,w1,w4,w6,w0,w2],[w56,w1,w14,w3,w0,w2],[w7,w51,w1,w4,w6,w0,w2],[w7,w5,w30,w1,w4,w3,w2],[w7,w5,w12,w1,w4,w0,w2],[w7,w5,w1,w4,w6,w0,w2],[w7,w257,w1,w4,w0,w2],[w7,w258,w1,w4,w0,w2],[w7,w139,w1,w4,w0,w2],[w7,w30,w57,w1,w4,w0,w2],[w7,w30,w38,w1,w4,w0,w2],[w7,w30,w38,w4,w0,w2],[w7,w30,w33,w1,w4,w0,w2],[w7,w30,w1,w60,w0,w2],[w7,w30,w1,w4,w3,w8,w2],[w7,w30,w1,w4,w3,w2,w16],[w7,w30,w1,w4,w48,w0,w2],[w7,w30,w1,w4,w0,w2],[w7,w30,w1,w17,w0,w2],[w7,w30,w22,w4,w0,w2],[w7,w37,w1,w4,w0,w2],[w7,w97,w1,w4,w0,w2],[w7,w162,w1,w4,w0,w2],[w7,w21,w163,w1,w4,w0,w2],[w7,w21,w25,w1,w4,w0,w2],[w7,w21,w52,w1,w4,w0,w2],[w7,w21,w38,w1,w4,w0,w2],[w7,w21,w38,w4,w0,w2],[w7,w21,w33,w1,w4,w0,w2],[w7,w21,w1,w28,w4,w0,w2],[w7,w21,w1,w60,w4,w0,w2],[w7,w21,w1,w60,w0,w2],[w7,w21,w1,w19,w4,w0,w2],[w7,w21,w1,w4,w73,w0,w2],[w7,w21,w1,w4,w0,w2],[w7,w21,w1,w17,w0,w2],[w7,w21,w22,w4,w0,w2],[w7,w189,w1,w4,w0,w2],[w7,w311,w1,w4,w0,w2],[w7,w381,w1,w4,w0,w2],[w7,w57,w1,w4,w0,w2],[w7,w29,w1,w4,w0,w2],[w7,w163,w1,w4,w0,w2],[w7,w27,w39,w4,w3,w0,w2],[w7,w27,w1,w28,w3,w0,w2],[w7,w27,w1,w19,w3,w0,w2],[w7,w27,w1,w6,w0,w2],[w7,w12,w34,w1,w4,w0,w2],[w7,w12,w39,w1,w4,w0,w2],[w7,w12,w1,w4,w8,w0,w2],[w7,w12,w1,w4,w0,w35,w2],[w7,w12,w1,w4,w0,w2,w118],[w7,w12,w1,w4,w0,w2,w16],[w7,w18,w25,w1,w3,w0,w2],[w7,w18,w1,w4,w3,w2,w16],[w7,w18,w1,w6,w0,w2],[w7,w32,w1,w4,w3,w0,w2],[w7,w32,w1,w4,w3,w2],[w7,w76,w1,w3,w0,w2],[w7,w42,w25,w1,w3,w0,w2],[w7,w42,w1,w6,w0,w2],[w7,w266,w1,w3,w0,w2],[w7,w87,w1,w4,w3,w0,w2],[w7,w67,w38,w4,w3,w0,w2],[w7,w67,w1,w4,w9,w0,w2],[w7,w67,w1,w17,w3,w0,w2],[w7,w601,w1,w17,w3,w0,w2],[w7,w603,w38,w4,w3,w0,w2],[w7,w604,w1,w4,w3,w0,w2],[w7,w34,w38,w4,w3,w0,w2],[w7,w34,w1,w60,w3,w0,w2],[w7,w34,w1,w4,w9,w0,w2],[w7,w34,w1,w4,w3,w2,w16],[w7,w34,w1,w17,w3,w0,w2],[w7,w55,w1,w4,w3,w0,w2],[w7,w55,w1,w4,w3,w2],[w7,w39,w38,w4,w3,w0,w2],[w7,w39,w1,w60,w3,w0,w2],[w7,w39,w1,w4,w11,w0,w2],[w7,w39,w1,w4,w9,w0,w2],[w7,w39,w1,w17,w3,w0,w2],[w7,w229,w1,w4,w3,w0,w2],[w7,w230,w38,w4,w3,w0,w2],[w7,w230,w1,w4,w3,w0,w2],[w7,w319,w1,w4,w3,w0,w2],[w7,w88,w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 1360) (nx := s17_x_5) (decHints s17_P 3297 [0x4aa4488334d1b41b,0x1ba01df1b1bf30df,0x3b3b1b1b3b115b2e,0xb0e1b1e1661b111b,0xf27b5b5b61e12df5,0xb1e10e2b7b2bd23d,0x24b2212b0e27b6b7,0xebebf23df1eb119c,0xb11515b52e15b3e1,0xe2b4b2b033df24b1,0x22b0e24b6b4b1e10,0x3df21b112cf24b21,0x1b0e310e2b1b2b04,0xed1b11b0e272e288,0xb611b5b159b4df11,0x11b0e13b1b1e10e1,0xb0e46b11b1bbed2e,0xb0b116b0e3116b6,0x30df1e1b16616b22,0x81b0e3111b414dfc,0x2b661221b11b1e18,0x21b1e2ba65df2b1b,0x221b881b001b1e10,0x2b1b2b111b121b27,0x1e1021b1e2bb65df,0x1b25221b881b001b,0x21b1b1120f1b10e2,0x1b0ea4422114b11b,0xb3e11b881b11b2b4,0x5eb1511550e11b41,0x11551b1e1513beb1,0x515110c1513b5115,0x150b0b151150e215,0x4b22ba3350e15616,0x2150ea40b0394df0,0x3ca336614151150e,0xd4df0b0ed4df04b1,0xdf06b22b471f60bc,0x4330bfe4df0b03f4,0x5eb150e2112b452e,0x4005df5105df50e3,0xea45b1e356631431,0x553355448841e3b0,0x4336611881550e21,0x5b0e2112b45b0ea4,0xb5b295df0b15b4b1,0x61b60e15b0e14110,0x1b2e41b31b11b41b,0xe31b511b0e2112b4,0x45ba0f0e31b11b11,0x5b1e47d3ad00f1db,0xd31140e35b515b11,0xb0db40c11df39d1f,0xad100f94f5b545d8,0xe1b31b22b41b61b6,0x221e3521b2e21e40,0x5b5231f331e21b44,0x50e20c22c0f221b3,0xb50c2e12b2b50c2b,0x11e2b1e159e21b51,0xb2b12b525511e51e,0xe2558f15112b222,0x1ae521b210ffd121,0x1b2b08f112b7e515,0x2d0e255151508f2b,0x25eb1511225511b1,0xe152b222b2b12b5,0x281f00f1213cf525,0x35b6ab6ab1ab421b,0x1b12d2121431e45b,0x33eb15115431b2e3,0x30e1514330e41435,0x31b362f5b78f3515,0x6c0f662f381f22b4,0x34e432468f4cf30f,0x31e210f1e2510f22,0x22b42239d1e39d2e,0x50b0f4df0b664f63,0xf6630f62f33281f2,0xe3252e22b452e448,0xf4df5205df522352,0xe2650e2322e4324f,0x1b30fad2e3653251,0x30f5b32574fb0f1b,0xf5b325ff4df21b2,0x5205df1b68f21b23,0x21b2c0f1b4cf5b32,0xfc2f35a0df1c5f40,0x1dba3f0fa0dfd11d,0x2f5e2f18ba4f0b8b,0xdff2f3b4cdfb72f9,0x5fbaf38b1db4e11,0xbb2f1c1df82f72f5,0xb85a2f2c1df0b83,0x84e56c1df853c1df,0x57c1df5588c4f858,0x1dfc4fbc1df9c1df,0xfc1df88f8ec1dfcc,0x1df81be4f8c91df6,0x365b3885884e1b0d,0xbf30b1b5b34b22ba,0xbe22df34b1bca30a,0xb01e0b662df0b1b3,0xf0b0b660b0b000b0,0xb12b40ba2df0cc2d,0xda2df03bec2df054,0xfc2df2c7c017b22b,0xf3b2b2df34b12b40,0xdf1c1ec400d2dfd2,0xf2032b401d2dfeb2,0xcc3d2df062c1c2d,0xa264b23b014b22b4,0x3b2b4b7c5b34b22b,0x3df25b12b4c2756d,0x251b72fd0f1b2c61,0x5b14b224b2ba264b,0xb221b0e4b1b26b0b,0x1b1b2b2b1b0ea1b2,0x1b1ba33df5b1b0e1,0xb1bb4f1b1b6b7c88,0x1c22b4261c21b881,0x2b40763df3b7c5b3,0xba06405363df34b1,0xb0ea0b1b044b5bf,0xb0b3b7c3e0b5c0b,0x6102bc65df0b6b66,0xb2bd65df1b018b20,0x6d4f018b2268b221,0x284df0b0b0e20e0b,0x50b0b384df5b0e0b,0xb0b5d0f50c0b6d9c,0xb2264b224b2ba660,0xc0106104b22ba014,0xdf1314df4b4f4bd3,0x4b5b3cac2f03974,0x6b1e0b0e40b04034,0xdf0b0b0e30ba74df,0x31c22b4661e0b4c4,0xb1dca0b0b5b3365b,0xbfc4df336cb4df34,0x4b3b3b4b3b0ea3b0,0xb3b5c3b3b0e33b4b,0x2b488d2f98f3b3bc,0x569f4df2255b3eb2,0x550e2552b2b50e45,0x5db4df5b50e355eb,0xfa8f2c574f5cf4df,0xa15df34b12b48882,0x1ec498f52ce15df3,0xb0be35df035df31c,0xbe65df4c1b2ba8f0,0x1b0e21b1b2b2b1b1,0xe11b0b45df945df,0xff2f1b881b1b001b,0xea2c2b1b881e1bf4,0x2c0e22c4b2b2b2c0,0x2c002c0e12c04b4b,0xb2ca2f2c2c5c2ccb,0xb575df7c1b0ea1b1,0x4b1b1b185df5b1b4,0x1b1b001b0e41b04b,0x2f1ba4f05f1b7c88,0xcc0ea7c2b1b881be,0xb4bcc0e2cc4b2b2b,0xccbcc00cc0e1cc04,0xb0bccb2fcccc5cc,0xe20b0b2b2b0b0ea,0xb0b0e10b0b4b4b0b,0x7c6b5c0e0b195df5,0xdf5061f0e0b92f0b,0x40f1103fb51dfc51,0x45f12a1df3a1df50,0xf7b2b89c04dfb8f3,0xdf78f34df75b004d,0x4b840f45f25f3e34,0xf8164dfd34df87b8,0x5f354df1b0e8e44d,0xea4dfb64df5b15f3,0x80b4dfc94df1e8dd,0x4b8424df7b111b0e,0xb44df8364df587b8,0xf3b80e50e8844df8,0x3b1e8204df88d04d,0x4df764df5b7b5228,0x4df80d8d94df803b,0xb81b0e85b1187b86,0x3307780e2872aa21,0xf4464df5b5850e80,0x564df1e94df00a4d,0xdf9b83b4df1b4df3,0xe13b1e80e40e8d04,0xf4b2ba2b4b2ba2b0,0x72dfab46491b3b80,0x3dfb83df19d53dfa,0xdf09405b4df449c7,0x2b4df6bb90e401a4,0xaa443b3b47c4dfbb,0xb0baa994b4b3b3b,0x44c83df0b3be42df,0xf0b43b0e0b7b0baa,0x396cf8cb044ba24d,0x833807780e28793,0x44df13f91f1b0e80,0xd85be44dff94df15,0x8364df264df82b80,0xdfab161750e85b11,0x2112b5743df25972,0x3df27b520b0e2552,0xb27b9c22112b2b84,0xcb43df23f20b2212,0xc43df223f7cf0c70,0x3df24b33f17313df,0x24b2cf22112b2bd4,0x3df287cf20b2122b,0x70e281b22332b805,0x7101953df11b1b2,0x86b6c4dfbb5b6bb7,0x1b8220110282b82b,0xc52b511b21b271b8,0x7550c552211550c0,0xb82b80b0b533f227,0x25275858221e1282,0x1e2112b5e43df0b5,0xfa1f307254f52e0b,0x98cf8c84df0b5265,0x803307780e2879aa,0x330282e29aa91b0e,0x121b0e281b668220,0x51df5330083c4df0,0xb0d8fa51dfd51dff,0x4a1df54b1df375f5,0x95f5b9cf5b1a1df,0x83df0acf729a702b,0x52b9aa0904b2b9ae,0xf0f729a70cd3df0,0xb44b2b9a514df43f,0x852b9a90a07b2b99,0x324dfc04df3ba85f,0x73f72c74df2b4b4b,0x8144df717b4bb1f0,0xb4b8875f9cf0e8f7,0xf81044df87b7b884,0x8c8f53f1b0e8544d,0x80a5f7270202b4b8,0x4df1a04df463fe0f,0xdf1e80e48ea4dfe5,0xb5b1b0e80b4dffa4,0x51f05b0772e04405,0x5bb1f005b43f41f0,0x675df0d880e5b63f,0xb8164df5b82b2b88,0xb431b85b5b1b0e85,0xdf383f10b8b036b8,0x61df530019f1351,0xdf308b1079fa51df,0x96f38b11a1df55b1,0xb15b44e1df35bb5f,0xbf0df0e30b312e35,0xe35b15b435b14daf,0xf31b147d5d30b310,0xb331331b11b4352d,0xf0e036b170f41b30,0x40752df70f04652d,0xb1b005b5b1b040e0,0xf6b00512df852df1,0x5b5b1010e0952d,0xe52df30c52df1b1b,0xf303f52df03612df,0x1b3003132e0062d,0xe0712df4c0162df1,0x401b100111b01010,0x712df84f040262df,0x1b40045b01b40e0,0x110b2e0562df0b,0x81b0b0b1b1b0b1b3,0x311b8338180ea43,0x381b841b48111b30,0x1b300313380e2184,0x3b7f1932df411b18,0x3cc0df13b0d32df0,0xdf03dfc040fc3b44,0x42dffc0040932,0xb5b1b03b040bbf3d,0xc3b0142df001b1b5,0xd0df113d7a0df1bf,0x5b35b113d4d0df3d,0x10bbf3d0e0b7f05b,0xb001b1b5b5b05101,0xbad0df3010542df3,0x1e31f32df29f1b5,0x630e01103b40e03,0x2df4c0010e00b331,0x1010042dffc0094,0xdf40e01b0e11b01b,0x942df84f03b40882,0xb001b445b01b40e0,0xb2e13b41b0ea4431,0xb3311b661b33511,0x12b41b4431b41b00,0xb33166331b0e2,0xe13b48443811b11b,0xf40032e031663381,0x752df652df00262d,0x52df6b00162df100,0x1b1e0111b01b0309,0xb311001b4e01b,0x2e0882df40300b0b,0x3b94b000b3111b03,0x812b4b24b41b52ba,0x1b7f82df2b4b24b1,0x1e4114b15b5be5f1,0x41a92df5b0e15b5b,0xdb110bf1e6f0e100,0xb1193f49f1139f4,0xdf2c2df0b44054ec,0xd0df00344b0b0eb2,0x6af09b2df04518be,0x108b2df3c2df518b,0x4b7f03df1c0e0df0,0x113df5913df1442b,0xbf43df15b89f17f1,0xe15b5b4ba13df4b5,0xdfdb0e1713df5b0,0x9f1e1d6f18b100ac,0x7123df7b4b1c72f8,0xb1b1b99f301bfb4,0xe4bbb0df1ca9f0b,0xb0b778bb3f75b0df,0xb0dfe1fe13dfe0f0,0xe5f8b30b30b8b1b4,0x1b8b8b06f8b0df8b,0x2114b18229f01f1b,0xb80e182b480ea442,0x1b0e1841b3e11b81,0x2b4b7143df251b81,0x43df4b5b11515b14,0x43df5b0e15b5b4b6,0x18b17d0df100db14,0xb0ea442211511b21,0x11b661b0e11b2b41,0x101011b0e11b41b1,0x153df57353df7b4b,0x7b2ba402b016f308,0xb00db58c3b08c0db,0xb02b00172b4c8b02,0x4b402b0014b2b4c8,0x8b2b2b470db7b2b,0xf83df47b2badc030,0x3df3b093df2b7b4b,0x773dfa73df3b0b97,0x7cdc4b2b4c193df4,0x4c0df0b1b1b7b2b9,0xb1c0df99fbc3f9dc,0x3df85f0b0b26f0e2,0xbfb3c0df33fb1bf7,0x403b07a0dfb9fdbd,0x4b4b0693df07b2ba,0x6783df3b03b62b7b,0x4952b4c4c0793df0,0xe00bf83df193dfdc,0x3b7b2b593df403b0,0xb9593dfa040393df,0xf3b4a0493df3b7b2,0x9b40400693df793d,0xc0dfa93df3b7b2b9,5]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1:=[[w7,w84,w1,w4,w3,w0,w2],[w7,w82,w1,w4,w3,w0,w2],[w7,w25,w1,w4,w9,w0,w2],[w7,w25,w1,w17,w3,w0,w2],[w7,w25,w1,w6,w0,w2],[w7,w25,w22,w4,w3,w0,w2],[w7,w25,w4,w3,w0,w35,w2],[w7,w415,w1,w17,w3,w0,w2],[w7,w62,w4,w3,w0,w2],[w7,w418,w22,w4,w3,w0,w2],[w7,w98,w1,w4,w3,w0,w2],[w7,w52,w1,w60,w3,w0,w2],[w7,w52,w1,w4,w9,w0,w2],[w7,w52,w1,w17,w3,w0,w2],[w7,w52,w22,w4,w3,w0,w2],[w7,w52,w4,w3,w20,w0,w2],[w7,w271,w1,w4,w3,w0,w2],[w7,w38,w28,w4,w3,w0,w2],[w7,w38,w19,w4,w3,w0,w2],[w7,w38,w4,w6,w0,w2],[w7,w33,w1,w60,w3,w0,w2],[w7,w33,w1,w4,w11,w0,w2],[w7,w33,w1,w4,w9,w0,w2],[w7,w33,w1,w17,w3,w0,w2],[w7,w33,w22,w4,w3,w0,w2],[w7,w33,w4,w65,w3,w0,w2],[w7,w33,w4,w3,w20,w0,w2],[w7,w155,w4,w3,w0,w2],[w7,w170,w4,w3,w0,w2],[w7,w1,w144,w4,w3,w0,w2],[w7,w1,w120,w4,w3,w0,w2],[w7,w1,w83,w4,w3,w0,w2],[w7,w1,w278,w4,w3,w0,w2],[w7,w1,w330,w4,w3,w0,w2],[w7,w1,w28,w4,w9,w0,w2],[w7,w1,w28,w17,w3,w0,w2],[w7,w1,w28,w3,w6,w0,w2],[w7,w1,w28,w6,w0,w2],[w7,w1,w13,w3,w0,w2],[w7,w1,w131,w4,w3,w0,w2],[w7,w1,w60,w6,w0,w2],[w7,w1,w157,w3,w0,w2],[w7,w1,w19,w4,w9,w0],[w7,w1,w19,w4,w9,w0,w2],[w7,w1,w19,w17,w3,w0,w2],[w7,w1,w19,w3,w6,w0,w2],[w7,w1,w19,w6,w0,w2],[w7,w1,w121,w3,w0,w2],[w7,w1,w337,w3,w0,w2],[w7,w1,w4,w90,w3,w0,w2],[w7,w1,w4,w122,w3,w0,w2],[w7,w1,w4,w36,w3,w0,w2],[w7,w1,w4,w85,w0,w2],[w7,w1,w4,w173,w0,w2],[w7,w1,w4,w78,w0,w2],[w7,w1,w4,w132,w0,w2],[w7,w1,w4,w147,w3,w0,w2],[w7,w1,w4,w147,w3,w2],[w7,w1,w4,w175,w3,w0,w2],[w7,w1,w4,w206,w3,w0,w2],[w7,w1,w4,w159,w3,w0,w2],[w7,w1,w4,w73,w3,w0,w2],[w7,w1,w4,w73,w0,w2],[w7,w1,w4,w3,w48,w0,w2],[w7,w1,w4,w3,w210,w0,w2],[w7,w1,w4,w3,w150,w0,w2],[w7,w1,w4,w3,w123,w0,w2],[w7,w1,w4,w3,w79,w0,w2],[w7,w1,w4,w3,w40,w0,w2],[w7,w1,w4,w3,w10,w0],[w7,w1,w4,w3,w10,w0,w2],[w7,w1,w4,w3,w181,w2],[w7,w1,w4,w3,w103,w2],[w7,w1,w4,w3,w153,w2],[w7,w1,w4,w469,w0,w2],[w7,w1,w4,w133,w0,w2],[w7,w1,w4,w237,w0,w2],[w7,w1,w4,w238,w0,w2],[w7,w1,w4,w239,w0,w2],[w7,w1,w4,w48,w0,w2],[w7,w1,w4,w54,w0,w2],[w7,w1,w4,w149,w0,w2],[w7,w1,w4,w68,w0,w2],[w7,w1,w4,w40,w6,w0,w2],[w7,w1,w4,w40,w0,w2],[w7,w1,w4,w291,w0,w2],[w7,w1,w4,w124,w0,w2],[w7,w1,w4,w77,w0,w2],[w7,w1,w4,w10,w6,w0],[w7,w1,w4,w10,w6,w0,w2],[w7,w1,w4,w10,w0],[w7,w1,w4,w10,w0,w2],[w7,w1,w4,w93,w0,w2],[w7,w1,w4,w135,w0,w2],[w7,w1,w4,w6,w8,w0,w2],[w7,w1,w4,w6,w0,w23,w2],[w7,w1,w4,w6,w0,w2],[w7,w1,w4,w6,w0,w2,w117],[w7,w1,w4,w6,w0,w2,w16],[w7,w1,w158,w3,w0,w2],[w7,w1,w90,w17,w3,w0,w2],[w7,w1,w17,w6,w0,w2],[w7,w1,w14,w3,w0,w2],[w7,w272,w4,w3,w0,w2],[w7,w128,w4,w3,w0,w2],[w7,w144,w22,w4,w3,w0,w2],[w7,w22,w28,w4,w3,w0,w2],[w7,w22,w19,w4,w3,w0,w2],[w7,w22,w4,w6,w0,w2],[w7,w64,w4,w3,w0,w2],[w520,w1,w4,w3,w0,w2],[w366,w1,w4,w3,w0,w2],[w366,w1,w4,w133,w0,w2],[w521,w1,w4,w3,w0,w2],[w367,w1,w4,w3,w0,w2],[w53,w139,w1,w4,w3,w0,w2],[w53,w139,w1,w4,w0,w2],[w53,w30,w1,w4,w0,w2],[w53,w21,w1,w4,w0,w2],[w53,w12,w1,w4,w8,w0,w2],[w53,w67,w1,w4,w3,w0,w2],[w53,w194,w1,w4,w3,w0,w2],[w53,w34,w1,w4,w3,w0,w2],[w53,w39,w1,w4,w3,w0,w2],[w53,w25,w1,w4,w3,w0,w2],[w53,w198,w1,w4,w3,w0,w2],[w53,w52,w1,w4,w3,w0,w2],[w53,w33,w1,w4,w3,w0,w2],[w53,w1,w146,w4,w3,w0,w2],[w53,w1,w28,w4,w3,w0,w2],[w53,w1,w19,w4,w3,w0,w2],[w53,w1,w4,w6,w8,w0,w2],[w53,w1,w4,w6,w0,w2],[w254,w1,w4,w3,w0,w2],[w523,w1,w4,w3,w0,w2],[w524,w1,w4,w3,w0,w2],[w525,w1,w4,w3,w0,w2],[w526,w1,w4,w3,w0,w2],[w527,w1,w4,w3,w0,w2],[w528,w1,w4,w3,w0,w2],[w304,w1,w4,w3,w0,w2],[w304,w1,w4,w68,w0,w2],[w221,w1,w4,w3,w79,w0,w2],[w221,w1,w4,w3,w0,w2],[w368,w1,w4,w9,w3,w0,w2],[w531,w1,w4,w3,w0,w2],[w101,w12,w1,w4,w0,w2],[w101,w25,w4,w3,w0,w2],[w101,w52,w4,w3,w0,w2],[w101,w33,w4,w3,w0,w2],[w101,w1,w4,w11,w3,w0,w2],[w101,w1,w4,w9,w3,w0,w2],[w101,w1,w4,w6,w0,w2],[w222,w1,w4,w3,w0,w2],[w96,w1,w4,w3,w10,w6,w0],[w96,w1,w4,w3,w10,w0],[w96,w1,w4,w3,w10,w0,w2],[w96,w1,w4,w3,w6,w0,w2],[w96,w1,w4,w3,w0,w2],[w255,w1,w4,w9,w3,w0,w2],[w255,w1,w4,w3,w0,w2],[w532,w1,w4,w3,w0,w2],[w51,w21,w1,w4,w0,w2],[w51,w18,w1,w3,w0,w2],[w51,w42,w1,w3,w0,w2],[w51,w1,w28,w3,w6,w0,w2],[w51,w1,w28,w3,w0,w2],[w51,w1,w19,w3,w6,w0,w2],[w51,w1,w19,w3,w0,w2],[w51,w1,w4,w11,w3,w0,w2],[w51,w1,w4,w9,w3,w0,w2],[w51,w1,w4,w9,w6,w0,w2],[w51,w1,w4,w9,w0,w2],[w51,w1,w4,w3,w40,w0,w2],[w51,w1,w4,w3,w10,w0],[w51,w1,w4,w3,w10,w0,w2],[w51,w1,w4,w3,w0,w2],[w51,w1,w17,w3,w0,w2],[w305,w1,w4,w3,w6,w0,w2],[w305,w1,w4,w3,w0,w2],[w5,w86,w1,w4,w3,w0],[w5,w257,w1,w4,w3,w0,w2],[w5,w258,w1,w4,w3,w0,w2],[w5,w43,w67,w4,w3,w0,w2],[w5,w43,w44,w4,w3,w0,w2],[w5,w43,w34,w4,w3,w0,w2],[w5,w43,w1,w13,w3,w0,w2],[w5,w43,w1,w4,w3,w8,w0],[w5,w43,w1,w14,w3,w0,w2],[w5,w43,w89,w4,w3,w0,w2],[w5,w372,w1,w4,w3,w0,w2],[w5,w262,w1,w4,w3,w0,w2],[w5,w66,w27,w1,w3,w0,w2],[w5,w66,w12,w1,w3,w0,w2],[w5,w66,w18,w1,w3,w0,w2],[w5,w66,w1,w14,w3,w0,w2],[w5,w309,w1,w4,w3,w0,w2],[w5,w309,w1,w14,w3,w0,w2],[w5,w377,w1,w4,w3,w0,w2],[w5,w187,w1,w4,w3,w0,w2],[w5,w139,w1,w4,w3,w0,w2],[w5,w30,w1,w13,w3,w0,w2],[w5,w30,w1,w4,w11,w3,w2],[w5,w30,w1,w4,w3,w0,w2],[w5,w30,w1,w14,w3,w0,w2],[w5,w37,w1,w4,w9,w3,w2],[w5,w37,w1,w4,w3,w0,w2],[w5,w37,w1,w4,w3,w2],[w5,w97,w1,w4,w3,w0,w2],[w5,w162,w1,w4,w3,w0,w2],[w5,w21,w12,w1,w4,w0,w2],[w5,w21,w1,w13,w3,w0,w2],[w5,w21,w1,w4,w31,w0,w2],[w5,w21,w1,w4,w73,w3,w2],[w5,w21,w1,w4,w9,w3,w0],[w5,w21,w1,w4,w3,w8,w0],[w5,w21,w1,w4,w3,w61,w2],[w5,w21,w1,w4,w54,w0,w2],[w5,w21,w1,w4,w6,w0,w2],[w5,w21,w1,w14,w3,w0,w2],[w5,w29,w1,w4,w3,w0,w2],[w5,w190,w1,w4,w3,w0,w2],[w5,w571,w1,w14,w3,w0,w2],[w5,w27,w18,w1,w3,w0,w2],[w5,w27,w1,w28,w3,w0,w2],[w5,w27,w1,w13,w3,w0,w2],[w5,w27,w1,w4,w3,w8,w0],[w5,w27,w1,w14,w3,w0,w2],[w5,w27,w1,w3,w6,w0,w2],[w5,w573,w1,w4,w3,w0,w2],[w5,w387,w1,w13,w3,w0,w2],[w5,w388,w1,w4,w3,w0,w2],[w5,w315,w1,w4,w3,w0,w2],[w5,w191,w1,w4,w3,w0,w2],[w5,w191,w1,w14,w3,w0,w2],[w5,w316,w1,w4,w3,w0,w2],[w5,w12,w44,w1,w4,w0,w2],[w5,w12,w59,w4,w3,w0,w2],[w5,w12,w1,w13,w3,w0,w2],[w5,w12,w1,w4,w9,w0,w2],[w5,w12,w1,w4,w3,w8,w0],[w5,w12,w1,w4,w3,w0,w2],[w5,w12,w1,w4,w20,w0,w2],[w5,w12,w1,w4,w0,w15,w2],[w5,w12,w1,w14,w3,w0,w2],[w5,w12,w1,w3,w6,w0,w2],[w5,w12,w63,w4,w3,w0,w2],[w5,w164,w1,w4,w3,w0,w2],[w5,w390,w1,w4,w3,w0,w2],[w5,w81,w1,w13,w3,w0,w2],[w5,w81,w1,w13,w0,w2],[w5,w81,w1,w4,w3,w0,w2],[w5,w81,w1,w4,w0,w2],[w5,w58,w1,w4,w3,w0,w2],[w5,w58,w1,w4,w0,w2],[w5,w75,w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 1360) (nx := s17_x_5) (decHints s17_P 3840 [0x5036f30172b94b1c,0x9f3072b94b9b3df0,0x86f58c3b0dd3dfc,0x3df2b0ed3df01ddb,0x3df8bd9f40172b9c,0x1146bdb1e48b8bfd,0xf8b48b117c3df43f,0x446bdb411c9f8b36,0xb00e3df04446f56f,0xe3df4044b9c3df94,0xdf011cd4114b2b92,0x17b2b0d3df2b0ed3,0x95b4bebffb5b9db0,0xe10b7b15b0e2119,0x115b15d3df3b3b5b,0x15b0e10b11ac0df,0xbad3df7b4b00e3df,0xd3dffb0e3df74044,0x40dfd9f03006b8be,0x1b0b8c3b42b7b4b6,0x2bef3df4c0b5c0df,0xb2b444bef3df944b,0x444b404df3ba43c4,0xf00af7b2b740df4b,0xb2b7b0604df04be9,0x5bf9f5b0df803af7,0x405b07b7b0e0440,0x5be9f005bdb904df,0xf2af5b5bd3f5bf9f,0xb7b0914df05b5b1a,0x60a14df26f82b7b4,0xb668c3b0b14df0b8,0x4df2b0c14df0b9f1,0x75df01c0df852bf0,0xc3f84bf04df9fb02,0x75df7ba52b9375df,0x1b93c0df3c4b2b94,0x1b5991b1b575dffb,0xe1b0b0b551b0e2b,0x1b0bdbdbfb1b1b66,0xe4b1b91b1b0bc5f,0xb771b0e2b1b7991b,0xbfb1b1b660e1b6b1,0xe1b730df3e1b8b8,0x814df90fb0504dfa,0xfb80614df714df4b,0x4dfc14df9fb275df,0xb03bafb30a14df91,0x3b4be14dfb04df03,0x172b42bafbd14df,0x6c3072b2b0502ba3,0xaf0ae0df0b634df1,0xb011712b775df1b4,0xb12f1b106b12b4b8,0xf116b6b0e1e9f0e4,0x59f8bdb8b834dfb1,0x88fd5d0df16f8b11,0x818b177b7b884b4b,0xb8b1b850e86b8778,0x875df1b1b819f888,0xb007d0df0315212b,0x105b0107b7b004b4,0x8b005b8bd54df050,0x9d0df5b5b6b5b8b1,0x480ea445b5b8d0df,0x80e48778818b177b,0x3b41b0e488b41b85,0xe5b1d5b6c3b5b5b,0xb1d11665b1d64df1,0xd1d137d5b1d1b1b5,0xb5b5b1b1b15b5b11,0x5d66e64df0084df3,0x975df1b5af01f1b0,0xf80178b0745df02b,0x7845df2b4b5b8bb3,0xf6f1b5b18b0df06b,0x78bdf0df7f9f0e4b,0xb474df63f116b6b7,0xf99f0e8bf5f8bdb8,0x4b1b3b00f66f1106,0x5df8b1b73b3b1b0e,0xe1b0b0b771b1bb4,0x8b1b8b8bcd1b1b66,0x41b1b0b5a0df1b0b,0xdf8b1b73b41b0ea4,0x1b0e41b771b1bd45,0xf41b0e41b8b41b66,0x8b0b54df22ba75d,0xf0df0e74dff74df7,0x4dfb75df5b8b803c,0xdf0df078b745df60,0x522bc75df5b8b303,0xf1484df5f54df050,0x110112e05b8b03d6,0xb15b5b69f0b00113,0x16b10b3341335b15,0xb0b113114e016b00,0x1335b15b15b5b000,0xb1ad0df14d0df334,0xbe6f14b294b0010,0xb115b0e21995b5b9,0xb05294b15b332e10,0x14b22ba5b0bf4b03,0xf87b0494df0522ba,0x336b1704df45bd5,0x31e1442e31e1b0e3,0xdf1804df41b0b003,0xdfbbda4df0bb0c54,0x337b19400e305c4,0xbdc4df03b07b1943,0x334b13ca303d4df3,0xe4df03b04b13ba30,0xb4d1f8303e4df3b0,0x45b2e40e30336b22,0xb35beb15b0e2112b,0x14337f4df58f4df5,0x5b35b35b13314334,0x50522b4f8f76f2e3,0xb330405df555b6b0,0x221988909f835b35,0x111b1b1122332188,0x988911b133811b18,0x8393393c0e82b2b8,0xb81b1b8338dbdb1b,0x73376b87887884b4,0x1b1b83388b8b1b83,0xe31b1b1e1991b49,0xb2e40030b1341b66,0xe31b771b1e173b41,0xb11b11b001b661b0,0xe13b41b2e4030330,0x1b661b0e30b511b2,0xb1b000e30b0e1344,0x3b0e3881e1998491,0x431b001341b48118,0x1b80e387781781e,0x33e1b31b0011b180,0x3001b6b11441b1b3,0x80e388181e40b0b3,0x7db0ea431b00131b,0x5dfacf0e36b778b1,0x932e0df30b001401,0xb778b1e1799fb1e4,0x615df55f0f0e36,0x6b437af30b18b18b,0x1df9d50f33108b33,0xb2e36bef0dfd3f60,0xcf0b3311004439f6,0x3030e0f45df10e0f,0xb5b6b5b6b1e05b6b,0xb0016b14e05b6b30,0xaf2e416b30b16b10,0xe30b778b1e177b40,0x4414825df5573f0,0xb1e43f1f0e30b110,0xb625df5beb15b115,0x31166f4334140e35,0xdfce0df3ad15d0df,0x6b054383f350fd90,0x4f166f08ba25df5b,0xb407f45b3ad3ecf0,0xdf5b1eaf15b1afd,0xb0e38af5b9af5b8d,0x4db4db493f1146fd,0xd11d11d11d4db4db,0xbcf4f0dfe3f11f11,0xffaf2af1bfccfdcf,0xf3f5b336bc6f9d0d,0xdb4db49f56fb6f5b,0x1faaf0b11d11d004,0x5f82f02fa6f330bc,0xf114af001db14e0b,0xe4317d5d110b115a,0xf0e36b778b173af1,0x1e30b0014135dfa5,0x35df5d75df337d5d,0xfe75dfa6f30b18be,0xb0d54df055df904d,0x772e0440b6f36b18,0xb18b001441f03030,0x75df337d5d330b18,0xf3c6ff3f18b41f5f,0xb89f30935df5085d,0xdf1b2b3caf02f18,0x12b2b1b1b185df44,0x61b0e10b511b0e21,0x5df11b0e10b111b6,0x4df8b0745df02b28,0xf801445df545dfb5,0x85dfdb05bcf0dfb3,0x10f45df10710e03,0xdf18b001db055df,0xeaffaf11ef0df1cf,0xb2b88485df0d8811,0xe18064df180e2112,0x811b0e18111b8580,0xb1b73b41b0ea441b,0xe41b771b2ba65df2,0xb0e41b8b41b661b0,0xf1b53b41b0ea0e41,0xb551b1be65dfd65d,0xba3f41b661b0e40,0xffb0275df041b0e4,0x75df4b175df504d,0xdf84f2bc3f8f65df,0x5df02b12f044b775,0xf8044b975df4b0b7,0xf5b00405bf6fbb0d,0xf040404b4b00385d,0x2f0044e75df0f75d,0xf44601df5bf6f5b1,0x2b45b0ea1e407f1b,0xb0e10b4b15b0e211,0xe1414395df5b61f5,0x992f17f15b0e10b2,0x3303307227980e04,0xa49331341b440660,0x1e30780e0179980e,0xe18134406603308,0x41b2e431b0e3811b,0xb0e31b771b1e173b,0x1b1e11b13441b661,0xe01b9331b1e31b1,0x63360330722791b,0xea1b9dbdb1b1b066,0xb071b0e01b7991b0,0xb0220633601b0e31,0xa01df1b5b3e1b8b8,0x6b19bf4362df1b1b,0xb331e1b462df0b1b,0x562df0b01b1e0b5,0xb01b0b000b5b031e,0x303001103b3b0e0a,0x2df0b000b0b5b5b0,0xf729a702b00b034c,0x3df3ba293df0211d,0x4b2b9aa0dc04b57,0x3e3df052b9aa03b,0xb447f0311df729a7,0x904014f37f7b2b9c,0xa904014f1b4b2b9a,0xdf17b4b37f1b52b9,0xb4b57f27f08d7434,0x2bf0611df7270102,0xa11df67270102b4b,0x585df5b67f27f1b0,0x711df0b0b5b57f35,0x1f0035b0772e0440,0x67f5b2bf005b47f4,0x1df911df5b0b0b5b,0x991b0ea1b95b5b81,0xe31b0771b0e21b7,0xe11df0330600600b,0x9881b1b0b0bd11df,0x220e082210980e04,0x81341b111b668330,0x80e2809aa93314b1,0xa9580e50e80220e0,0x330220e080e2109a,0xaa40583533135008,0x303307780e017008,0x8aa8031b331b6683,0xe803307780e28700,0x217008aa403b83b0,0x3b0083303307780e,0x7980e0493b833b33,0x6833081e30780e01,0xe3811b1813441b6,0xb1e1799fb1e4931b,0xf55f11df0e36b778,0x6b18b18b1344515d,0x34b13ba3021df0e3,0x9221df8cb0b6a4df,0x807780e287980e08,0x24f34f1b0e8080e3,0x521df830093b0088,0x7780e217980e049,0x38131b00833081e3,0x77db0e04b1131b0e,0xe133117b2df24f33,0xa21df4bdb4b44db1,0xe14b2214b4bebf4b,0xf4b721df1e4b11a1,0x14b11921df11821d,0x4b4baa990aa0e14b,0xfb1b44dbdb1b1baa,0xa992b2b1b1b575df,0xa1bfb1b1b4b4b66a,0x3b003303044dbdba,0xb00e43621df83008,0x5df34f1e3774b17d,0x4db3311921df1473,0x93314b14b314db0e,0x330722791b0e01b,0xcbc21df1b3386336,0xb2b21dfd21df1e1b,0xb442b1b4f4df35be,0x5331df0e2831df52,0x52f431df5b335beb,0xf231df605df631df,0x31dfbcf731df131d,0xf21dfe21df631df4,0x31df8305df0b52,0x79aa91b21f64f307,0x1b0e803307780e08,0xf8a31df030750088,0x280e0229aa9931d,0x1b0e281b66822033,0x3307780e0179aa92,0x40e31b331b008330,0x441b366331b00e14,0x8053df2811b0e11b,0x81b280e28522772b,0x22521b1b811b112b,0x1b21b26622772b2b,0x1df78b011b112b2b,0x222b81b4bf2212f3,0x228b8bcd88522770,0x7a45df1b1b111b1b,0xf2441df1041df78b,0xdf8b1b2b2b1b641d,0xd1b6622771b1bb45,0x11223bf1b8b1b1bc,0x1b1b541df1b341df,0x41df300850033030,0xdf1505033e31df83,0x1b741df3941df441,0x633551b0e01b3b3b,0x1df1b1d1b111b446,0xb233d31df0e1b54,0x4bf2e21e42332820,0x4df21f1e37d383f2,0x320e43242252f59f,0xdf0e24bf2641df22,0xf841df383f1e3741,0x521f0b6585d2b31d,0x1b2641df1b305df5,0xaa9c31df83741df3,0x68220330280e0229,0x1b3321b0e28441b6,0x8220110282b82b83,0x121b0e282b81b81b,0xa41df20b307011b1,0x71b0e01b79aa91b,0xb221b281b6226033,0x883b83c1df8666e1,0x1df5880d1df7c1df,0x66bc1df8cc1df86c,0xb6b2de1df1e61b1b,0x8522822f287f63b9,0xdf4b1a2b31f891df,0x41df771df4b108f1,0x7b8502df84b2b3be,0xb1b0091df517b4b,0xb2bbf1df18602df1,0xbf1df9846a1df1b4,0x34b1303b36b1df4b,0x2df3791df6df1df,0x4b75b0b63b502df6,0xf271df0902df35b2,0x5b1f41df575b051d,0x5b3b02df23053718,0xb35b1b02df185b18,0x6b104b2385b38555,0xb1ab66b11a82dfab,0xdfab80e06bb82df6,0xfab0b1b1b666b622,0x151df251dfa12d,0xb36b6b66bb1b0b0b,0x385b3384b1bca38a,0x1df510b32df036b2,0xdf16b8f62df83bc5,0x8f81df8242df442,0x313383242df842df,0x600b6033342df108,0xdf183ab031330b88,0x742df35103860442,0x1518582df13a1df6,0x82df35a1df8842df,0x82df0ab60bf62df5,0x7be92df60ba82dfb,0x8651df9c24b8524b,0x2df22751df27b84b,0x2df215b24b8728e9,0xb2274b2551df9b39,0x1df2b7b4b7b84b84,0x103df84be92df285,0x10d7f254f3b9b6b2,0xf15bd7f903df3b9b,0x20842f0c81df7b1d,0x203df591df83b9b5,0xf303df054b113f00,0xdf88bf9b107b2065,0xdf40f75f2d7f8403,0x503df6bf881df8b1,0xf0d51df663b30510,0x720854f077f9b1d,0xb12b40703df3b9b3,0x1c10803df3b324f4,0x728903df2b51df30,0xdf8a81dfab1df15b,0x68bf0c2df2300a03,0xb104b20a1fc03df0,0xb9b107108e03df03,0x5b5d2df20754f263,0xc8f5bd7f8403df83,0xbb1df32f15fbd2df,0x2dfc8f461df781df,0x4b4b7bf92df15f8d,0xb55dd2df5361df7b,0x61df161df661df56,0x75b0354f00e56b54,0xf83b9b025fcd2df0,0x4b7b025fdbf0561d,0xdd2df5361df77b4b,0xdf761df56b557755,0x100e56b5561df261,0x1df83b9b01107103,0x4b4b7b01fd2df0a6,0x515e2df1961df77b,0x1dfb61df0b0b5577,0xf050b50b5a61df86,0x803fd8f403df903d,5]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2:=[[w5,w226,w1,w4,w3,w0,w2],[w5,w141,w1,w4,w3,w0,w2],[w5,w141,w1,w14,w3,w0,w2],[w5,w18,w25,w1,w3,w0,w2],[w5,w18,w62,w4,w3,w0,w2],[w5,w18,w1,w13,w3,w0,w2],[w5,w18,w1,w4,w3,w0,w2],[w5,w18,w1,w14,w3,w0,w2],[w5,w18,w1,w3,w6,w0,w2],[w5,w18,w64,w4,w3,w0,w2],[w5,w32,w1,w4,w3,w0,w2],[w5,w32,w1,w4,w3,w2],[w5,w76,w1,w4,w3,w0,w2],[w5,w76,w1,w3,w0,w2],[w5,w142,w1,w4,w3,w0,w2],[w5,w42,w39,w1,w4,w3,w0],[w5,w42,w1,w4,w3,w8,w0],[w5,w42,w1,w14,w3,w0,w2],[w5,w42,w1,w3,w6,w0,w2],[w5,w402,w1,w4,w3,w0,w2],[w5,w67,w1,w14,w3,w0,w2],[w5,w602,w1,w14,w3,w0,w2],[w5,w605,w1,w4,w3,w0,w2],[w5,w44,w1,w13,w3,w0,w2],[w5,w44,w1,w4,w31,w0,w2],[w5,w44,w1,w4,w3,w8,w0],[w5,w44,w1,w4,w54,w0,w2],[w5,w44,w1,w4,w6,w0,w2],[w5,w44,w1,w14,w3,w0,w2],[w5,w167,w1,w4,w3,w0,w2],[w5,w405,w1,w4,w3,w0,w2],[w5,w193,w1,w4,w3,w0,w2],[w5,w168,w1,w4,w3,w0,w2],[w5,w34,w1,w13,w3,w0,w2],[w5,w34,w1,w14,w3,w0,w2],[w5,w55,w1,w4,w3,w0,w2],[w5,w55,w1,w4,w3,w2],[w5,w39,w1,w13,w3,w0,w2],[w5,w39,w1,w4,w9,w3,w0],[w5,w39,w1,w4,w3,w8,w0],[w5,w39,w1,w14,w3,w0,w2],[w5,w406,w1,w4,w3,w0,w2],[w5,w69,w1,w4,w3,w0,w2],[w5,w69,w1,w4,w0,w2],[w5,w84,w1,w4,w3,w0,w2],[w5,w82,w1,w4,w3,w0],[w5,w25,w1,w14,w3,w0,w2],[w5,w25,w1,w3,w6,w0,w2],[w5,w25,w4,w3,w20,w0,w2],[w5,w25,w4,w3,w0,w35,w2],[w5,w417,w1,w14,w3,w0,w2],[w5,w62,w4,w3,w0,w2],[w5,w154,w1,w4,w3,w0,w2],[w5,w59,w4,w3,w0,w2],[w5,w197,w1,w3,w0,w2],[w5,w102,w1,w13,w3,w0,w2],[w5,w102,w1,w4,w3,w8,w0],[w5,w102,w1,w14,w3,w0,w2],[w5,w102,w4,w3,w20,w0,w2],[w5,w660,w1,w4,w3,w0,w2],[w5,w232,w1,w4,w3,w0,w2],[w5,w324,w1,w4,w3,w0,w2],[w5,w52,w1,w13,w3,w0,w2],[w5,w52,w1,w14,w3,w0,w2],[w5,w52,w4,w3,w20,w0,w2],[w5,w108,w1,w13,w3,w0,w2],[w5,w108,w1,w4,w3,w8,w0],[w5,w108,w1,w14,w3,w0,w2],[w5,w108,w4,w3,w20,w0,w2],[w5,w38,w4,w3,w0,w2],[w5,w429,w4,w3,w0,w2],[w5,w33,w1,w13,w3,w0,w2],[w5,w33,w1,w4,w3,w8,w0],[w5,w33,w1,w14,w3,w0,w2],[w5,w33,w89,w4,w3,w0,w2],[w5,w33,w4,w65,w3,w0,w2],[w5,w33,w4,w3,w20,w0,w2],[w5,w1,w83,w4,w3,w0,w2],[w5,w1,w273,w4,w3,w0,w2],[w5,w1,w89,w13,w3,w0,w2],[w5,w1,w89,w4,w3,w8,w0],[w5,w1,w89,w14,w3,w0,w2],[w5,w1,w129,w4,w3,w0,w2],[w5,w1,w95,w4,w3,w0,w2],[w5,w1,w276,w4,w3,w0,w2],[w5,w1,w278,w4,w3,w0,w2],[w5,w1,w104,w14,w3,w0,w2],[w5,w1,w104,w3,w6,w0,w2],[w5,w1,w332,w4,w3,w0,w2],[w5,w1,w332,w14,w3,w0,w2],[w5,w1,w130,w4,w3,w0,w2],[w5,w1,w705,w4,w3,w0,w2],[w5,w1,w28,w14,w3,w0,w2],[w5,w1,w28,w3,w6,w0,w2],[w5,w1,w13,w14,w3,w0,w2],[w5,w1,w13,w459,w3,w0,w2],[w5,w1,w13,w65,w3,w0,w2],[w5,w1,w13,w11,w3,w0,w2],[w5,w1,w13,w31,w3,w0,w2],[w5,w1,w13,w9,w3,w0,w2],[w5,w1,w13,w3,w54,w0,w2],[w5,w1,w13,w3,w20,w0,w2],[w5,w1,w13,w3,w71,w0,w2],[w5,w1,w13,w3,w6,w0,w2],[w5,w1,w13,w3,w8,w0],[w5,w1,w13,w3,w0,w2],[w5,w1,w13,w71,w0,w2],[w5,w1,w60,w3,w0,w2],[w5,w1,w439,w3,w0,w2],[w5,w1,w335,w3,w0,w2],[w5,w1,w157,w3,w0,w2],[w5,w1,w442,w3,w0,w2],[w5,w1,w445,w3,w0,w2],[w5,w1,w19,w4,w9,w3,w0],[w5,w1,w19,w14,w3,w0,w2],[w5,w1,w19,w3,w6,w0,w2],[w5,w1,w4,w279,w3,w0,w2],[w5,w1,w4,w446,w3,w0,w2],[w5,w1,w4,w447,w3,w0,w2],[w5,w1,w4,w280,w3,w0,w2],[w5,w1,w4,w200,w3,w0,w2],[w5,w1,w4,w17,w3,w0,w2],[w5,w1,w4,w36,w3,w0,w2],[w5,w1,w4,w202,w3,w0,w2],[w5,w1,w4,w14,w3,w8,w0],[w5,w1,w4,w14,w3,w0,w2],[w5,w1,w4,w203,w3,w0,w2],[w5,w1,w4,w85,w3,w0,w2],[w5,w1,w4,w173,w3,w0,w2],[w5,w1,w4,w78,w3,w0,w2],[w5,w1,w4,w132,w3,w0,w2],[w5,w1,w4,w342,w3,w0,w2],[w5,w1,w4,w105,w3,w0,w2],[w5,w1,w4,w147,w3,w0,w2],[w5,w1,w4,w346,w3,w0,w2],[w5,w1,w4,w205,w3,w0,w2],[w5,w1,w4,w281,w3,w0,w2],[w5,w1,w4,w206,w3,w0,w2],[w5,w1,w4,w458,w3,w0,w2],[w5,w1,w4,w460,w3,w0,w2],[w5,w1,w4,w755,w3,w0,w2],[w5,w1,w4,w159,w3,w0,w2],[w5,w1,w4,w347,w3,w0,w2],[w5,w1,w4,w65,w3,w8,w0],[w5,w1,w4,w106,w3,w0,w2],[w5,w1,w4,w11,w3,w0,w2],[w5,w1,w4,w11,w3,w15,w2],[w5,w1,w4,w31,w9,w0,w2],[w5,w1,w4,w31,w3,w8,w0],[w5,w1,w4,w31,w3,w0,w2],[w5,w1,w4,w31,w20,w0,w2],[w5,w1,w4,w73,w3,w0,w2],[w5,w1,w4,w73,w3,w2],[w5,w1,w4,w235,w3,w0,w2],[w5,w1,w4,w770,w3,w0,w2],[w5,w1,w4,w283,w3,w0,w2],[w5,w1,w4,w349,w3,w0,w2],[w5,w1,w4,w349,w0,w2],[w5,w1,w4,w236,w3,w0,w2],[w5,w1,w4,w777,w3,w0,w2],[w5,w1,w4,w176,w3,w0,w2],[w5,w1,w4,w467,w3,w0,w2],[w5,w1,w4,w9,w3,w8,w0],[w5,w1,w4,w9,w3,w26,w2],[w5,w1,w4,w9,w54,w0,w2],[w5,w1,w4,w9,w6,w0,w2],[w5,w1,w4,w3,w470,w0,w2],[w5,w1,w4,w3,w471,w0,w2],[w5,w1,w4,w3,w351,w0,w2],[w5,w1,w4,w3,w238,w0,w2],[w5,w1,w4,w3,w785,w0,w2],[w5,w1,w4,w3,w239,w0,w2],[w5,w1,w4,w3,w48,w0,w2],[w5,w1,w4,w3,w208,w0,w2],[w5,w1,w4,w3,w54,w8,w0],[w5,w1,w4,w3,w54,w0,w2],[w5,w1,w4,w3,w287,w0,w2],[w5,w1,w4,w3,w288,w0,w2],[w5,w1,w4,w3,w148,w0,w2],[w5,w1,w4,w3,w149,w0,w2],[w5,w1,w4,w3,w210,w0,w2],[w5,w1,w4,w3,w116,w0,w2],[w5,w1,w4,w3,w150,w0],[w5,w1,w4,w3,w68,w0,w2],[w5,w1,w4,w3,w123,w0,w2],[w5,w1,w4,w3,w177,w0,w2],[w5,w1,w4,w3,w178,w0,w2],[w5,w1,w4,w3,w488,w0,w2],[w5,w1,w4,w3,w79,w0,w2],[w5,w1,w4,w3,w152,w0,w2],[w5,w1,w4,w3,w20,w8,w0],[w5,w1,w4,w3,w40,w0,w2],[w5,w1,w4,w3,w45,w0,w2],[w5,w1,w4,w3,w124,w0,w2],[w5,w1,w4,w3,w493,w0,w2],[w5,w1,w4,w3,w77,w0,w2],[w5,w1,w4,w3,w71,w0,w2],[w5,w1,w4,w3,w10,w6,w0],[w5,w1,w4,w3,w10,w0],[w5,w1,w4,w3,w10,w0,w2],[w5,w1,w4,w3,w93,w0,w2],[w5,w1,w4,w3,w135,w0,w2],[w5,w1,w4,w3,w6,w8,w0],[w5,w1,w4,w3,w6,w0,w2],[w5,w1,w4,w3,w243,w0,w2],[w5,w1,w4,w3,w8,w0],[w5,w1,w4,w3,w0,w23],[w5,w1,w4,w3,w0,w215],[w5,w1,w4,w3,w0,w217],[w5,w1,w4,w3,w0,w99],[w5,w1,w4,w3,w0,w136],[w5,w1,w4,w3,w0,w50],[w5,w1,w4,w3,w61,w2],[w5,w1,w4,w3,w103,w2],[w5,w1,w4,w3,w153,w2],[w5,w1,w4,w3,w26,w2],[w5,w1,w4,w351,w0,w2],[w5,w1,w4,w54,w20,w0,w2],[w5,w1,w4,w68,w0,w2],[w5,w1,w4,w20,w6,w0,w2],[w5,w1,w4,w77,w0,w2],[w5,w1,w4,w71,w0,w2],[w5,w1,w4,w6,w0,w15,w2],[w5,w1,w279,w3,w0,w2],[w5,w1,w446,w3,w0,w2],[w5,w1,w447,w3,w0,w2],[w5,w1,w200,w3,w0,w2],[w5,w1,w17,w3,w0,w2],[w5,w1,w36,w14,w3,w0,w2],[w5,w1,w14,w65,w3,w0,w2],[w5,w1,w14,w759,w3,w0,w2],[w5,w1,w14,w11,w3,w0,w2],[w5,w1,w14,w31,w3,w0,w2],[w5,w1,w14,w9,w3,w0,w2],[w5,w1,w14,w3,w54,w0,w2],[w5,w1,w14,w3,w20,w0,w2],[w5,w1,w14,w3,w6,w0,w2],[w5,w1,w14,w3,w243,w0,w2],[w5,w1,w14,w3,w8,w0],[w5,w1,w14,w3,w0,w2],[w5,w1,w105,w3,w0,w2],[w5,w199,w4,w3,w0,w2],[w5,w22,w4,w3,w0,w2],[w5,w63,w4,w3,w0,w2],[w5,w64,w4,w3,w0,w2],[w306,w12,w1,w4,w3,w0,w2],[w184,w12,w1,w4,w3,w0,w2],[w184,w18,w1,w4,w3,w0,w2],[w184,w1,w4,w726,w3,w0,w2],[w184,w1,w4,w11,w3,w0,w2],[w184,w1,w4,w765,w3,w0,w2],[w138,w18,w1,w3,w0,w2],[w138,w44,w1,w4,w3,w0,w2],[w138,w34,w1,w4,w3,w0,w2],[w138,w1,w679,w4,w3,w0,w2],[w138,w1,w28,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 1360) (nx := s17_x_5) (decHints s17_P 2481 [0xb9b5279b4b2284b2,0x55681dfcb1df0e53,0xf1bc61df9b7013df,0xb1df5259b7b2840d,0x9b725d61df381dfd,0xb5481dfeb1df753b,0x1b8581df513df215,0x3b9b70c53b4b261f,0xc74b4b550b51b66,0xf0b0bd13dfe0f775,0xc56651be61df071d,0x22828520e5f61df9,0x228854b827bf9b4b,0xb1b0e85b1182baa8,0x8501b0e81b1b7bf9,0xb3b552b53b9b1c22,0x586728520b8820b3,0x71556343df215b27,0xb2b0d582b87582b8,0x14b8073df8852b74,0x5ea1df063df163df,0xa1df083063df5b80,0x91f00163df1846bf,0x173df85263df34b1,0x1df3b1df5b14b5b8,0x47b2b08473df0d8,0x7b2b039b050b1df6,0x34051b1df80a63df,0xf052b1df8047b2b0,0xf53b1df073df173d,0x2b3b9c4b9c2b040d,0x993b3b0b3b1b667b,0x5f471df0e2b571df,0x663b1b0b0be73df8,0xb4b4b87b83b671df,0x3b4ac3b040df82b7,0xd82b80b88660b3b,0xf07b2b3b9c852b0d,0xf53b01107108ea3d,0xf3a3df0a71dfb71d,0x2b1971df79449055,0x3bb71df56b557751,0xb572b1e56b5a71df,0x1df7990b0e7560b3,0xdf550b550b5575d7,0x71df3b081df3bf71,0xdf60f7589e3df85e,0x7ae3dfd71df1b971,0xfa71df4c3df2143f,0xdf181df281dfe71d,0x1dfac3df14b19be3,0xe3df281dff71dfb7,0xf87bf081df4b2b9c,0xf7b2b3d3df589e3d,0xc71df1b871dfaa1d,0xe2481df4b94b3b9,0xb5b115b7b4b381df,0x581df3b3b0b0b3b3,0xdf73b0b3b0bf41df,0xb93b3b90b68559e3,0x4b881df0e2a81df4,0xe3b77f3b3b01107b,0x77f3b3b051df8bf2,0x7f3df5e81df70e3b,0x5501102baa2b7755,0xe56be41df9b0e56b,0x3df8017b8cf3df80,0xdf034b1044b2b8df,0x408044b5b0340771,0xfdf3df08044b5b03,0x224df2b124dfcf3d,0x4bff3df44b2b5c4b,0x7b2ba7b880d92b88,0x83b988104df304df,0x4407b7b882b2b889,0x3b93b0e80e3b0e80,0xf07b7b882b2b8898,0x3b0e83b0e808a04d,0x1df82b7b4b7b84b8,0x8f14df80b8860b47,0x571df852b014df2b,0xba52b84b014df9a8,0xdfa114df44b2b9a7,0x4bf14df9671df214,0x124df224df93b60b,0x83ba424df7b8860b,0x4b624df5c9c4b2b8,0x44bb24df0b0080b,0x107104403b371df8,0x1751180b9b72b59b,0x310271df134df20,0x4df5118801334df2,0x8018b203105b133,0x61dfba1df570c851,0x734df21b1f755df9,0xdfca1df6b55a61df,0x84b8955df7b4b361,0xbd44df17b84b827b,0xf81444df88e44df5,0x44dfa44df6b8c44d,0xf881151df8944df3,0xdf454df17b4b544d,0x53f1f44df84b8644,0xbf8744df35f554df,0x91df461df054df8f,0xdf8fbf845f9cf251,0xb85291df561df054,0x6b6b88758444df86,0x44df82587b84b885,0xe80e50e8544df8e,0x15ca1df7b4b4b7b5,0x654df35f754df53f,0x61df5851df556b55,0xb5391df55d61df54,0x80c5877b84b80e56,0xe80e50e80110778,0x778825877b84b85,0xe80e50e808e54df,0xf877882587984b95,0xe850e8464df8564d,0x77880c5872baa850,0xe80e50e8664df448,0x8778825877baa850,0xe80e50e8764df44,0x38778121877b4485,0x50e80e50e8b64df3,0x86b491df31f5b151,0xdf2163f720c87522,0x286491dff61df374,0x84b2287028f34df2,0x84b272287b228722,0x228144df2283b522,0x80b75252288b2287,0x52826b680b250c56,0xdf6b23b7b2284b27,0x526b2276b20b5f84,0x28525951df80b008,0x4b9b0101104b26b0,0xb3b4b24b2284b22,0x201104b24b2274b2,0x55df5c4b27b2284b,0x7b24b2274b2827b8,0x1df80b228527b227,0xb36b5b27b2285245,0xdf03244df1bb6b1b,0xf86803344df5b351,0xd803544df5b0444d,0x644dfa55df104dfd,0xb1b1b66bb6b1883,0xbf81df0e15a1df44,0x1bab0b0b33aa4dfb,0x3075b1008bb07166,0xb0408bb07b2b8008,0x9081b4df008307b2,0x7b7b882b2b88983b,0xe83b0e8081b4df0,0x4b5b4004404b5b3b,0xdf201106b2400430,0xb944df100130844,0xa44df1bb1e00b880,0xdfab4df330518038,0x8b44df264a1df491,0x384b1204dfa03383,0xa4df3387b1940338,0x1a4df37b19403380,0x87102383871ab338,0x60b0c44df1ab2383,0x60b0d44dfb55dfbb,0x34b2038e44df1bb3,0xb31c255715b3385b,0xdf3383acf7153305,0x3b3b7b16691dfac4,0xb3302a4df34b160b,0x93b6b1df96791df3,0x7b7b091df6a1df7b,0xb0b3b3b0b0e33b33,0xa4df33f0f710b3b3,0xdf5c4b15d4df3383,0xb1fd4df3f44dfc55,0x1ed4df3304a4df37,0x3ba9b3305a4df37b,0xcb0b3386a4df34b1,0xa4df37b194d41df8,0xfd4df8bd4df3387,0x55df60b5b05df6b2,0x4df2b8f95f054dfd,0xb6b2276b260b585f,0x64f22710154df266,0x8a4df3373f7166b,0xf716991df3f4df33,0xf64f3209a4df33e8,0x235beb26991df86b,0xb442b64f4df2221f,0xb5291df227a1df52,0xe287f21f5b335be,0x51df181df5552f0b,0xb91df0bb5f0a1df5,0x874f0b228520b5bf,0x31f6b228525c41df,0x1fde4df2383a5f71,0x30721b0b05f4df83,0x5bfbf2631f64f228,0x1e606688687f64f3,0x1df60e0688088088,0x78871b686a51df1a,0x8988956866707688,0x8aa83b686690961e,0x866a0a688d94df1e,0x2026885b882283b6,0x4d0e8c30df856866,0x630360e8338354df,0x41b686b51df2a1df,0x803663833880e184,0x6868c51df3a1df1b,0x94df0e82b2b89889,0x84b68683b809669e,0x807667f94df87887,0x66008808868685,0x868d51df4a1df1b8,0xb80e1889980e4896,0x3b0e80a4df3387b7,0x54df1304df43b0e8,0xe160f7944983804,0x5215df33f11df775,0xe56b55c61df556b5,0x15df3334f4b12b40,0xdf77b447b5281dfd,0xdf3373f7750e1ba1,0xf651df50b0b55325,0xb447b50b50b5e91d,0xe8f7750e1ca1df77,0x1df556b55425df33,0xdf55d61df56bf575,0x5df31c10e56b5f91,0x82a1df0a1df53052,0x7f34df80e2882b44,0x81b0e81b0e85b338,0x11874b80e2882baa,0x83b91b0e81b0e85b,0x85b11877b80e2889,0x8324df83b0e83b0e,0x107144df80e2882b,0x84c81b0e81b0e801,0x105854df80e2882b,0x551b0e80e1b0e801,0x55df22870c8155df,0xb55df6b855df4b88,0x8518f881544df18f,0x4df251df85b15b11,0x5df14b2b0d5b18e4,0x2815b7c55df118a5,0xbf1b7a1df8d55df2,0x1b8a1dfd55df15bf,0x4df881b8821b86b8,0xe85b1187582b842,0xdf4b2baa2b50e81b,0x4b4bda1df0e23b1,0xdfcbfa1df5c2c011,0x89baa82ca2f2cfa1,0x804b4b88675df5b8,0x4b1df1b0e80080e4,0x89baa81b0e8f51df,0x804b4b88485df5b8,0x5b1df1b0e80080e4,0x2baa2b1b0e8061df,0xb8b1df0e2ab1df4b,0x9b1df5ccc01104b4,0x2bccb2fcc9b1dfcb,0xdf0e2eb1df4b2baa,0x61f5b115b4b4bdb1,0xb61f0b9b9b0b0b5c,0xdf30720854f061f0,0x3df0fb1df83b0c1,0x283ba2753ba3008d,0x2b8528403304a3b7,0x581b280e2772211,0x2b2b5203108373df,0x722110e22b82b9a8,0x585522557]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3:=[[w138,w1,w4,w11,w3,w0,w2],[w138,w1,w4,w764,w3,w0,w2],[w138,w1,w14,w3,w0,w2],[w256,w1,w709,w3,w0,w2],[w256,w1,w4,w11,w3,w0,w2],[w256,w1,w452,w3,w0,w2],[w86,w1,w4,w3,w8,w0],[w86,w1,w4,w3,w0],[w257,w1,w4,w3,w0,w2,w16],[w41,w1,w4,w3,w10,w6,w0],[w41,w1,w4,w3,w10,w0],[w41,w1,w4,w3,w10,w0,w2],[w41,w1,w4,w3,w6,w0,w2],[w41,w1,w4,w3,w0,w2],[w258,w1,w4,w3,w8,w0,w2],[w369,w29,w1,w4,w3,w0,w2],[w112,w1,w4,w3,w40,w0,w2],[w112,w1,w4,w3,w6,w0,w2],[w112,w1,w4,w3,w0,w2],[w185,w1,w4,w3,w79,w0,w2],[w185,w1,w4,w3,w0,w2],[w370,w29,w1,w4,w3,w0,w2],[w260,w1,w4,w3,w123,w0,w2],[w260,w1,w4,w3,w0,w2],[w540,w1,w4,w3,w48,w0,w2],[w43,w37,w1,w4,w9,w0,w2],[w43,w37,w1,w4,w3,w0,w2],[w43,w29,w1,w4,w3,w0,w2],[w43,w67,w4,w9,w0,w2],[w43,w67,w4,w3,w8,w0,w2],[w43,w44,w4,w3,w8,w0,w2],[w43,w194,w4,w3,w8,w0,w2],[w43,w34,w4,w9,w0,w2],[w43,w34,w4,w3,w8,w0,w2],[w43,w197,w3,w0,w2],[w43,w1,w4,w9,w0,w26,w2],[w43,w1,w4,w3,w0,w23,w2],[w43,w1,w4,w3,w0,w26,w2],[w43,w83,w4,w3,w0,w2],[w43,w129,w4,w3,w0,w2],[w43,w95,w4,w3,w0,w2],[w186,w37,w1,w4,w3,w0,w2],[w186,w67,w4,w9,w3,w0,w2],[w186,w34,w4,w9,w3,w0,w2],[w186,w1,w4,w9,w0,w15,w2],[w186,w1,w4,w3,w0,w26,w2],[w373,w29,w1,w4,w3,w0,w2],[w542,w1,w4,w73,w3,w0,w2],[w223,w29,w1,w4,w3,w0,w2],[w223,w39,w4,w11,w3,w0,w2],[w223,w1,w4,w11,w0,w15,w2],[w545,w1,w4,w3,w0,w2],[w261,w1,w4,w3,w210,w0,w2],[w261,w1,w4,w3,w0,w2],[w262,w1,w4,w3,w0,w2],[w547,w1,w4,w3,w48,w0,w2],[w66,w29,w1,w4,w3,w0,w2],[w66,w27,w1,w3,w8,w0,w2],[w66,w12,w1,w3,w8,w0,w2],[w66,w62,w3,w0,w2],[w66,w59,w3,w0,w2],[w66,w1,w4,w3,w0,w23,w2],[w66,w1,w4,w3,w0,w26,w2],[w66,w1,w36,w3,w0,w2],[w66,w1,w85,w3,w0,w2],[w66,w1,w78,w3,w0,w2],[w308,w1,w4,w9,w0,w15,w2],[w308,w1,w4,w3,w0,w26,w2],[w374,w29,w1,w4,w3,w0,w2],[w375,w29,w1,w4,w3,w0,w2],[w548,w1,w4,w3,w0,w2],[w263,w1,w4,w3,w288,w0,w2],[w263,w1,w4,w3,w0,w2],[w377,w1,w4,w3,w0,w2],[w187,w1,w4,w9,w0,w2],[w187,w1,w4,w3,w8,w0,w2],[w187,w1,w4,w3,w0,w2,w16],[w139,w29,w1,w4,w3,w0,w2],[w30,w57,w1,w4,w0,w2],[w30,w29,w1,w4,w3,w0,w2],[w30,w190,w1,w4,w3,w0,w2],[w30,w58,w1,w4,w0,w2],[w30,w87,w1,w4,w3,w0,w2],[w30,w167,w1,w4,w0,w2],[w30,w193,w1,w4,w0,w2],[w30,w88,w1,w4,w3,w0,w2],[w30,w69,w1,w4,w0,w2],[w30,w82,w1,w4,w3,w0,w2],[w30,w38,w4,w3,w0,w2],[w30,w155,w4,w3,w0,w2],[w30,w325,w4,w3,w0,w2],[w30,w170,w4,w3,w0,w2],[w30,w1,w13,w3,w0,w2],[w30,w1,w60,w3,w0,w2],[w30,w1,w121,w3,w0,w2],[w30,w1,w336,w3,w0,w2],[w30,w1,w4,w11,w3,w2,w16],[w30,w1,w4,w70,w0,w2],[w30,w1,w4,w207,w0,w2],[w30,w1,w4,w3,w208,w0,w2],[w30,w1,w4,w3,w8,w16],[w30,w1,w4,w3,w0,w180,w2],[w30,w1,w4,w3,w0,w110,w2],[w30,w1,w4,w3,w0,w23,w2],[w30,w1,w4,w3,w0,w215,w2],[w30,w1,w4,w3,w0,w217,w2],[w30,w1,w4,w3,w0,w103,w2],[w30,w1,w4,w3,w0,w26,w2],[w378,w1,w4,w3,w0,w180,w2],[w551,w1,w4,w3,w0,w2],[w552,w1,w4,w3,w0,w2],[w379,w1,w4,w207,w0,w2],[w379,w1,w4,w3,w0,w2],[w553,w1,w4,w3,w0,w2],[w37,w21,w1,w4,w3,w0,w2],[w37,w27,w1,w4,w3,w0,w2],[w37,w42,w1,w4,w3,w0,w2],[w37,w39,w1,w4,w3,w0,w2],[w37,w658,w1,w4,w3,w0,w2],[w37,w33,w1,w4,w3,w0,w2],[w37,w1,w431,w4,w3,w0,w2],[w37,w1,w19,w4,w9,w3,w0],[w37,w1,w4,w65,w3,w0,w2],[w37,w1,w4,w9,w3,w8,w2],[w37,w1,w4,w9,w6,w0,w2],[w37,w1,w4,w9,w0,w15,w2],[w37,w1,w4,w70,w0,w2],[w37,w1,w4,w3,w48,w0,w2],[w37,w1,w4,w3,w151,w0,w2],[w37,w1,w4,w3,w20,w0,w2],[w37,w1,w4,w3,w93,w0,w2],[w37,w1,w4,w3,w6,w0,w2],[w37,w1,w4,w3,w8,w2],[w37,w1,w4,w3,w0,w35,w2],[w37,w1,w4,w3,w0,w26,w2],[w37,w1,w4,w3,w0,w15,w2],[w37,w1,w4,w3,w0,w2],[w37,w1,w4,w0,w15,w2],[w224,w1,w4,w9,w0,w15,w2],[w224,w1,w4,w9,w0,w2],[w224,w1,w4,w3,w0,w2],[w224,w1,w4,w0,w15,w2],[w380,w1,w4,w3,w8,w0,w2],[w556,w1,w4,w3,w0,w103,w2],[w97,w52,w4,w3,w0,w2],[w97,w33,w4,w3,w0,w2],[w97,w1,w4,w9,w0,w2],[w97,w1,w4,w3,w8,w0,w2],[w97,w1,w4,w3,w0,w2,w16],[w188,w1,w4,w9,w3,w0,w2],[w188,w1,w4,w3,w0,w2],[w162,w1,w28,w3,w0,w2],[w162,w1,w19,w3,w0,w2],[w162,w1,w4,w3,w0,w2,w16],[w558,w1,w4,w3,w0,w2],[w21,w29,w1,w4,w3,w0,w2],[w21,w163,w1,w4,w0,w2],[w21,w12,w1,w4,w8,w0,w2],[w21,w164,w1,w4,w0,w2],[w21,w58,w1,w4,w0,w2],[w21,w32,w1,w4,w3,w0,w2],[w21,w167,w1,w4,w0,w2],[w21,w193,w1,w4,w0,w2],[w21,w55,w1,w4,w3,w0,w2],[w21,w69,w1,w4,w0,w2],[w21,w84,w1,w4,w3,w0,w2],[w21,w59,w4,w0,w2],[w21,w38,w4,w3,w0,w2],[w21,w38,w4,w0,w2],[w21,w1,w28,w6,w0,w2],[w21,w1,w13,w3,w0,w2],[w21,w1,w60,w3,w0,w2],[w21,w1,w19,w6,w0,w2],[w21,w1,w4,w31,w0,w2],[w21,w1,w4,w73,w3,w8,w2],[w21,w1,w4,w235,w0,w2],[w21,w1,w4,w9,w3,w8,w0],[w21,w1,w4,w3,w8,w61,w2],[w21,w1,w4,w3,w0,w23,w2],[w21,w1,w4,w3,w0,w247,w2],[w21,w1,w4,w3,w0,w103,w2],[w21,w1,w4,w3,w0,w153,w2],[w21,w1,w4,w3,w0,w26,w2],[w21,w1,w4,w6,w8,w0,w2],[w21,w1,w4,w0,w113,w2],[w21,w1,w4,w0,w111,w2],[w21,w1,w17,w0,w2],[w189,w1,w4,w11,w0,w2],[w189,w1,w4,w464,w0,w2],[w189,w1,w4,w0,w503,w2],[w311,w1,w28,w3,w0,w2],[w225,w1,w4,w3,w0],[w382,w1,w4,w11,w3,w0,w2],[w382,w1,w4,w3,w0,w2],[w563,w1,w4,w3,w0,w2],[w564,w1,w4,w3,w0,w2],[w565,w1,w4,w3,w0,w2],[w566,w1,w4,w3,w0,w2],[w567,w1,w4,w3,w0,w2],[w57,w1,w4,w11,w0,w15,w2],[w57,w1,w4,w11,w0,w2],[w57,w1,w4,w3,w0,w2],[w57,w1,w4,w3,w2],[w57,w1,w4,w0,w15,w2],[w57,w1,w4,w0,w2],[w29,w27,w1,w4,w3,w0,w2],[w29,w18,w1,w4,w3,w0,w2],[w29,w42,w1,w4,w3,w0,w2],[w29,w67,w1,w4,w3,w0,w2],[w29,w34,w1,w4,w3,w0,w2],[w29,w39,w1,w4,w3,w0,w2],[w29,w25,w1,w4,w3,w0,w2],[w29,w426,w1,w4,w3,w0,w2],[w29,w52,w1,w4,w3,w0,w2],[w29,w33,w1,w4,w3,w0,w2],[w29,w1,w432,w4,w3,w0,w2],[w29,w1,w434,w4,w3,w0,w2],[w29,w1,w28,w4,w3,w0,w2],[w29,w1,w19,w4,w3,w0,w2],[w29,w1,w4,w341,w3,w0,w2],[w29,w1,w4,w65,w3,w0,w2],[w29,w1,w4,w11,w0,w15,w2],[w29,w1,w4,w73,w3,w0,w2],[w29,w1,w4,w3,w241,w0,w2],[w29,w1,w4,w3,w20,w0,w2],[w29,w1,w4,w3,w124,w0,w2],[w29,w1,w4,w3,w6,w0,w2],[w29,w1,w4,w3,w8,w0],[w29,w1,w4,w3,w8,w0,w2],[w29,w1,w4,w3,w0,w35,w2],[w29,w1,w4,w3,w0,w47,w2],[w29,w1,w4,w3,w0,w15,w2],[w29,w1,w4,w3,w0,w2],[w29,w1,w4,w0,w15,w2],[w163,w1,w4,w3,w0,w2],[w384,w1,w4,w11,w3,w0,w2],[w384,w1,w4,w3,w0,w2],[w385,w1,w4,w3,w0,w2],[w190,w1,w4,w11,w3,w0,w2],[w190,w1,w4,w3,w0,w2],[w313,w1,w4,w3,w0,w2],[w570,w1,w4,w3,w0,w2],[w27,w141,w1,w3,w8,w0,w2],[w27,w18,w39,w3,w0,w2],[w27,w18,w1,w3,w8,w0,w2],[w27,w32,w1,w3,w0,w2],[w27,w87,w1,w3,w0,w2],[w27,w39,w4,w11,w3,w0,w2],[w27,w1,w146,w3,w8,w0,w2],[w27,w1,w28,w11,w3,w0,w2],[w27,w1,w28,w9,w3,w0,w2],[w27,w1,w28,w3,w8,w0,w2],[w27,w1,w131,w3,w0,w2],[w27,w1,w19,w11,w3,w0,w2],[w27,w1,w19,w9,w3,w0],[w27,w1,w4,w3,w0,w23,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 1360) (nx := s17_x_5) (decHints s17_P 3516 [0xe1282b82b81030e1,0x821b0e281b858221,0x16b1182117b84b85,0x6b15855110e58581,0x3e17182b84c83303,0x1b1b5811b111b858,0xb0b1b0b3b1b0b3e6,0x1b0b1b1b0b0b51b0,0x53b1b4c1df3b660b,0x1df51b1d1df8c1df,0xac1df1bdc1df1b5c,0xdf3b53b9c1df51e6,0xb880b2c1df3bec1,0x880b1c1df5fc1df5,0x5df63b5c0b880b0b,0x5b3eb22b4b05df80,0xb0fd90df9f4df225,0xe1df2bb31dfad1df,0xdf52b2b5d1df0e41,0xf5eb56d1df0e20e1,0xdf5b8d1df0e3ed1d,0x1df605dfdd1dfdb4,0xf2d1df4d1df52f9d,0xfdcff8ffd1df7d1d,0x21dfdd1df9d1dfcc,0x52853522b4f21dfe,0xd1df031df0bc1f25,0x2522603722b45bfb,0xfcd1dfc31df0becf,0x20b6990b0ea0b9b0,0xb000b330b0660b2,0x1df6b220b660b20b,0x1df1e0b09f0b0b3d,0x374f0b1b0b21b2c4,0xf66b23e1df26b75b,0x830720b0bfcfae1d,0xaa948f8e1df64f22,0x777e1df22ce1df79,0xe1df0b0b26620330,0xbfcfbe1df5e1df6,0xdf0b3b383b33ba0b,0x60baa0b6fe1df221,0xb000b330b072276,0x1df0bd1f0b36630b,0xb60f1dfa672df9d4,0x3033072279aa90b0,0xb71f2f1df0b0b366,0xf3232df44934a0b0,0xbf303b4f12df422d,0x3009a0b122df0b3a,0xa572dfab1f1df3ab,0x1c53dfcc0e141039,0x3df1e13b48c40014,0xf044f0a3df2ba1e5,0x4af1df3b941bcf1d,0x4006c441bb73df0e,0x9a91b443b6c3b43b,0x5e10101e13baf1df,0xb7b4b7b4b7b4b1e0,0xfd30df44f16e07b4,0x3b31b1be41dfd30d,0xd4df1bdc4df31b34,0xdf383cc4df803a93,0xb0e41baa440a90d4,0xf1df43baa99004b4,0x1e04b4b440a443ba,0xe40e07f1dfcf1df,0xf1df04004b4b440a,0xdfa94943e06f1dfc,0x4a0e01a00940b222,0xa9bc4df83b33b0e0,0xfe62df682dfa4949,0xf372dfd72df0382d,0xe4934a9ff1df472d,0xa94472dfaba6490,0x1e072274e0002df0,0x1dc4df66102df1e3,0x7b10e034fb4fb001,0x2df79aa90e0b33b6,0x33077302df0e240,0xb3b0e0b333b663b3,0x3033072270aa03b0,0xbb35e3b0b333b366,0x20e5b35b36b17132,0x2dfa53df4b25b77,0xb2b9e10e21e16b0a,0x5e17b2b7b2b7b2b4,0xe1f41df6bd30df6b,0x2b7b2b1e05e10201,0x2df5e07b2b7b2b7b,0x51dfd30dfd30dfa0,0x275b1b5b31b341f0,0x2b1275b3835b851f,0xc5111b22110c0c1,0x6b112277002b2b11,0x6b1e02b2b1102115,0xb2b11021100802df,0x135b311e06b6b002,0x17275b8051f90f5b,0xf5b272dfe72df217,0x9715b5b26177c02d,0x6e02df32238e09aa,0xe018b18b00145b6,0xf79aa90e0b356713,0x6530330750e2012d,0x5bf02df50b0b3356,0xe25b09aa950b50b5,0xb33536630220050,0x31001e55b55b55b5,0xaa0e14336331b5b3,0x80b31b0e3112246c,0x35ba2b5b3638c4df,0x34343003172df1b6,0x33f52df31b300131,0x172dfab1b63ab300,0x71177b14b1010863,0x2031e01e2df15100,0x9046b7453df42f35,0x81e0563df40042b9,0xb63df40042b99040,0x3b99b9b33b3031e0,0x7117914101993df,0x53081e04a3df1510,0x9eb3df594bca3df3,0xb40e047b42b494bc,0xe0404404804df43,0xb50b2b0b90bbc94,0x5f0b0bbb660e0b1b,0xe04542b494bc90bc,0xb940e04004bb6640,0x6b1b1b72b2b794b4,0x1b6bbb0e6bbb660e,0x77b4b4b7b1b730df,0x4df550e6b8876b6b,0xb14b1819f80e6bc4,0x4df1510e01715b77,0xb4b0b00101101c5,0x1e0b1b0b70b6b73b,0xb0ba74dfbb0b0e6,0x5b73b14b10b5a0df,0x60010bb6610e0171,0x50b5b0b3b0b28f0b,0x4b103bb660b0e00b,0xbb6610e0171173b1,0x880be30df0b06808,0x6babbb0e0bbb0b66,0x1bda4df31b330e01,0xb353612df305c4df,0x2b4df33b36c4df55,0x31e033c3c7c4df3b,0x2279339831812df0,0xb036634e00b07,0x660033072279339,0xb4b3b1b1e4bb3663,0xb6610e01b71173b4,0xb072279aa9001b0b,0xaa9000b036634e00,0x660e06b331072279,0x631b116b16b32230,0x4b200b322df30336,0xb367220b5252720b,0xc33b0b9a469aa0b3,0xa0b0522df69a90b5,0x151b12df6b924df9,0xb725b5bd12dfa7f6,0x51f511e01b57b220,0xbbd31df0d12df53,0xb0b3b0b924df0b1e,0xbb660b0e00b50b5,0xb36bb3bb0b000b,0xb003baa903ba0bbb,0xb3b330b09a521df0,0xb052270152621df0,0x20b0372a7f931df0,0xbbba7fe31df0b052,0xb00b660b060600b0,0xb5b4df3bbb0b0b00,0x2e0300b1e0c12df6,0x634e00b072279aa9,0x2e011bb0b000b036,0x113b3b031b0b0033,0xbbb722df04630e03,0xe03072279aa93001,0xb1132e0301102e35,0x331b001140e30e00,0x3c91b3a922df033b,0x44b4b99aa4bc8380,0x2df84b22dfbcaabc,0xb6699aa42b4bc4c2,0x4aaa22dfbcbc44b4,0xb1b331004d22df1b,0x4c22dfaa11336333,0x33b0e388114d22df,0x3638032df1b3abc0,0xf3f22df8abc0c4df,0x2270aa06330a032d,0x2df3663099003307,0x44732df4632df453,0xb115772216b2b11b,0xb2b181832df6b226,0x20e6b11661772216,0x926b5b3638111b12,0xe05b221002209aa,0x116b16b113223077,0x40031b340e03001b,0x3b4b2df300633114,0x5c2df7714b01501b,0x301b00303b3b2e01,0xdf171177b14b1010,0x303b3b2e00b12e2,0xdf0b3b53df206030,0x363b40bf13df7223,0x42b990429fc32df0,0x110662e0463df4,0xb442b99040301b,0xf30603001103b42e,0x360b083df0b31a3d,0x179141017a0df3b0,0x112e06b15a3df171,0x30c3df30601b0030,0x4c3b0310b5b3df0b,0xe3b1e10e08e13b11,0x2b4943b91e3b5e15,0xe0704df484047b4,0x40e040400440044,0x1b43d4fc43b43b40,0xb443e3b0e0f32df4,0xb5e3bfc1b1b3d1e3,0x7711711265df5114,0x1513d2c5511934df,0xb4b7b50e11b1550e,0xf6b886b5575577b4,0xf1b1b553d3d5342d,0x1577b14b10e5342d,0x10110e06b181017,0x67667701714b0010,0x13b2c5eb511574df,0x1611b0e1c32df515,0x13b0e08801bdddd6,0x714b360331b03060,0x601033b0e018017,0x630b3303642df306,0x80346b3836b80300,0x31b4b4df383ba4df,0xdf8031b6b2836b80,0x3642df0306363ca4,0x51b315435df341f6,0xb3b0e43b4113b2e3,0xb331e11b1143b403,0x113b3b001e1663b3,0xc1e10e09e1660033,0x14c1b1bfc4c1b1bf,0xba4a4381b31e1b5e,0x1b3ab66ab331e14a,0x31e14aba4a4331b3,0x1b31b1e31ab66ab3,0x41ba4a4a3b1b41b3,0x11b661b332e151b1,0x25112b771822152b,0xe01e11e4511b1552,0x7f5cfb42df912df1,0x1e11e01e41e01e1c,0x30722703308091e0,0x4df66c42df099003,0x339844bc40b46b2b,0x38832e03b072279,0x9003b001b0fc3b0e,0x30334303b7227933,0xfc443b1e406603aa,0x2002209aa93b41b4,0xb10b5b666b022002,0x31e072279aa98116,0x279aa90e01b00388,0x1506603223033072,0x43e0303001b1150e,0x1b03006b100002df,0x72279aa9452df0,0x4df66252df8e0303,0x1e103301e40330da,0x52df303030e030e0,0xe4351dfc2fe52dfc,0x52df052df1e01e11,0x41e01e1a52df38fd,0x33111e01e11e01e,0x133143341b1b1e,0x2df44ef1df31b31b,0x52df00336b116b55,0xb4116bb52df1b1b1,0x10b41b4852df4840,0xb280b80b11b16b18,0x2df17225522724b4,0x7020f72dfc62df78,0x3b3b37272b2b7720,0xf79a090a0082df4a,0xcbf2773f1dfbf3d,0xc30f1df9ab62dfab,0x9a0a090282df99b5,0xa62dfd72df0382df,0x62dfd62df9aff1df,0xf30ab3e1df72ab07,0x482df72722fe84d,0x862dfe72df720207,0xf7b227b7272c02df,0xb0b00abab360452d,0xab672dfaba693ca0,0x2df0ab33102df09a,0x720e6b2276b2ab77,0x72df0ab22e02df30,0xb00b66ab06060ab8,0xb01b0b60632e0b00,0x2dfaba6c42df40ba,0xb1abb72df962df07,0x3252df3030e6b226,0x9aa9abc72df00ab3,0x1b0036631e07227,0xe01b1b33110b0b0e,0x2279aa91b1b0b0b1,0x31e01e30030e07,0x270aa01b30632e03,0x6036630334301b72,0x2209aa91b44ab06,0x82df066032230220,0x79aa98061b11ab19,0x8033006600330722,0xe60b0ea0b60b0b8,0xb0b0330660b220b,0xf0bd5f0b7b7b2662,0x22040df79aa9451d,0xb0b26620330777b,0xf5721b1b0b0b7b7b,0xb4b55a2ba2ba092d,0x2b2ba552b2b4b2b2,0xb1b2b2b9c2b5544a,0xb7b0e4b092df7224,0x54b7b0e4b7b4b774,0xb4b2277117baa4b5,0xc9ce5fc82df4b7b4,0x7b4b7b4b774b1e59,0xb55772211aa4b1e5,0xbbd94b5d82df4b54,0xdf9c2892df7b4b52,0x6c24b172bd24bd82,0x992df24b17592df5,0xb21225252d82df27,0x772251e155aa2521,0x2df7492dfbd24b55,0xac3b2e15beb151c8,0x5b0e12121213b551,0x2dfa94b24b25b115,0x27a9]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4:=[[w27,w1,w4,w3,w0,w26,w2],[w27,w1,w36,w3,w0,w2],[w27,w1,w9,w6,w0,w2],[w27,w1,w3,w288,w0,w2],[w27,w1,w3,w477,w0,w2],[w27,w1,w3,w40,w0,w2],[w27,w1,w3,w10,w0],[w27,w1,w3,w10,w0,w2],[w27,w1,w3,w6,w8,w0,w2],[w27,w1,w77,w0,w2],[w572,w1,w83,w4,w3,w0,w2],[w314,w1,w4,w3,w0,w2],[w575,w1,w95,w4,w3,w0,w2],[w315,w1,w4,w3,w0,w2,w16],[w577,w1,w4,w36,w3,w0,w2],[w127,w12,w1,w4,w3,w0,w2],[w127,w1,w4,w78,w3,w0,w2],[w127,w1,w4,w3,w0,w2],[w316,w1,w4,w3,w8,w0,w2],[w12,w107,w1,w4,w3,w0,w2],[w12,w94,w1,w4,w3,w0,w2],[w12,w75,w1,w4,w3,w0,w2],[w12,w44,w1,w4,w8,w0,w2],[w12,w44,w1,w4,w0,w2,w16],[w12,w34,w1,w4,w9,w0,w2],[w12,w39,w1,w4,w9,w0,w2],[w12,w59,w4,w3,w8,w0,w2],[w12,w59,w4,w3,w0,w2,w16],[w12,w271,w1,w4,w3,w0,w2],[w12,w1,w83,w4,w3,w0,w2],[w12,w1,w95,w4,w0,w2],[w12,w1,w4,w172,w3,w0,w2],[w12,w1,w4,w174,w3,w0,w2],[w12,w1,w4,w9,w8,w0,w2],[w12,w1,w4,w9,w0,w35,w2],[w12,w1,w4,w3,w8,w0,w2],[w12,w1,w4,w3,w8,w0,w16],[w12,w1,w4,w3,w495,w0,w2],[w12,w1,w4,w3,w496,w0,w2],[w12,w1,w4,w3,w0,w246,w2],[w12,w1,w4,w3,w0,w294,w2],[w12,w1,w4,w3,w0,w296,w2],[w12,w1,w4,w3,w0,w99,w2],[w12,w1,w4,w3,w0,w161,w2],[w12,w1,w4,w79,w0,w2],[w12,w1,w4,w20,w8,w0,w2],[w12,w1,w4,w20,w0,w2,w16],[w12,w1,w4,w8,w0,w114,w2],[w12,w1,w4,w8,w0,w15,w2],[w12,w1,w4,w0,w23,w2],[w12,w1,w4,w0,w61,w2],[w12,w1,w4,w0,w216,w2],[w12,w1,w4,w0,w50,w2],[w12,w1,w4,w0,w26,w2],[w12,w1,w4,w0,w15,w2,w16],[w12,w1,w3,w6,w8,w0,w2],[w12,w1,w3,w6,w0,w2,w16],[w12,w128,w4,w3,w0,w2],[w12,w22,w4,w0,w2],[w12,w63,w4,w3,w8,w0,w2],[w12,w63,w4,w3,w0,w2,w16],[w164,w1,w4,w3,w8,w0,w2],[w164,w1,w4,w0,w15,w2],[w140,w1,w3,w6,w0,w2],[w107,w1,w4,w3,w0,w2],[w391,w1,w4,w0,w2],[w58,w268,w4,w0,w2],[w58,w1,w4,w85,w0,w2],[w58,w1,w4,w204,w0,w2],[w58,w1,w4,w3,w8,w0,w2],[w58,w1,w4,w8,w0,w2],[w58,w1,w4,w0,w15,w2],[w58,w1,w6,w0,w2],[w58,w277,w4,w0,w2],[w192,w1,w4,w3,w8,w0,w2],[w192,w1,w4,w8,w0,w2],[w165,w1,w3,w6,w0,w2],[w94,w1,w4,w85,w3,w0,w2],[w94,w1,w4,w3,w0,w2],[w75,w1,w4,w3,w0,w2],[w226,w1,w4,w3,w8,w0,w2],[w226,w1,w4,w3,w0,w2,w16],[w141,w1,w4,w3,w0,w297,w2],[w141,w1,w3,w6,w8,w0,w2],[w18,w115,w1,w3,w0,w2],[w18,w143,w1,w3,w0,w2],[w18,w34,w1,w4,w3,w2,w16],[w18,w25,w1,w9,w3,w0,w2],[w18,w25,w3,w0,w35,w2],[w18,w62,w4,w3,w0,w2,w16],[w18,w170,w3,w0,w2],[w18,w1,w83,w4,w3,w0,w2],[w18,w1,w95,w4,w3,w0,w2],[w18,w1,w4,w202,w3,w0,w2],[w18,w1,w4,w11,w3,w2,w16],[w18,w1,w4,w70,w0,w2],[w18,w1,w4,w284,w0,w2],[w18,w1,w4,w3,w0,w110,w2],[w18,w1,w4,w3,w0,w23,w2],[w18,w1,w4,w3,w0,w216,w2],[w18,w1,w4,w3,w0,w296,w2],[w18,w1,w4,w3,w0,w99,w2],[w18,w1,w4,w3,w0,w26,w2],[w18,w1,w4,w3,w35,w2,w16],[w18,w1,w9,w6,w0,w2],[w18,w1,w3,w6,w8,w0,w2],[w18,w1,w3,w6,w0,w2,w16],[w18,w1,w3,w0,w498,w2],[w18,w1,w3,w0,w293,w2],[w18,w1,w3,w0,w181,w2],[w18,w1,w3,w0,w247,w2],[w18,w1,w133,w0,w2],[w18,w1,w68,w0,w2],[w18,w326,w4,w3,w0,w2],[w18,w128,w4,w3,w0,w2],[w18,w22,w4,w3,w0,w2],[w18,w64,w4,w3,w0,w2,w16],[w394,w1,w3,w0,w180,w2],[w394,w1,w3,w0,w2],[w587,w1,w4,w3,w0,w110,w2],[w588,w1,w4,w3,w0,w2],[w32,w119,w4,w3,w0,w2],[w32,w1,w233,w4,w3,w0,w2],[w32,w1,w4,w36,w3,w0,w2],[w32,w1,w4,w11,w3,w2],[w32,w1,w4,w9,w3,w0,w2],[w32,w1,w4,w3,w209,w0,w2],[w32,w1,w4,w3,w8,w2],[w32,w1,w4,w3,w0,w15,w2],[w32,w1,w3,w6,w0,w2],[w32,w1,w3,w0,w47,w2],[w32,w145,w4,w3,w0,w2],[w115,w1,w3,w0,w47,w2],[w115,w1,w3,w0,w2],[w264,w1,w3,w0,w113,w2],[w264,w1,w3,w0,w2],[w395,w1,w4,w3,w0,w23,w2],[w590,w1,w4,w3,w0,w216,w2],[w591,w1,w4,w3,w0,w99,w2],[w396,w1,w4,w3,w8,w0,w2],[w396,w1,w3,w8,w0,w2],[w76,w25,w3,w0,w2],[w76,w33,w3,w0,w2],[w76,w1,w4,w3,w8,w0,w2],[w76,w1,w4,w3,w0,w2,w16],[w76,w1,w11,w3,w0,w2],[w76,w1,w9,w3,w0,w2],[w76,w1,w3,w8,w0,w2],[w76,w1,w3,w0,w2,w16],[w592,w1,w4,w3,w8,w0,w2],[w397,w1,w4,w3,w0,w26,w2],[w142,w1,w4,w9,w0,w2],[w142,w1,w4,w3,w8,w0,w2],[w142,w1,w4,w3,w0,w2,w16],[w265,w1,w4,w3,w0,w2],[w42,w25,w1,w11,w3,w0,w2],[w42,w25,w3,w0,w35,w2],[w42,w1,w83,w4,w3,w0,w2],[w42,w1,w129,w4,w3,w0,w2],[w42,w1,w95,w4,w3,w0,w2],[w42,w1,w4,w3,w0,w23,w2],[w42,w1,w4,w3,w0,w216,w2],[w42,w1,w4,w3,w0,w99,w2],[w42,w1,w4,w3,w0,w26,w2],[w42,w1,w9,w6,w0,w2],[w42,w1,w3,w6,w8,w0,w2],[w42,w1,w3,w0,w293,w2],[w42,w1,w3,w0,w181,w2],[w42,w1,w3,w0,w247,w2],[w42,w1,w68,w0,w2],[w42,w22,w4,w3,w0,w2],[w266,w1,w11,w3,w0,w2],[w143,w1,w3,w0,w47,w2],[w143,w1,w3,w0,w2],[w399,w1,w4,w3,w0,w2],[w87,w1,w4,w11,w3,w0,w2],[w87,w1,w4,w3,w8,w0],[w87,w1,w4,w3,w0,w15,w2],[w87,w1,w3,w6,w0,w2],[w87,w1,w3,w0,w47,w2],[w401,w1,w3,w0,w2],[w317,w1,w3,w0,w2],[w67,w1,w4,w31,w3,w0,w2],[w67,w1,w4,w3,w0,w23,w2],[w67,w1,w4,w3,w0,w26,w2],[w67,w4,w3,w0,w113,w2],[w403,w1,w4,w36,w3,w0,w2],[w404,w1,w4,w3,w0,w2],[w606,w1,w4,w78,w3,w0,w2],[w608,w1,w83,w4,w3,w0,w2],[w166,w1,w95,w4,w3,w0,w2],[w166,w1,w4,w3,w0,w2],[w44,w1,w131,w4,w3,w0,w2],[w44,w1,w4,w36,w3,w0,w2],[w44,w1,w4,w3,w8,w0,w16],[w44,w1,w4,w3,w497,w0,w2],[w44,w1,w4,w3,w0,w295,w2],[w44,w1,w4,w3,w0,w136,w2],[w44,w1,w4,w6,w8,w0,w2],[w44,w1,w4,w6,w0,w2,w16],[w44,w1,w158,w3,w0,w2],[w44,w1,w14,w3,w0,w2],[w167,w1,w4,w3,w8,w0,w2],[w227,w1,w4,w3,w0,w2],[w193,w1,w4,w3,w8,w0,w2],[w611,w1,w4,w3,w8,w0,w2],[w228,w1,w129,w4,w3,w0,w2],[w228,w1,w4,w3,w0,w2],[w168,w1,w4,w3,w0,w2],[w34,w1,w331,w4,w3,w0,w2],[w34,w1,w130,w4,w3,w0,w2],[w34,w1,w4,w36,w3,w0,w2],[w34,w1,w4,w78,w3,w0,w2],[w34,w1,w4,w11,w3,w2,w16],[w34,w1,w4,w31,w3,w0,w2],[w34,w1,w4,w70,w3,w0,w2],[w34,w1,w4,w70,w0,w2],[w34,w1,w4,w350,w3,w0,w2],[w34,w1,w4,w160,w3,w0,w2],[w34,w1,w4,w3,w8,w16],[w34,w1,w4,w3,w0,w110,w2],[w34,w1,w4,w3,w0,w23,w2],[w34,w1,w4,w3,w0,w111,w2],[w34,w1,w4,w3,w0,w295,w2],[w34,w1,w4,w3,w0,w26,w2],[w34,w1,w4,w3,w47,w2,w16],[w34,w1,w234,w3,w0,w2],[w34,w1,w158,w3,w0,w2],[w34,w1,w17,w3,w0,w2],[w34,w1,w14,w3,w0,w2],[w34,w4,w3,w0,w113,w2],[w615,w1,w4,w3,w0,w110,w2],[w616,w1,w4,w3,w0,w2],[w55,w427,w1,w4,w3,w0,w2],[w55,w1,w83,w4,w3,w0,w2],[w55,w1,w4,w11,w3,w2],[w55,w1,w4,w9,w3,w0,w2],[w55,w1,w4,w3,w480,w0,w2],[w55,w1,w4,w3,w8,w2],[w55,w1,w4,w3,w0,w15,w2],[w55,w4,w3,w20,w0,w2],[w55,w4,w3,w0,w35,w2],[w617,w1,w4,w3,w0,w23,w2],[w618,w1,w4,w3,w0,w111,w2],[w619,w1,w4,w3,w0,w26,w2],[w318,w1,w4,w3,w0,w2],[w39,w1,w130,w4,w3,w0,w2],[w39,w1,w4,w36,w3,w0,w2],[w39,w1,w4,w85,w3,w0,w2],[w39,w1,w4,w78,w3,w0,w2],[w39,w1,w4,w106,w3,w0,w2],[w39,w1,w4,w31,w3,w0,w2],[w39,w1,w4,w176,w3,w0,w2],[w39,w1,w4,w3,w0,w23,w2],[w39,w1,w4,w3,w0,w111,w2],[w39,w1,w4,w3,w0,w136,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelN true s17_T 6 s17_d_6_4 := levelStep_fast (nl := 1360) (nx := s17_x_5) (decHints s17_P 3801 [0xf25227b92df4b282,0xa2b2521b2122255d,0x2277119c2be82dfa,0xe0110419c092df11,0x65df2c0e1865df10,0xbb92df1542c11449,0x2247baa1e1771e15,0x17755f02df5b7711,0x27755b112245aa1e,0x9f71742b44aa1e24,0xf292df22139f1173,0x2b41e19e24225e1d,0xf192df193f5e15e4,0x422d1df131df792d,0x2e42b2b44aa2b3e2,0xdf292df1e149f177,0xdf2c2c692df223d1,0x292df5b14b2cb551,0xb2e4de10e7692df2,0xdf55992df5e11e47,0xdf79aa94b24b7651,0x6620330774b22c92,0x4bd92df4b4b0b0b2,0x3b5cfc4b24b70b0b,0x23522b685dff84df,0x3722b406505b1011,0x7a2df4a2df8a2df0,0x522b785df0b5a2df,0xb0ea0b98cf0b018,0xe30b0660b220b699,0xa2df06600b0b00b0,0xdf0e0b6b7a2df0b6,0xb1b0b01b03bcb951,0xdfec2df3d2df6010,0x54f003722b451d2,0xdf2df6f2dfff2df8,0xf830728f2dfaf2df,0x72a03df303dfc03d,0xea2df050bb2df530,0xb2df4b3b00b3df,0xf3dfcb43063b03b4,0xc01ee3df01f3df03,0xf010fe3df03b02c5,0xb037243ba0b0e24d,0x4f3df0f24df03ba4,0x140e04b0e030724b,0xf0013fcb2df77443,0x1be55dfee3df885d,0x65dffe3df985df03,0xb2df0101b63b3063,0xf0415b84df04b3b5,0x30b01b03bcb5fa2d,0x6b2df0b83ba85df0,0x1b03bb85df1c1df,0xb01b03ba030b1b0b,0x1b00f3dfc85df030,0x85df03c84df1b0b0,0x803ba030b1f3dfd,0xdf01b03ba30984df,0xfe85dffa2df03a84,0x305060784df82f3d,0x44001e1333b4b0e1,0x324ffb2df114b717,0xf342b3bd2f1b2df3,0xdf42b3b1b2dfb21d,0xd11df0b000b133b2,0x7440041f0e06b2df,0x100a51df8b2df317,0xf3377111e41e1331,0x40042e0c51df4b2d,0x113fab2df0077134,0xdff30df441e1331,0x1dfdb2df001177f3,0x77440051f0e033b5,0xf031d51df5b2df00,0x30db2df6b2dfd84d,0x2c03e55df063f3df,0xdf0ea4430365df06,0x1b1b0b45443b4ca2,0x5a3f1e454456650b,0x4b44b44b5e045e04,0xdf5e4b44b44b44b4,0x61dfa4f3c2df2c2,0x1885df0d85df03b,0xbcb10985df0cc03b,0xe031e010b01b063,0x2df00774b110100b,0x7700e2b1cf2b16c,0x202f55df2a2df27,0x2df1f5f1272b22b1,0x229c2df117c2df8c,0x2df922ac2dfbc2df,0x2df699dc2df0ea4d,0xb050e350665222d,0x2dffc2df06600b00,0xf0d2df551d2df5cc,0xb511502fe055fa0d,0x10b1e50bdb7d2df0,0x4b0050b50b151515,0x4b7b7b4bde3dfce0,0x7b4b7b4b7b4b5e7b,0xdf340df0e2df7b4b,0x1012e0861df340,0xe17170b7b4b0b,0xf3d0e0ed2df0b50b,0xf50e0165df50de3d,0xb7b4b7b00500884d,0xb12e2df0b17174,0xe2df0b01b053bcb0,0xf0e2dfae2df10109,0xb0b04e2df059e2d,0xb50e0b17170b7b4b,0x1012e030e00b0b50,0x17114b117b884df0,0x75e01513e2df0017,0x7b4b117b165df6e0,0xe2df4b557b4b7b4b,0x2df8e2df1f31df16,0xf559e2df158f517e,0xb9e040e04b00a61d,0xdfccccae2df02fe4,0x2df0b03053bcbb61,0xee2df0b0ce2df0de,0xe2df05de2dfbe2df,0xb7570b7b4b0b0b0c,0x72b2b0b0b50b51e0,0x5df0f2df00270700,0xdf59f1272b22b106,0x4f2df222f2df11f2,0xcf2df66b0e23f2df,0xdf79aa90b0bed2df,0x330777f2df22ef2,0x2dfbf2df0b0b0660,0x6b6b802dfdf2df5f,0x9aa90b0b69fcf2df,0xf77403df22b03df7,0x2f06600303f300db,0xf203df703df0b004,0x9f803df902dfa03d,0x4b2cbb32df503df7,0xa2b4b2625c24b0b2,0xd3df256b7b3ba24b,0x1b25b1555df571b9,0xb22033df2b22721b,0xc252721212d23df2,0x12277110e2b6b2b0,0x2b22d43df2b22721,0xdf252721212843df,0x40e51e2112b2bb43,0x13df1c3df422c3df,0x2b442b2b12b4b174,0xbbc3df2b7b4b2b4b,0x3df5c2b2b114b0e2,0x2b2b0e77e2b7b24d,0x6b2b558e2b0c2b55,0x551b0c550c6b1b1b,0xa0b0b7252523ba1b,0x725f3df2034df23b,0xdff85dffc0b213df,0xdf5095df272684d3,0xb195df28f0b0bb94,0xb5b050b3b3b0b0,0x5384df50b0e61e0b,0x4b550b50b0b55b5b,0x4051b3b4b5b0ea4b,0xb555b4b55660e504,0xdf7253b295df1e51,0x54df21b25d3df395,0x172713df484df1bf,0xba72ec4bdca113df,0x3b7b23b23ba724b3,0xdf495df2b72584df,0xb72813dfc74df6d3,0x107d3df2c0e12b53,0x55df0e1510011001,0xf1518c4b4b355df4,0xc50e11b2e15b813d,0x1555df721b8d3df0,0xf755df82c1b1b25b,0x2e76b6b825815b89,0x12258771182b1b1b,0x7221182b1b101e71,0x1b27b8280e258587,0xb8221e14b2b7782b,0x2b1b2b2e72b2b581,0xe77e158587711228,0xb7b4b7b1e10c2e10,0x1b551b9e14b557b4,0xe1655df2e10e77e1,0x556b5e12b552e2b1,0x4b5b0ea4b4bc61df,0x55660e5044051b3b,0xa0b0b1e51b555b4b,0xf440b50b3b4b0b0e,0x4c4b55660e0bc65d,0xea4b4b550b50b0b5,0x4b044088ebf4b5b0,0xe4bc75df1b1b5b4b,0x84b80e4ba13df5b0,0xdf3be2f913df4b1b,0x82b7852b2b4b2f85,0x81815b1b2b2b882b,0x1e100fe28581b50e,0xe10c2b550e2b882b,0x8273b595df8581b5,0x52210995b0ea5b9,0xe15233270070220e,0xb0b0ba4b0b155151,0x2d3df0b3b4b0b0b2,0xb0b3b0e0b1d3df0b,0x7bb13df0b4b7b7b2,0xdf0b7b9c0b4b0b0b,0xf695dfe61df0b4b0,0x7123df0b08b31d3d,0xb795df0bc13df8b7,0x2e0b5770c0b26522,0x2df6b0b330b70e37,0x23df0b70b70b4bc8,0xdf0b8b0b6b18f6b3,0xb9c4df063b4862,0xeb423df7723df103,0x1c2d3df401fe0f0b,0xb70b71b923df030b,0xb660b760671e0b8,0xb75823df0b4b9c5,0xdc450b27f0b550b7,0x8b71ba23df8b301b,0x2b2bb13dfb23df2b,0xa2df0c13df923df0,0x5dfa45df023df1b2,0x4b7b7b4b4b2277b4,0xdfa23df323df774b,0xdf423df06f99f8b0,0xb041df1b523dfc32,0xc53cf5623df3bf1,0xe70b0bf61df823df,0x1b0b7b7b0b4b2261,0x4b0b551b0b776b1b,0xb4b4b0b0b4b0b0b9,0xb5c0e0b695df440,0xb23df0b0e4b795df,0xb4b2cf0b4b0b0b4b,0x72b6b071df0be1f0,0xe12212b222b0e20e,0x33df4b2b2521b270,0xdf116bc23df2b4b1,0xb112b0c5221e7e23,0xb4b552b4b2b4b2b4,0xc51f23df0c11b16,0xe82b782e11b551b1,0x11b2b82b882b82b0,0x81b81b1b80e11b3e,0x3e2b882b1e102fe2,0x1e1333df2e1233df,0x33dfe74df781b81b,0x73ba82ec7dca1b24,0x4b6b724b20b4b24b,0x2b4b24b26bcb24b2,0x1b11b15b1b1ba2ba,0x2b2e18e2122a225e,0x6b9c6b5e1633df7e,0xb447e2b444e2b7bf,0xf41b4733df0ea2e2,0xb20b1e1b41b4833d,0x2625c24b24b6b724,0x12112824ba2b9c4b,0x184733dfa4a40e12,0x811962df1b1b5b0e,0xe121211b4f933df1,0x11b4833df14a4a42,0x111b0e1c12df885b,0xa2b4b24b26bcb11b,0xb1b11b15b1b1ba2b,0x2829c5c81b1b0e81,0xa8a8a2b82b1b1b4b,0xe81b81815b8933df,0x1b2701b23bcb81b1,0xb33df7ec3df895df,0x15b333b3b0e182,0xe11b15b118c1661,0x2721b23bcb33ed1b,0x82b74df0623b5c1b,0x33df0eaf33df935b,0x70330661c221699d,0xb11b1e11c2332700,0x243df251e33df111,0x2b6b2b440e2b4b17,0x2b114b0e2b4b2b4b,0x2720b2527272722b,0x443df7002fc72700,0x2723ba72ec528272,0x5172543df5282727,0xbeb5151006600770,0x15b543df1513b4b4,0x25b1572661611b0e,0x2b77550e150e161b,0xb0e266557722112b,0x772b2b4b254b0e21,0xe52b66221e14b2b,0x711222b2b771e52b,0xb1e10e75ae166557,0xaa4b1e55e11e51e2,0xdf885b04404b1b4b,0x4b643df5b2e4b875,0x124b4b1b4b4b1b4b,0x5b0e11b4aba4a412,0x1b271e211b11ab66,0x1b2712212b222b1b,0xf116b2b4b4b2b252,0x43df556b7722943d,0x52b0b880b4b112ba,0x151c43df1810b4b5,0x995b0ea5b980b80b,0x212005b005b2210,0x11cf54df665b2002,0xb1b180e1f43df0e,0x53df022f506b15b1,0xf50b665760675575,0xb75753df0b4bd82d,0xdf5335b3082e0b70,0x552b5253df71b853,0x77221e50f2df0500,0x3df774b57b7b4b4b,0x653df1b1b5516f85,0x1e51b225753df0e5,0x832df1b4b57b7b77,0x225116e51b0b0b77,0xb4b2b4b112b1e755,0x511b1953df1e54b2,0x5e11e01e11e5151,0xf55a53df5e05e41e,0x5dfdd9a072b0271d,0x70115df2b72b7001,0xe42b0e4199a2b78,0x2e1227b112b42b2b,0xb9523b3b0e1c53df,0x79aa92b2bae82df2,0xb76670330750e22b,0x552b9b2b9b2b50b0,0x2ba2b90b0b5f53df,0x3ba404b024df33ba,0x66cf0b044bc24df8,0xb0e20b7660baa0b,0xb0b00b0e30b077,0xb0b6b6f1df7c066,0x520b0094df0371df,0xdf0194df0522b031,0xb85465df032b15f3,0x520b01b0522c1df0,0x6b01b052824df080,0x24df0514b0b35df5,0x12b515b0e22e14bd,0x2b3b663b0b1b1b0b,0x2b6f3df15b0e26e1,0xdf555b624df885b1,0x5565df62e12bb24,0x663b337c6400b01b,0x77663df0e2863df7,0xb000b03b0e33b0,0x763df3b3b7c3b066,0x1b05665df3bba2df,0x305765df3b400b0,0xb0b4b724df60b00b,0xdf0e2d63df79aa90,0xb0b0660033077c63,0x93390b0b7f1df9b0,0x77f63df0e2273df7,0x9b0b009b06600330,0x1102b9a01108f1df,0xb2b5a3b7522b9a0,0x14f3dfa294dfa0b,0xdf033b03b0b873df,0xdf00adc0dd9a02a4,0xb0b3b28f9a00bcb4,0xbbb4df050b5b0b3,0xb3b28f3b660e0b0,0x2b9a0101100b3b0b,0x9a0fb4df030d4df0,0xb0b660b1d4df883b,0x3b3b0e0b3be30df3,0x4df1bb04df61ba9a,0xdf2b9a2b773df4d1,0x2252b1b4b6b9a514,0xf3b663b2b2b01105,0x3b3b1e2b1b2b2b84,0xb5b110b5220b2b0b,0xb0b2b84f3b660e0,0x1102b222b880b2b,0xce14df1b1b4c2b2b,0x3df2b2b82b82b2b4,0x2588f2fa73df4c97,0x50d2b2b5b115b2b2,0x82b82b2b0df14df5,0x7b1b401e97b49c9c,0x93b89941baa440e8,0x307227003baa408a,0xb3b0e4a33a900903,0xdffb997c0b0fb343,0xb3b90ba63ba0bd73,0xb90b330b90e390e0,0xb0b2b3c283df0b90,0xd4df06a62df0bfb0,0x85f0b3b97c0300b2,0x1b483df030bdcb9f,0xb960690b0bfb90b9,0x90b93b383df0b660,0xb3b0b37f0b0b2b0b,0xf04b4bfb0b91bfb1,0xdf1b7c0d73df483d,0x2baa99575df7c183,0x7c3c0df283df991e,0x671df383df1b7c1b,0x1b0b2baa61e94b0b,0xb99a22df1b1b0b1b,0x98a91ba614df91b0,0x30722766dc33468a,0x41b0e4a33a900903,0x4683df44583df4ec,0x9c922a522b9a0110,0xdf659a0ba3ba2b9a,0x9a0a909a900a5f2,0xa0110dd9add00a3b,0x2a9a3ba8a9a900a9,0x9a92]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5:=[[w39,w1,w4,w3,w0,w26,w2],[w39,w1,w17,w3,w0,w2],[w39,w1,w14,w3,w0,w2],[w39,w4,w280,w3,w0,w2],[w39,w4,w203,w3,w0,w2],[w39,w4,w3,w0,w113,w2],[w195,w4,w3,w0,w2],[w229,w1,w4,w3,w0,w2],[w88,w1,w4,w11,w3,w0,w2],[w88,w1,w4,w9,w3,w0],[w88,w1,w4,w3,w8,w0],[w88,w1,w4,w3,w0,w15,w2],[w88,w4,w3,w20,w0,w2],[w88,w4,w3,w0,w35,w2],[w320,w4,w3,w0,w2],[w69,w424,w1,w4,w0,w2],[w69,w231,w1,w4,w0,w2],[w69,w1,w4,w3,w8,w0,w2],[w69,w1,w4,w8,w0,w2],[w69,w1,w4,w0,w363,w2],[w69,w1,w4,w0,w15,w2],[w69,w1,w6,w0,w2],[w69,w4,w20,w0,w2],[w631,w1,w4,w3,w0,w2],[w409,w1,w4,w3,w0,w2],[w267,w1,w4,w3,w0,w2],[w84,w413,w1,w4,w3,w0,w2],[w84,w169,w1,w4,w3,w0,w2],[w84,w1,w4,w9,w3,w0,w2],[w84,w1,w4,w3,w814,w0,w2],[w84,w1,w4,w3,w0,w15,w2],[w84,w1,w3,w6,w0,w2],[w84,w4,w3,w20,w0,w2],[w84,w4,w3,w0,w35,w2],[w412,w1,w4,w3,w0,w2],[w82,w1,w4,w11,w3,w0,w2],[w82,w1,w4,w3,w0,w15,w2],[w82,w1,w3,w6,w0,w2],[w82,w4,w3,w20,w0,w2],[w82,w4,w3,w0,w35,w2],[w25,w1,w4,w31,w3,w0,w2],[w25,w1,w4,w9,w0,w15,w2],[w25,w1,w4,w3,w48,w0,w2],[w25,w1,w4,w3,w0,w23,w2],[w25,w1,w4,w3,w0,w61,w2],[w25,w1,w4,w3,w0,w50,w2],[w25,w1,w4,w3,w0,w26,w2],[w25,w1,w36,w3,w0,w2],[w25,w1,w9,w3,w93,w0,w2],[w25,w1,w9,w6,w0,w2],[w25,w1,w3,w40,w0,w2],[w25,w1,w3,w10,w0],[w25,w1,w3,w10,w0,w2],[w25,w1,w3,w6,w8,w0,w2],[w25,w4,w9,w3,w151,w0,w2],[w25,w4,w9,w3,w0,w35,w2],[w25,w4,w3,w20,w8,w0,w2],[w25,w20,w6,w0,w2],[w62,w4,w36,w3,w0,w2],[w62,w4,w11,w3,w0,w2],[w62,w4,w9,w3,w0,w2],[w62,w4,w3,w8,w0,w2],[w62,w3,w6,w0,w2],[w322,w4,w3,w8,w0,w2],[w98,w1,w4,w3,w0,w2],[w169,w1,w4,w3,w0,w2],[w154,w1,w4,w3,w0,w2],[w59,w4,w85,w3,w0,w2],[w59,w4,w78,w3,w0,w2],[w59,w4,w9,w0,w2],[w59,w4,w3,w8,w0,w2],[w59,w4,w3,w0,w111,w2],[w59,w3,w6,w0,w2],[w197,w1,w3,w8,w0,w2],[w424,w1,w4,w3,w0,w2],[w652,w1,w4,w3,w0,w2],[w231,w1,w4,w3,w0,w2],[w425,w1,w4,w3,w0,w2],[w102,w4,w3,w20,w8,w0,w2],[w657,w1,w4,w3,w48,w0,w2],[w659,w1,w83,w4,w3,w0,w2],[w232,w1,w4,w3,w8,w0,w2],[w232,w1,w4,w3,w0,w2,w16],[w661,w1,w4,w3,w8,w0,w2],[w662,w1,w4,w3,w0,w2],[w198,w1,w4,w3,w0,w114,w2],[w198,w4,w3,w20,w8,w0,w2],[w198,w4,w3,w0,w297,w2],[w52,w1,w4,w31,w3,w0,w2],[w52,w1,w4,w9,w0,w15,w2],[w52,w1,w4,w3,w48,w0,w2],[w52,w1,w4,w3,w0,w23,w2],[w52,w1,w4,w3,w0,w61,w2],[w52,w1,w4,w3,w0,w50,w2],[w52,w1,w4,w3,w0,w26,w2],[w52,w4,w11,w3,w20,w0,w2],[w52,w4,w9,w3,w151,w0,w2],[w52,w4,w9,w3,w20,w0,w2],[w52,w4,w9,w3,w0,w35,w2],[w52,w4,w3,w20,w8,w0,w2],[w108,w1,w4,w31,w3,w0,w2],[w108,w1,w4,w3,w54,w0,w2],[w665,w1,w4,w3,w0,w23,w2],[w428,w4,w3,w8,w0,w2],[w666,w1,w4,w3,w0,w61,w2],[w38,w1,w4,w3,w0,w23,w2],[w38,w22,w4,w3,w0,w2],[w38,w60,w3,w0,w2],[w38,w4,w9,w0,w2],[w38,w4,w3,w8,w0,w2],[w38,w4,w3,w0,w23,w2],[w38,w4,w3,w0,w15,w2],[w38,w17,w3,w0,w2],[w671,w1,w4,w3,w0,w50,w2],[w672,w1,w4,w3,w0,w26,w2],[w33,w1,w4,w106,w3,w0,w2],[w33,w1,w4,w11,w0,w15,w2],[w33,w1,w4,w31,w3,w0,w2],[w33,w1,w4,w73,w3,w0,w2],[w33,w1,w4,w9,w3,w8,w0],[w33,w1,w4,w9,w0,w15,w2],[w33,w1,w4,w3,w48,w0,w2],[w33,w1,w4,w3,w0,w23,w2],[w33,w1,w4,w3,w0,w61,w2],[w33,w1,w4,w3,w0,w50],[w33,w1,w4,w3,w0,w50,w2],[w33,w1,w4,w3,w0,w26,w2],[w33,w4,w65,w11,w3,w0,w2],[w33,w4,w65,w9,w3,w0,w2],[w33,w4,w65,w3,w8,w0,w2],[w33,w4,w11,w3,w241,w0,w2],[w33,w4,w11,w3,w20,w0,w2],[w33,w4,w11,w3,w0,w35,w2],[w33,w4,w9,w3,w151,w0,w2],[w33,w4,w9,w3,w20,w0,w2],[w33,w4,w9,w3,w0,w35,w2],[w33,w4,w3,w20,w8,w0,w2],[w673,w4,w3,w0,w15,w2],[w155,w4,w11,w3,w0,w2],[w155,w4,w3,w0,w15,w2],[w325,w4,w3,w0,w15,w2],[w170,w4,w11,w3,w0,w2],[w170,w4,w3,w0,w15,w2],[w1,w120,w4,w3,w0,w2],[w1,w22,w4,w17,w3,w0,w2],[w1,w22,w4,w3,w0,w23,w2],[w1,w22,w4,w3,w0,w2,w117],[w1,w22,w17,w3,w0,w2],[w1,w83,w4,w461,w3,w0,w2],[w1,w83,w4,w11,w3,w0,w2],[w1,w83,w4,w9,w3,w0,w2],[w1,w83,w4,w3,w8,w0],[w1,w83,w4,w3,w8,w0,w2],[w1,w83,w4,w3,w0,w47,w2],[w1,w678,w4,w3,w0,w2],[w1,w273,w4,w3,w0,w2],[w1,w89,w4,w14,w3,w0,w2],[w1,w89,w4,w31,w3,w0,w2],[w1,w89,w14,w3,w0,w2],[w1,w275,w95,w4,w3,w0,w2],[w1,w275,w4,w3,w0,w2],[w1,w681,w4,w3,w0,w2],[w1,w129,w4,w3,w0,w2,w881],[w1,w129,w4,w3,w0,w2,w126],[w1,w129,w4,w3,w0,w2,w16],[w1,w682,w4,w3,w0,w2],[w1,w683,w4,w3,w0,w2],[w1,w685,w4,w3,w0,w2],[w1,w686,w4,w3,w0,w2],[w1,w95,w4,w762,w3,w0,w2],[w1,w95,w4,w3,w8,w0,w2],[w1,w95,w4,w3,w0,w218,w2],[w1,w95,w4,w3,w0,w47,w2],[w1,w95,w4,w6,w0,w2],[w1,w687,w4,w3,w0,w2],[w1,w328,w4,w3,w0,w2],[w1,w276,w4,w3,w8,w0,w2],[w1,w278,w4,w9,w3,w0,w2],[w1,w330,w4,w11,w3,w0,w2],[w1,w104,w3,w6,w8,w0,w2],[w1,w331,w4,w3,w0,w35,w2],[w1,w701,w4,w3,w48,w0,w2],[w1,w435,w4,w36,w3,w0,w2],[w1,w130,w4,w3,w8,w0,w2],[w1,w130,w4,w3,w0,w35,w2],[w1,w130,w4,w3,w0,w2,w118],[w1,w130,w4,w3,w0,w2,w16],[w1,w703,w4,w3,w8,w0,w2],[w1,w704,w4,w3,w0,w2],[w1,w146,w4,w3,w0,w114,w2],[w1,w146,w3,w6,w8,w0,w2],[w1,w146,w3,w0,w248,w2],[w1,w28,w4,w31,w3,w0,w2],[w1,w28,w4,w9,w0,w15,w2],[w1,w28,w4,w3,w48,w0,w2],[w1,w28,w4,w3,w0,w23,w2],[w1,w28,w4,w3,w0,w61,w2],[w1,w28,w4,w3,w0,w50,w2],[w1,w28,w4,w3,w0,w26,w2],[w1,w28,w17,w3,w0,w2],[w1,w28,w14,w3,w0,w2],[w1,w28,w173,w3,w0,w2],[w1,w28,w132,w3,w0,w2],[w1,w28,w11,w3,w6,w0,w2],[w1,w28,w11,w3,w0,w2,w126],[w1,w28,w9,w3,w93,w0,w2],[w1,w28,w9,w3,w6,w0,w2],[w1,w28,w9,w3,w0,w47,w2],[w1,w28,w9,w6,w0,w2],[w1,w28,w3,w40,w6,w0,w2],[w1,w28,w3,w124,w0,w2],[w1,w28,w3,w10,w6,w0],[w1,w28,w3,w10,w6,w0,w2],[w1,w28,w3,w93,w0,w2],[w1,w28,w3,w6,w8,w0,w2],[w1,w28,w3,w0,w248,w2],[w1,w28,w3,w0,w249,w2],[w1,w28,w6,w0,w15,w2],[w1,w333,w3,w0,w180,w2],[w1,w13,w4,w31,w3,w0,w2],[w1,w13,w4,w3,w54,w0,w2],[w1,w13,w14,w3,w0,w2],[w1,w13,w11,w3,w0,w2],[w1,w13,w31,w3,w0,w2],[w1,w13,w9,w3,w0,w2],[w1,w13,w3,w54,w0,w2],[w1,w13,w3,w8,w0,w2],[w1,w13,w3,w0,w15,w2],[w1,w131,w4,w3,w0,w35,w2],[w1,w131,w3,w6,w0,w2],[w1,w131,w3,w0,w47,w2],[w1,w711,w3,w0,w113,w2],[w1,w437,w4,w3,w0,w23,w2],[w1,w712,w3,w8,w0,w2],[w1,w438,w4,w3,w0,w61,w2],[w1,w60,w4,w3,w0,w23,w2],[w1,w60,w17,w3,w0,w2],[w1,w60,w3,w8,w0,w2],[w1,w60,w3,w0,w23,w2],[w1,w60,w3,w0,w15,w2],[w1,w715,w3,w8,w0,w2],[w1,w157,w11,w3,w0,w2],[w1,w157,w9,w3,w0,w2],[w1,w157,w3,w8,w0,w2],[w1,w443,w4,w3,w0,w50,w2],[w1,w444,w4,w3,w0,w26,w2],[w1,w19,w4,w31,w3,w0,w2],[w1,w19,w4,w9,w3,w8,w0],[w1,w19,w4,w9,w3,w0,w26],[w1,w19,w4,w9,w0,w15],[w1,w19,w4,w9,w0,w15,w2],[w1,w19,w4,w3,w48,w0],[w1,w19,w4,w3,w48,w0,w2],[w1,w19,w4,w3,w0,w23,w2],[w1,w19,w4,w3,w0,w61,w2],[w1,w19,w4,w3,w0,w50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelN true s17_T 6 s17_d_6_5 := levelStep_fast (nl := 1360) (nx := s17_x_5) (decHints s17_P 4167 [0xb222b2b1b9a3b38a,0x2b404df884c01102,0x2b1b2b2b1b2b4c1e,0xb222b554c783df2b,0xe2b9c880d5b115b2,0xb52b52b2b1b2b0d1,0x93b2b4b0e2b4b2b2,0x444b2b4b2b4b2b1e,0x3b2b0e42b0e466aa,0xa4b2b4b2b441e944,0xe43b443b667b2ba,0xb7b7b993b3b0e43b,0xaa44233df1b2b2b1,0xb2b4b663b3b9943b,0x9983df44963df4b2,0xa83df3b3b883df1e,0x2b4b0b880b2b444b,0xb4b83df4840b2b4b,0xdc334080b80b43,0x83df900903307227,0xbec480e4b04df66d,0x9b09b3b04093df40,0x333b90e39550b0b9,0x3df3b3b9c93df93b,0xb2b3be93df0e3bd9,0x3df0b0b3b3b8c8c2,0x663b960695c0df89,0xe0b90b93bf93df0b,0xdf0b0b14f0b0b2b0,0xf893df91b3b33d83,0x3b3b04b4b3bb93d,0xdf991e2b99aa3b9b,0x3df3b9b1b1b3bd93,0x993b1baa4b4b3bf9,0xfb22df1b2b2b1b1b,0x3b1b0b0b993be93d,0x5e11e05e41e01e1,0x771df3b3b0a3df5e,0x179149006b2e06b0,0x502a3df556b0071,0xf00af3df503b3b0e,0x1179149005008f3d,0xb006b55f8a3df6b7,0x3dfba3df0b01b053,0x3df3bba3df1010aa,0x49496b07a3df05aa,0xe06b1e56b551717,0x8f3df06b06b2e01c,0x56a3df0017174919,0x100b0e030e055f5,0xf00171741199f3df,0xdf6e075e01519a3d,0x41441417e4114af3,0xe0a71df55aa3df14,0xbba3df02fe15e015,0x2213312b71df3b3,0xb70070220e04b221,0x12b2e12b5f3df665,0x7002baa404b14b0e,0xfa3df90090330722,0x2b0e44b444f3df66,0x20baa0b240b3df44,0xdf50e0b033072272,0xb51b3df0b0b3b2b3,0xb94b0b05b30b0b50,0xb3b8e3df63b3df72,0xd4df010b7572b0b0,0xdf72b3b94b0300b4,0xb030b10b6b3df7b3,0xc24c94b8b3014c94,0x2b03b3df4c0222b4,0x2b6e3df1b3df772b,0xb2b4c0e2b8b3df4c,0xb4c7b3df36f4c772,0x3df4b4b00aa551e2,0xdf2b3df99ebf4b4b,0x2b4b8b3df4c2b7e3,0xb721df0e4b994b4b,0x8e3df0b21e9aa3b3,0xb9984f1e4b0b4b4c,0x1c722722133120b3,0x6bb3df7007031300,0x11411dc411fc3df6,0x3f1df501db3df16b,0xf30b62df572b94b0,0x2b30df94b533bb3d,0x751b3df52b050052,0xe2bfb3dfb30df2b7,0xdf7752b2bb30df1,0xe71df552b55c9fb3,0x93b2b3df4b4b00aa,0xb4bfb3dfb30df2b9,0x821df4b994b4b0e2,0xb0baaf71df3b4b4b,0x4b4bb30df994b4b0,0xf0e4b633df4b2b2b,0xb4b081df3b99240d,0xa03a4df076d4df04,0xf30415df72ac3df9,0xa3df390f8c11db3d,0xfbbca3df78d4df74,0xb70615df6b72eb3d,0xf3277c3df9b3df71,0x3df7875b3df85a3d,0x1b79a3df327144ab,0xd2749a1b4dbb3df7,0x7876b3df80715df4,0xe278c3df9acb3df,0x51655df10e50c0c5,0x2bbc3df11aa2e51b,0x56b51c3df227711,0x1144712bcc3df0e,0xe4557b3df5450055,0x8c3df452c41142c0,0x112e2b422441143f,0x6b74742b0e4a2b4a,0x26e1df6b2216b417,0x52b52b52b414140e,0xe42b2e41e142b52b,0x146f4414141442b2,0xf231df6c3df3c3df,0x2b4a114e54224d1d,0x41456f4771e42b4a,0xdf555c3df226b6b1,0xdf1b3df7aa3df181,0x3df26b47f12b4dc3,0x9ac44bcc3df0e05c,0x1532dfaac144b2b1,0xdc3df2b3df9ba3df,0x2b112b1c21df114b,0xdf2e2b8b3df2e2b1,0xdfce1921df5e1fb3,0x922b281df2c2cdc3,0x21229c2e20e2b92b,0xb3b0b1e129c2223f,0xb93c90b0b11220b3,0x10b1127b0b121210,0xb11c62df0b3b0b0e,0x1212113b3b93b910,0xb1e17d3df1127b5b,0xe10b5b6d3df0b13,0x3df0b93b913b115b,0x15b10b24b20b6b8d,0xe10b0b3b0b3b0e0b,0x1e12125e2b1e22b2,0x21e17d3df11ac0df,0x581df2c2c8d3df7e,0x20b6b9d3df0b93b9,0xb3b0e0b15b10b27b,0xe00e3df20b0b3b0,0x78b0e0ed3df725b,0xd3df733706b0e38b,0x8b5b5bfb9b3df66b,0x4c8bfb2e3dffb84f,0x8bf03df0e8bfd3df,0xdfdd3df6b6b143df,0xe25e3df79aa9d32,0xb0b7756657033075,0xf3b8e3df3b7e3df0,0x72aa250b50b56e3d,0x670330750e29e3df,0xbbe3df53b0b66576,0xf55ae3df3bce3df3,0x2b01492b91e5013d,0xdf4e01022001e22b,0xe0106f2df3b3bee3,0x1e22b2b01492b910,0x3df01010e0220200,0x4a2df65f2f3dfee,0x3b003b113b12e010,0x16c16c3e05e3b0e0,0x3b13e013b3b16c3b,0x2df3f3df3b93b93e,0x1e3b101024b24ba0,0x2b2b0177f1e3b77f,0x14e03e2002b949,0x10065f3b3b0f3df,0x1002005e2b1e20e,0xf2c2c3f3df7e215e,0xa2b44fcb5757558b,0x6b1e56b551010a2b,0xb4e00b072279339,0x32000b2e0da3df66,0x6b3310721277423,0x41ca3df666b0770e,0x93396b116b16b1e1,0xb880b2e0507227,0xdf00af3df0503b1e,0x27742332005009f3,0xb880b0053310721,0x5151142e14410660,0x400a3df51cc0df11,0x4433ba944a563df3,0x40403084040401b0,0x72279aa94040301b,0xf0b0b3e406600330,0x3df383dfa91b293d,0x1b0e0b4b0b1b1bf9,0x2df0e1b3b0bc83df,0xa4df03ed4df09992,0x1b093dfff3df9a04,0x5c0b63df33b893df,0x1b4649993dfbb9b9,0xd83df61b944a93df,0x9ae83df9ab93df1b,0xb9c93df0e04fb0e0,0x3df3b3bd93df0e03,0x2df632dfae93dfb8,0x39b01baf93dfa9c2,0x3104df99b05a4df0,0x9304df9b330a63df,0xb493dfaf73df1b9b,0x2b7b2b7b3b93b991,0xe3b1b1e3b9bf01b0,0xf1ba649944a431b1,0x5b4b0e044949493d,0xb1bfba44a1e04b5b,0x91e042b47b593df1,0x1e0443b4504df984,0x7b887b1e01e7b404,0xe7b887b0e07b002e,0xe3b81b81bbbf6e02,0xb1b6c1e05e3b1e01,0x3b3e01e3b6c3b5b1,0x2b7b2b7b493b92e,0x983b3b0e81e3b404,0x904df393df1b491b,0xb2e01b02b7b2b7b0,0x8843b83b1b1e03b1,0xb447b04dc9494400,0x3b41b00404040e02,0x2e2b882b1e01e2b4,0xdf6e02e2b882b1e0,0x98a944a81b81b042,0xb594df0694df09a0,0x52df583df30b89a0,0xe94df07a4df09408,0x95c0114df9ae73df,0xa0bba4df463df30b,0xdf43b6b4df4cb649,0x3df363b683df3e04,0xf73df1b9a4a33956,0xc089083df89aa009,0xa88334d4d41b9a47,0xa1b0e4730df4a0e3,0x9aa339f30df4a1b4,0xa4e04df9a7c3891b,0xb0e07ba66c7ba7b,0x3df0bfb283df0e09,0xb3b0e03b90e0bc73,0x2df732dfa833df43,0x4961ba383dfa96d2,0xe41b42b445ec4dc9,0x93c94661b41b41b1,0xb0b0b52b0b0b3c0b,0xb314dfab660e0b1,0x52b5ececdc91b90e,0xb0e0b1b0b314df2b,0x4504dc9491b662e1,0x61b00404040e02b4,0x72b76b3c4b94b946,0xe6b1b1bab0e6b2b,0x96b1b1b730dfab66,0x1b71b1b1c1c4b94b,0xdf1b1b2b1b2b72b7,0x4df4e1b6b0e1b730,0x275df061b661b641,0x75dffb375df01b60,0x9033072271e1bfb4,0xa14dfdbdba00a933,0xf142dfb14df512df,0xa5bafb4c5b5b9c3d,0xb40db7228b8b228b,0xb614dfa1b69a1baf,0x6fb6714dfa1bafb1,0x4c5b5b0d3df0e0a6,0x4df4c88ef3df1e0,0x8b22ed3df4c1b1bf,0x1b814df2b112b1e0,0x24b4c04c00db4c1b,0xa0b03b5e4df03ba7,0xf1dfcb0303303b3b,0xa606a0b0ba0b0baa,0xb6a693ba0e0b663b,0xb6b3b227b2b0b3b0,0x72b4b2b4ba2a23b6,0xba66a92290330722,0x83b5ca6a62b4b2b4,0x66a9669033072278,0x72255225a3b0b0ba,0xdf1df003b30dd3ba,0xbf1df0d0d3d3df88,0x229e3df0d014df88,0x4df2b882b5b115b5,0x4df9b89c9c0d55f1,0x7cf1dfcb39390b52,0x9399b0e0b0330722,0x9b330b3e07227003,0x3df220b279b60b00,0x703b0039390b9be6,0xfc000b330b1e0722,0x3072273e439390e0,0x244fc40660a33a03,0x2200212004b11323,0x14b115b666b07700,0x3072271e4363614b,0x724b44a33a099003,0x524df3b0b1b0800b,0x336b226b6b8270b8,0x35df447fc774b3e4,0x4fc4bfc4b1e091fc,0x12004b0e12b32324,0x6600b880b022002,0x5c3b363614b14b11,0x880033072273b3b,0xcbea2dfd24df0660,0x4df08c2ba1014040,0x2baf53df60300b6e,0x102b10a53df02b50,0x4df1135271122510,0x3081010101b0123,0x28b10602b1028b1,0x1010301b10103081,0x330750e217a9a9,0xce2df30b0b1e1066,0x2de2df71b534df5b,0xf534df753df823df,0xb2e0b7b7b51b1b57,0x1e76b1b50be43df1,0x7208a4df033f4df0,0xdf31b1b15b0725df,0xb0b42f7905df01e2,0xb16170825df6b720,0xdf372834df153df1,0x2df372934df112e2,0xf253df1b5b61b73e,0x5b0925df1b72a34d,0x2b2b22e2b72b34df,0x1b8b22008b1e1028,0x152282272353df1b,0x22b52b2b51634df1,0xe5225e2df152e128,0x22b4455722822121,0x3df0b220b0e3120b,0x22b440b152721245,0x28212552250e3125,0xd18b8b0e04d0df17,0x70e0982df2953df2,0x6b2c43df5151e055,0x506c6c4b4b2c551b,0xdf1e5111f2df5005,0xe5eb1b1b11b1fb34,0x8b722f2df06e2df1,0xb1022b2b0b10f81,0x72553df0b0e20b00,0x2b2b12b2b52720b1,0x2dfeb7e2df1eb112,0x11eb223f2df2ebfe,0xdf4bf25255d0df12,0xeb4f2df0f2df78e2,0xb2b0e51eb75653df,0x172550e250051022,0x279e2df70e2824af,0x22b51b22bf1753df,0x50b743df20b220b1,0x1c221c122b727212,0x811b211b1b053df2,0xe11c4b1ec1c551e2,0x853df1cf43df11c0,0xb1a34df18b117711,0x4df282e54b882b82,0x58550e8812df88c3,0xdf709a4df0364f08,0x320cd2df3d7f7154,0xd55d2df7fbf754f,0x155884b7b4b7b52b,0x252882dd2df5b50e,0xfb02dffbf334df52,0xb0e56b57757887d7,0x80e6b76b74b7b4b7,0x44dff62df550e6b8,0x4df4b7b4b7b6b882,0x7f7054df7063df64,0xb886b8832f744dfd,0x44df88f62df556b6,0x7bc4f444df242df3,0x757ac56c6c4b7b4b,0xb5342df6b886b4e5,0x944df342df0e51b1,0xb4b7b163df454df5,0xbf7bd2df554df4b7,0xfa44df1e8403df7f,0x5c44df6b886b442d,0x757554b7b4b7b6b5,0x944df6b1b1b6b0e5,0xc4b887b8550e80e5,0xe8244df1c7871c1,0x54df1b0e81b1b86b,0x2df42b6ba9855883,0x22b2b12b5252b7d,0xf121770e25220051,0xb0e50e21b2157d0d,0x7743df20b220b122,0xb7b7b5250b20b127,0x7b84b887b82b0e82,0x816b1120e10e7b1b,0xf8581b1b8111b1b1,0xf5b2e13df1b0135d,0x54b7b4b7b71b954d,0x51b556b01b057575,0x4df2132e2df31b1e,0xb1b2617041f711a5,0x2b5b2b1717d54df5,0x22e010e04b117b8b,0x70105b1b1b8b211,0xe0151b54df78170e,0x57554b7b4b7b1010,0x7b8550e855101017,0x71b70d54df4b7b4b,0x8815853e05b1b1,0x5b71711014b117b,0x7b1511b00101010e,0x41b46b575755a7ba,0x6b7a4a41b1e51b55,0xdf556b0e486b42b7,0x75744a4a44844072,0xb0e46b886b41e545,0x75755a2ba2b45441,0x38550e85541b46b5,0x1b71964df126c2df,0x1078a64df20925df,0xb672d13dff94df07,0xcf151074df174f5,0xb51174df505df5b1,0x111b13b190f615b5,0xb1190f1190f110e3,0x1722df11274df111,0x1b1b1e33df30315b,0x232323316b16b446,0x666b126b12110b0b,0x35df6b17223276b1,0x4df2007e13df1b01,0xf13df85c2df37247,0x721574df533df087,0x33111b14dc30df4d,0x674df1123232884d,0x6621b121b0e1]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6:=[[w1,w19,w4,w3,w0,w50,w2],[w1,w19,w4,w3,w0,w26,w2],[w1,w19,w234,w3,w0],[w1,w19,w17,w3,w0,w2],[w1,w19,w14,w3,w0,w2],[w1,w19,w173,w3,w0,w2],[w1,w19,w132,w3,w0,w2],[w1,w19,w11,w3,w6,w0,w2],[w1,w19,w9,w3,w93,w0],[w1,w19,w9,w3,w93,w0,w2],[w1,w19,w9,w3,w6,w0],[w1,w19,w9,w3,w6,w0,w2],[w1,w19,w9,w3,w0,w47],[w1,w19,w9,w3,w0,w47,w2],[w1,w19,w9,w6,w0],[w1,w19,w9,w6,w0,w2],[w1,w19,w3,w40,w6,w0,w2],[w1,w19,w3,w124,w0,w2],[w1,w19,w3,w10,w6,w0],[w1,w19,w3,w10,w6,w0,w2],[w1,w19,w3,w93,w0,w2],[w1,w19,w3,w6,w8,w0,w2],[w1,w19,w3,w0,w248,w2],[w1,w19,w3,w0,w249,w2],[w1,w19,w6,w0,w15,w2],[w1,w717,w3,w0,w15,w2],[w1,w121,w11,w3,w0,w2],[w1,w121,w3,w0,w15,w2],[w1,w336,w3,w0,w15,w2],[w1,w337,w11,w3,w0,w2],[w1,w4,w720,w3,w0,w2],[w1,w4,w280,w3,w8,w0,w2],[w1,w4,w722,w3,w8,w0,w2],[w1,w4,w90,w3,w0,w2],[w1,w4,w122,w3,w0,w2],[w1,w4,w17,w9,w0,w2],[w1,w4,w17,w3,w8,w0,w2],[w1,w4,w17,w3,w0,w23,w2],[w1,w4,w17,w3,w0,w2,w117],[w1,w4,w17,w3,w0,w2,w16],[w1,w4,w201,w3,w8,w0,w2],[w1,w4,w36,w758,w3,w0,w2],[w1,w4,w36,w11,w3,w0,w2],[w1,w4,w36,w9,w3,w0],[w1,w4,w36,w9,w3,w0,w2],[w1,w4,w36,w3,w8,w0],[w1,w4,w36,w3,w8,w0,w2],[w1,w4,w36,w3,w0,w35,w2],[w1,w4,w36,w3,w0,w2],[w1,w4,w725,w3,w0,w2],[w1,w4,w202,w3,w0,w2],[w1,w4,w14,w3,w8,w0,w2],[w1,w4,w203,w9,w0,w2],[w1,w4,w203,w3,w8,w0,w2],[w1,w4,w172,w78,w3,w0,w2],[w1,w4,w172,w3,w0,w2],[w1,w4,w731,w3,w0,w2],[w1,w4,w732,w3,w0,w2],[w1,w4,w85,w78,w3,w0,w2],[w1,w4,w85,w760,w3,w0,w2],[w1,w4,w85,w3,w0,w111,w2],[w1,w4,w85,w3,w0,w35,w2],[w1,w4,w85,w3,w0,w2],[w1,w4,w85,w3,w0,w2,w299],[w1,w4,w85,w3,w0,w2,w118],[w1,w4,w85,w3,w0,w2,w882],[w1,w4,w85,w3,w0,w2,w16],[w1,w4,w85,w0,w15,w2],[w1,w4,w454,w3,w0,w2],[w1,w4,w204,w3,w0,w2],[w1,w4,w338,w3,w0,w2],[w1,w4,w339,w3,w0,w2],[w1,w4,w736,w3,w0,w2],[w1,w4,w737,w3,w0,w2],[w1,w4,w173,w3,w0,w2,w16],[w1,w4,w78,w761,w3,w0,w2],[w1,w4,w78,w3,w8,w0,w2],[w1,w4,w78,w3,w0,w111,w2],[w1,w4,w78,w3,w0,w35,w2],[w1,w4,w78,w3,w0,w161,w2],[w1,w4,w78,w3,w0,w2],[w1,w4,w78,w0,w15,w2],[w1,w4,w455,w3,w0,w2],[w1,w4,w132,w3,w8,w0,w2],[w1,w4,w174,w3,w0,w2],[w1,w4,w738,w3,w0,w2],[w1,w4,w342,w3,w8,w0,w2],[w1,w4,w105,w3,w8,w0,w2],[w1,w4,w105,w3,w0,w2,w16],[w1,w4,w147,w11,w3,w2],[w1,w4,w147,w9,w3,w0,w2],[w1,w4,w346,w3,w0,w2,w16],[w1,w4,w175,w11,w3,w0,w2],[w1,w4,w175,w9,w3,w0],[w1,w4,w205,w3,w8,w0,w2],[w1,w4,w205,w3,w0,w2,w16],[w1,w4,w281,w9,w0,w2],[w1,w4,w281,w3,w8,w0,w2],[w1,w4,w206,w9,w3,w0,w2],[w1,w4,w206,w3,w0,w2,w16],[w1,w4,w159,w11,w3,w0,w2],[w1,w4,w159,w9,w3,w0],[w1,w4,w159,w9,w3,w0,w2],[w1,w4,w159,w3,w8,w0,w2],[w1,w4,w347,w3,w8,w0,w2],[w1,w4,w65,w70,w0,w2],[w1,w4,w65,w3,w8,w0,w16],[w1,w4,w65,w3,w244,w0,w2],[w1,w4,w65,w3,w0,w110,w2],[w1,w4,w65,w3,w0,w23,w2],[w1,w4,w65,w3,w0,w26,w2],[w1,w4,w106,w3,w48,w0,w2],[w1,w4,w106,w3,w0,w297,w2],[w1,w4,w106,w3,w0,w35,w2],[w1,w4,w106,w3,w0,w114,w2],[w1,w4,w106,w0,w114,w2],[w1,w4,w106,w0,w15,w2],[w1,w4,w11,w465,w3,w0,w2],[w1,w4,w11,w3,w48,w0,w2],[w1,w4,w11,w3,w208,w0,w2],[w1,w4,w11,w3,w479,w0,w2],[w1,w4,w11,w3,w806,w0,w2],[w1,w4,w11,w3,w150,w0,w2],[w1,w4,w11,w3,w356,w0,w2],[w1,w4,w11,w3,w486,w0,w2],[w1,w4,w11,w3,w79,w0,w2],[w1,w4,w11,w3,w10,w0],[w1,w4,w11,w3,w10,w0,w2],[w1,w4,w11,w3,w8,w15,w2],[w1,w4,w11,w3,w0,w180,w2],[w1,w4,w11,w3,w0,w113,w2],[w1,w4,w11,w3,w0,w61,w2],[w1,w4,w11,w3,w0,w181,w2],[w1,w4,w11,w3,w0,w215,w2],[w1,w4,w11,w3,w0,w295,w2],[w1,w4,w11,w3,w0,w217,w2],[w1,w4,w11,w3,w0,w296,w2],[w1,w4,w11,w3,w0,w99,w2],[w1,w4,w11,w3,w0,w103,w2],[w1,w4,w11,w3,w0,w50,w2],[w1,w4,w11,w3,w181,w2],[w1,w4,w11,w3,w103,w2],[w1,w4,w11,w3,w35,w2,w16],[w1,w4,w11,w3,w153,w2],[w1,w4,w11,w3,w47,w2,w16],[w1,w4,w11,w3,w15,w2,w16],[w1,w4,w11,w133,w0,w2],[w1,w4,w11,w237,w0,w2],[w1,w4,w11,w148,w0,w2],[w1,w4,w11,w116,w0,w2],[w1,w4,w11,w68,w0,w2],[w1,w4,w11,w178,w0,w2],[w1,w4,w11,w152,w0,w2],[w1,w4,w11,w77,w0,w2],[w1,w4,w11,w0,w114,w2],[w1,w4,w11,w0,w15,w2],[w1,w4,w463,w3,w0,w180,w2],[w1,w4,w31,w3,w54,w0,w2],[w1,w4,w31,w3,w8,w0,w2],[w1,w4,w31,w3,w0,w35,w2],[w1,w4,w31,w20,w0,w2],[w1,w4,w31,w0,w15,w2],[w1,w4,w766,w3,w0,w2],[w1,w4,w464,w3,w0,w2],[w1,w4,w767,w3,w0,w2],[w1,w4,w465,w3,w0,w2],[w1,w4,w466,w3,w0,w2],[w1,w4,w466,w133,w0,w2],[w1,w4,w768,w3,w0,w2],[w1,w4,w73,w9,w3,w0,w2],[w1,w4,w73,w3,w8,w2],[w1,w4,w73,w3,w0,w61,w2],[w1,w4,w73,w3,w0,w2],[w1,w4,w73,w237,w0,w2],[w1,w4,w73,w0,w15,w2],[w1,w4,w769,w3,w8,w0,w2],[w1,w4,w235,w3,w8,w0,w2],[w1,w4,w235,w0,w15,w2],[w1,w4,w771,w3,w8,w0,w2],[w1,w4,w283,w3,w8,w0,w2],[w1,w4,w283,w0,w15,w2],[w1,w4,w774,w3,w0,w99,w2],[w1,w4,w775,w3,w8,w0,w2],[w1,w4,w776,w3,w0,w103,w2],[w1,w4,w236,w3,w8,w0,w2],[w1,w4,w236,w3,w0,w2,w16],[w1,w4,w176,w3,w0,w35,w2],[w1,w4,w176,w3,w0,w2,w118],[w1,w4,w176,w3,w0,w2,w16],[w1,w4,w9,w3,w285,w0,w2],[w1,w4,w9,w3,w286,w0,w2],[w1,w4,w9,w3,w48,w0,w2],[w1,w4,w9,w3,w801,w0,w2],[w1,w4,w9,w3,w478,w0,w2],[w1,w4,w9,w3,w210,w0,w2],[w1,w4,w9,w3,w354,w0,w2],[w1,w4,w9,w3,w240,w0,w2],[w1,w4,w9,w3,w485,w0,w2],[w1,w4,w9,w3,w123,w0,w2],[w1,w4,w9,w3,w487,w0,w2],[w1,w4,w9,w3,w79,w0,w2],[w1,w4,w9,w3,w358,w0,w2],[w1,w4,w9,w3,w40,w0,w2],[w1,w4,w9,w3,w212,w0,w2],[w1,w4,w9,w3,w10,w0],[w1,w4,w9,w3,w10,w0,w2],[w1,w4,w9,w3,w8,w26,w2],[w1,w4,w9,w3,w0,w113,w2],[w1,w4,w9,w3,w0,w501,w2],[w1,w4,w9,w3,w0,w61,w2],[w1,w4,w9,w3,w0,w181,w2],[w1,w4,w9,w3,w0,w504,w2],[w1,w4,w9,w3,w0,w247,w2],[w1,w4,w9,w3,w0,w99],[w1,w4,w9,w3,w0,w99,w2],[w1,w4,w9,w3,w0,w103,w2],[w1,w4,w9,w3,w0,w136],[w1,w4,w9,w3,w0,w136,w2],[w1,w4,w9,w3,w0,w153,w2],[w1,w4,w9,w3,w0,w50,w2],[w1,w4,w9,w133,w0],[w1,w4,w9,w239,w0,w2],[w1,w4,w9,w54,w0,w2],[w1,w4,w9,w148,w0,w2],[w1,w4,w9,w149,w0,w2],[w1,w4,w9,w116,w0,w2],[w1,w4,w9,w68,w0,w2],[w1,w4,w9,w178,w0,w2],[w1,w4,w9,w289,w0,w2],[w1,w4,w9,w152,w0,w2],[w1,w4,w9,w40,w6,w0,w2],[w1,w4,w9,w77,w0,w2],[w1,w4,w9,w10,w6,w0],[w1,w4,w9,w10,w6,w0,w2],[w1,w4,w9,w135,w0,w2],[w1,w4,w9,w6,w8,w0,w2],[w1,w4,w9,w6,w0,w26,w2],[w1,w4,w9,w6,w0,w2],[w1,w4,w9,w0,w113,w2],[w1,w4,w9,w0,w111,w2],[w1,w4,w9,w0,w506,w2],[w1,w4,w9,w0,w114,w2],[w1,w4,w9,w0,w15,w2],[w1,w4,w9,w0,w249,w2],[w1,w4,w780,w0,w47,w2],[w1,w4,w70,w3,w0,w35,w2],[w1,w4,w70,w489,w0,w2],[w1,w4,w70,w20,w0,w2],[w1,w4,w70,w494,w0,w2],[w1,w4,w70,w6,w0,w2],[w1,w4,w70,w0,w35,w2],[w1,w4,w70,w0,w47,w2],[w1,w4,w70,w0,w15,w2],[w1,w4,w207,w0,w508,w2],[w1,w4,w207,w0,w15,w2],[w1,w4,w468,w0,w15,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelN true s17_T 6 s17_d_6_6 := levelStep_fast (nl := 1360) (nx := s17_x_5) (decHints s17_P 3587 [0x2774df23276c2df3,0x33df3870235df1b7,0x21e510cf72874dfc,0x51e12621e2b1e11e,0x21b22e2b1e15e21e,0xe2123df888b0110,0x64dfe64df1621b27,0xe12522b52b2b511d,0x44626210e20c8851,0x10e20b0b3326b22b,0x22b44116b1262272,0xb260e2223df53325,0x323df00ad0df1621,0x2213b15bab5b8b8b,0xe1eb0e15151eb5b1,0x65570e0a31df15b0,0x5b1152213b5b115b,0x15b15b11515151eb,0x5b615151e0341df1,0x23df1eb5b12213b1,0x274df111b15b115f,0xeb5651b6b20c1511,0x13b6c5b6cac5b5eb,0xeb5ac6cac6c8c3b1,0xb5eb57c2dfebeb11,0x2df5b174df5b0e5e,0x1df274df1f64dfd1,0xb4b4b2c51541df44,0xdf50707ac556c3b3,0x4df5511423df58c2,0x561eb1b1b1163f87,0x7491df55074df166,0x7523df9c2df2a2df,0xe2b81f1bf64df18b,0x170e20b0b26b0020,0xb2b12b2b6272116b,0xac2df2eb220e1522,0x20e1ebeb1623dfeb,0xdf0641df262566f1,0x2b2b5561eb752bc2,0x170e2723df525002,0xdf2760e21b2115af,0x61b2074df67f1823,0xe10e20c250b0b22b,0xf21c1b1b22b62720,0x274df1b12122043d,0x4b1ec1c661e21b11,0x2e1717a23df1c11c,0x4df774df118b1177,0x7171c14b113b1167,0x1b11b11b1e11b11c,0x70bbd0b3b4b0b166,0xe0b1b0b0b6b0b76b,0x3b0e0b974dfab660,0x1c71b71c1c4b3b4b,0xe1b0e0b1b0b974df,0x717014b113b1b662,0x661b00101010e05b,0xe41b6b76b7a4a41,0xa922b41b44ab666b,0xb221b21221b2e2a9,0xb11227887033021,0xb277b20b24b274b2,0x1b20202a9a922b27,0x7033021b221b2120,0xbd4fd74df1122788,0x45df06a9a9f82df8,0xe1b8b845df01b607,0xf5b2002733703301,0xc118c542df5b084d,0x11b1634df3e013b8,0x11b11d64dfe64df1,0xb28b10661611b300,0x5df6d74df21b2721,0x1b2741f21b28b005,0x21b28b011be74df2,0x28b102628b6f74df,0x34df10262184df28,0x6d74df21b2721b24,0x5df05219252ba2b,0x15b11c3df0e0b05a,0x55df1125b120c616,0xb3312323233f0e13,0x5df5215b10b0b155,0xf6b510303200c145,0x555df1b155df092d,0x60620b0b20b0b26b,0x1b0b0b5b0b0b6652,0xf0b50b62671b1b52,0x5a67b4b258a9bc3d,0xe2a9a9255584df6d,0x7033025225212252,0xb22b50b0b1122766,0xb262656554ba2a22,0x66703300e52b52b2,0xc26a9a99c526627,0x3055885755df2862,0x250b0b2662266203,0xe13b0b26271b25,0x15b1333b3b441001,0x11b15b13b3b0e16c,0x27b20b4b23b33616,0x90b684df8f2df018,0xb06be55df2727a9a,0xb42f0e0b000b330,0xb0e02727a9a90b,0xa9000b042f330b4e,0xb33102212e2a9,0x650b0b142f660b22,0xb784df8f2df5018,0xa9011e04b926ba0b,0x1e2a9a92b4b26b,0x1042f660b4e01022,0x54f660baf2df60e0,0x2df6526bfb1df0b0,0xb510003df660bbf,0x11330b103df542f6,0xa9a900cf2df0b2e0,0x660b4e01022001e2,0xa9591df0b001042f,0x165df0527273d0a9,0xf000b330b2e050e0,0x13da9a900500884d,0x101e1265df112727,0xdf10660233200533,0x4a0a02b042b51dd0,0xe427274742b42b0e,0x4df0990e04b33400,0xfed0df46d2df66a8,0x2212e2a9a94b84d,0x116b1220b770b033,0x700330112626a9a9,0x6b26b6b0e1233207,0x800b10925a2b262,0xb5a2df815010b1b,0x25a95c84df010586,0x2dfaaa84df6a2df8,0xe2a9a90b8684df9a,0xb880b1e022001,0xe0110b0b11330e01,0x6450e4a0a02b0111,0x3343050e45426264,0x56af406600b880b0,0xa9a95b301b20b254,0x8003305365df2626,0xe0dfd84df066008,0xb1e022001e2a9a9,0xcb0b0b0e01000b66,0x24b20b24b24b1010,0xb12992624b24b24b,0xb0b331232321120,0xbc05df0865df4b21,0x522624b24b5b0300,0xb126613b9904b3b0,0x2323211965df1125,0x6010105b1153b331,0x116c2e0434141010,0x661611b100116c3b,0x5df027b20b24b10,0x7bd05df09b0300be,0x6614aa140b894df0,0x155b331232321122,0x2820b510303205b1,0x3b5527b20b250b1b,0xb1b0b05b5b03b3e5,0xb20b9c1df56650b1,0xb27b27ba92827b27,0xb6b0172df61b2827,0x2df80f5b6be42df5,0xb462df1b0e0b1136,0x2df1b00b001001b0,0xbb01b1b6001b056,0xa0400680172dfbb6,0xf1df03b0a472df3b,0x4df903c0572df3b1,0x390b3c03672df1e,0xdf3b102df03b033c,0xe4140b994df33772,0xf4df5b7d35b21211,0x4df35b1e3d02df5a,0x2df0505d7d1df79,0xba94df872df555be,0xbb16b01bc52df30,0x1e1bd00e300e316b,0x4011972df510108,0x2df03b04a72df3b4,0x8bc3c03b72df3bc4,0xdf1b252df01b0038,0xd22bd3c991103c72,0xb2b99330e181bd1b,0xf594dfbcd42df882,0xb3c933df3883d72d,0xe72df0e6b88774b4,0x171e403e52df6b33,0x66b0e31b16b16b17,0x30b1e11e43383ab6,0xb221400ab660b0e,0xf72df0b334e1df3,0xe30b11aa0bb94df0,0x17494900082df0b0,0x56b0e36b16b16b17,0xb0e30b119983cbf5,0x2df119900282df0,0x33382df694df0e32,0xe30b17171e41438,0x331100482df0b50b,0x1001b0b352df30b,0xdf001b0062df3030,0xb30608680835bc34,0xbc0a05b664df01b0,0xddac3dfabd94df08,0x4dfddff3df0e0900,0x6a4df88dd001dd11,0x1b0803001dd8dd,0xe2302020a9a981b,0xa030b3306603300b,0x3300b1e302727a0,0x2744090930b33066,0x306603300b1e3027,0x2727abab090930b3,0x1b1b066036630330,0x1e3011070744a9a9,0xe430b3306603300b,0x31b16b1e16b17173,0x90e31b33ab666b0e,0x6b0ab0e6b0707a9a,0x1b0220366301b0e3,0x4df00306605b5b1b,0x630b0b114430bca,0xb30b0b30b660b36,0x744a9a930b3033ab,0x603300b1e3011272,0xe13e4ab0b30b3306,0xb33ab660b0e30b3,0xf30b331e144ab0b3,0xb01b0b30b1b0352d,0x34b101301001b301,0x11b001b01030770,0x19904304001b301b,0x3b4001b040302b40,0x88393c0430400443,0x26b4040600430400,0x6010106026b1010,0x700e3037eb3093b1,0x30bbc4dfa04003,0x30bcc4df0b00d4df,0xf903b00375eb03a0,0xb02f1df6030bad4d,0xdf6030bdd4df0b03,0xf705001e360392f1,0x4df0b050030bce4d,0x32e4140375030b1f,0xdf5b0e3566132121,0x35b33533a7f5b505,0x500642df0b00500e,0x303abf080122df81,0x222df815067b4df3,0x2df867b4df3040a0,0x80ac10033606032,0x36b080301b822df,0x4df036b0806b8eb4,0xb55fa2df0e4aa68b,0x1b431b43a3a38843,0x8594df3b40330303,0xb4df031b132df080,0x3881566112215b46,0x302031b131b130e2,0x1031b6b08086b503,0x1e41e31e41e100e3,0xb3631e1eb11e31e1,0x1e3e12df5b9b4df5,0x11eb5115007730e4,0x330e4631b0e38835,0x34140060e38831b1,0x330b0b35b0e1322,0x1007700aa1436330,0x1b0e3acf115df351,0xe1df0e131100aa63,0x49496300330b0b3e,0x11eb511500171734,0xe36bf0f715df6b35,0xb0e13113499631b0,0x3b363300330b0b33,0xb73df3b3e03b00cc,0xf0303b6c11013b3b,0x3699361b1b30422d,0x22df694df33b1311,0xf64df105001b0e35,0xe41462f1b125df05,0xdf0b351100171732,0x146300330b73f925,0xe1ebeb0e15b130e4,0xbb25df535331eb30,0x31eb05741df36355,0x11007730e4145635,0x31b0e3a5f235df35,0x35df03074df15030,0x1b0174df15061b35,0xe07003404141b53,0x30051f3011eb5115,0xbc53df3b660e31b3,0x3b3b1b003b01b0e3,0xc333df1b111b1b6c,0x32df1bf12df1b3b6,0x3b63b61b3b3b1e32,0x10e01b90f13113b,0xe03b6c1130e4660,0xb0b0e13113466004,0xe1301341e00e3bb0,0x1b34630030300b00,0x35b11274df1b1311,0x16b113b661e31b0e,0x665155b010151e15,0xdf01b0abf0305b51,0x3b0e03b00cc3be22,0x5b50b15df3b3b28f,0x3b0b1b1b0b3b05b5,0x3b0e0900cc3b3b66,0x5b55b5013b3b28f,0x3b663b0b1b1b0b3b,0xf3b5b3b0b15df5b5,0x150555b50e050028,0xdf55b0b1b1b0b100,0xb3b045b556656db4,0x55b50e070028f3b5,0xb0b1b1b0b3003505,0x6b3b56656db4df55,0xb53b3b0e0b3b0b3b,0xb0a33df1b5b51b51,0xb3b660e3b332df01,0x50e0b50b56b3b1b3,0xb3b5660e55b01b05,0xe05b51b50128f3b1,0x660e1b00300b00b0,0x71701c4b3b4b3b1b,0x1b001b01b01b0e01,0x1717034b113b166,0x1991661b0030100b,0x660030400b02b40]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_7:=[[w1,w4,w284,w0,w47,w2],[w1,w4,w350,w3,w0,w35,w2],[w1,w4,w160,w3,w0,w35,w2],[w1,w4,w160,w6,w0,w2],[w1,w4,w160,w0,w15,w2],[w1,w4,w3,w781,w0,w2],[w1,w4,w3,w782,w0,w2],[w1,w4,w3,w472,w0,w2],[w1,w4,w3,w285,w0,w2],[w1,w4,w3,w238,w8,w0,w2],[w1,w4,w3,w784,w8,w0,w2],[w1,w4,w3,w473,w0,w2],[w1,w4,w3,w286,w0,w2],[w1,w4,w3,w239,w8,w0,w2],[w1,w4,w3,w786,w8,w0,w2],[w1,w4,w3,w48,w8,w0],[w1,w4,w3,w48,w8,w0,w2],[w1,w4,w3,w48,w0,w2],[w1,w4,w3,w208,w0,w2],[w1,w4,w3,w54,w8,w0,w2],[w1,w4,w3,w475,w0,w2],[w1,w4,w3,w789,w0,w2],[w1,w4,w3,w790,w0,w2],[w1,w4,w3,w791,w0,w2],[w1,w4,w3,w287,w8,w0,w2],[w1,w4,w3,w792,w0,w2],[w1,w4,w3,w793,w0,w2],[w1,w4,w3,w795,w0,w2],[w1,w4,w3,w476,w0,w2],[w1,w4,w3,w796,w8,w0,w2],[w1,w4,w3,w148,w8,w0,w2],[w1,w4,w3,w148,w0,w2,w16],[w1,w4,w3,w799,w0,w2],[w1,w4,w3,w352,w0,w2],[w1,w4,w3,w149,w8,w0,w2],[w1,w4,w3,w802,w0,w2],[w1,w4,w3,w803,w0,w2],[w1,w4,w3,w353,w0,w2],[w1,w4,w3,w354,w0,w2],[w1,w4,w3,w809,w8,w0,w2],[w1,w4,w3,w116,w8,w0,w2],[w1,w4,w3,w116,w0,w2,w16],[w1,w4,w3,w481,w0,w2],[w1,w4,w3,w483,w0,w2],[w1,w4,w3,w211,w0,w2],[w1,w4,w3,w240,w0,w2],[w1,w4,w3,w68,w8,w0,w2],[w1,w4,w3,w355,w79,w0,w2],[w1,w4,w3,w355,w0,w2],[w1,w4,w3,w817,w0,w2],[w1,w4,w3,w123,w0,w2,w883],[w1,w4,w3,w123,w0,w2,w16],[w1,w4,w3,w177,w0,w2],[w1,w4,w3,w821,w0,w2],[w1,w4,w3,w486,w0,w2],[w1,w4,w3,w241,w124,w0,w2],[w1,w4,w3,w241,w0,w2,w300],[w1,w4,w3,w822,w0,w2],[w1,w4,w3,w487,w0,w2],[w1,w4,w3,w823,w8,w0,w2],[w1,w4,w3,w178,w8,w0,w2],[w1,w4,w3,w79,w8,w0],[w1,w4,w3,w79,w8,w0,w2],[w1,w4,w3,w79,w0,w137,w2],[w1,w4,w3,w357,w0,w2],[w1,w4,w3,w289,w0,w2],[w1,w4,w3,w151,w93,w0,w2],[w1,w4,w3,w151,w0,w26,w2],[w1,w4,w3,w152,w8,w0,w2],[w1,w4,w3,w290,w0,w2],[w1,w4,w3,w20,w8,w0,w16],[w1,w4,w3,w20,w244,w0,w2],[w1,w4,w3,w20,w0,w110,w2],[w1,w4,w3,w20,w0,w23,w2],[w1,w4,w3,w20,w0,w26,w2],[w1,w4,w3,w91,w10,w6,w0],[w1,w4,w3,w91,w10,w0],[w1,w4,w3,w91,w10,w0,w2],[w1,w4,w3,w91,w6,w0,w2],[w1,w4,w3,w91,w0,w2],[w1,w4,w3,w358,w0,w2],[w1,w4,w3,w827,w0,w2],[w1,w4,w3,w40,w10,w0],[w1,w4,w3,w40,w10,w0,w2],[w1,w4,w3,w40,w0,w2],[w1,w4,w3,w40,w0,w2,w884],[w1,w4,w3,w40,w0,w2,w16],[w1,w4,w3,w45,w6,w0,w2],[w1,w4,w3,w45,w0,w2],[w1,w4,w3,w491,w0,w2],[w1,w4,w3,w291,w0,w2],[w1,w4,w3,w829,w0,w2],[w1,w4,w3,w492,w0,w2],[w1,w4,w3,w124,w0,w2,w300],[w1,w4,w3,w124,w0,w2,w16],[w1,w4,w3,w125,w0,w2],[w1,w4,w3,w212,w0,w2],[w1,w4,w3,w242,w8,w0,w2],[w1,w4,w3,w77,w8,w0,w2],[w1,w4,w3,w10,w6,w8,w0],[w1,w4,w3,w10,w6,w0,w46],[w1,w4,w3,w10,w6,w0,w16],[w1,w4,w3,w10,w8,w0],[w1,w4,w3,w10,w8,w0,w2],[w1,w4,w3,w10,w0],[w1,w4,w3,w10,w0,w46],[w1,w4,w3,w10,w0,w46,w2],[w1,w4,w3,w10,w0,w2],[w1,w4,w3,w10,w0,w16],[w1,w4,w3,w109,w6,w0,w2],[w1,w4,w3,w109,w0,w2],[w1,w4,w3,w831,w0,w2],[w1,w4,w3,w93,w8,w0,w2],[w1,w4,w3,w93,w0,w26,w2],[w1,w4,w3,w135,w8,w0,w2],[w1,w4,w3,w214,w6,w0,w2],[w1,w4,w3,w214,w0,w2],[w1,w4,w3,w6,w8,w0,w2],[w1,w4,w3,w6,w8,w0,w16],[w1,w4,w3,w6,w292,w0,w2],[w1,w4,w3,w6,w244,w0,w2],[w1,w4,w3,w6,w0,w110,w2],[w1,w4,w3,w6,w0,w245,w2],[w1,w4,w3,w6,w0,w359,w2],[w1,w4,w3,w6,w0,w23,w2],[w1,w4,w3,w6,w0,w26,w2],[w1,w4,w3,w6,w0,w46,w2],[w1,w4,w3,w179,w0],[w1,w4,w3,w179,w0,w2],[w1,w4,w3,w8,w61,w2],[w1,w4,w3,w8,w103,w2],[w1,w4,w3,w8,w35,w16],[w1,w4,w3,w8,w153,w2],[w1,w4,w3,w8,w26,w2],[w1,w4,w3,w8,w15,w16],[w1,w4,w3,w0,w359,w2],[w1,w4,w3,w0,w845,w2],[w1,w4,w3,w0,w360,w2],[w1,w4,w3,w0,w499,w2],[w1,w4,w3,w0,w500,w2],[w1,w4,w3,w0,w847,w2],[w1,w4,w3,w0,w848,w2],[w1,w4,w3,w0,w849,w2],[w1,w4,w3,w0,w23,w2],[w1,w4,w3,w0,w23,w16],[w1,w4,w3,w0,w502,w2],[w1,w4,w3,w0,w850,w2],[w1,w4,w3,w0,w851,w2],[w1,w4,w3,w0,w61,w2],[w1,w4,w3,w0,w503,w2],[w1,w4,w3,w0,w852,w2],[w1,w4,w3,w0,w854,w2],[w1,w4,w3,w0,w855,w2],[w1,w4,w3,w0,w246,w2],[w1,w4,w3,w0,w294,w2],[w1,w4,w3,w0,w856,w2],[w1,w4,w3,w0,w111,w2],[w1,w4,w3,w0,w857,w2],[w1,w4,w3,w0,w858,w2],[w1,w4,w3,w0,w361,w2],[w1,w4,w3,w0,w362,w2],[w1,w4,w3,w0,w859,w2],[w1,w4,w3,w0,w363,w2],[w1,w4,w3,w0,w505,w2],[w1,w4,w3,w0,w862,w2],[w1,w4,w3,w0,w864,w2],[w1,w4,w3,w0,w99,w16],[w1,w4,w3,w0,w865,w2],[w1,w4,w3,w0,w866,w2],[w1,w4,w3,w0,w867,w2],[w1,w4,w3,w0,w218,w2],[w1,w4,w3,w0,w868,w2],[w1,w4,w3,w0,w136,w2],[w1,w4,w3,w0,w136,w16],[w1,w4,w3,w0,w870,w2],[w1,w4,w3,w0,w871,w2],[w1,w4,w3,w0,w872,w2],[w1,w4,w3,w0,w873,w2],[w1,w4,w3,w0,w161,w2],[w1,w4,w3,w0,w507,w2],[w1,w4,w3,w0,w50,w2],[w1,w4,w3,w0,w50,w16],[w1,w4,w3,w0,w298,w2],[w1,w4,w3,w0,w874,w2],[w1,w4,w3,w0,w876,w2],[w1,w4,w3,w0,w877,w2],[w1,w4,w3,w0,w26,w2],[w1,w4,w3,w0,w508,w2],[w1,w4,w3,w0,w878,w2],[w1,w4,w3,w0,w137,w2],[w1,w4,w3,w0,w510],[w1,w4,w3,w0,w510,w2],[w1,w4,w3,w0,w46,w2],[w1,w4,w48,w0,w15,w2],[w1,w4,w481,w68,w0,w2],[w1,w4,w211,w68,w0,w2],[w1,w4,w68,w8,w0,w2],[w1,w4,w79,w6,w0,w2],[w1,w4,w20,w6,w8,w0,w2],[w1,w4,w20,w6,w0,w2,w16],[w1,w4,w40,w77,w0,w2],[w1,w4,w40,w0,w15,w2],[w1,w4,w291,w6,w0,w2],[w1,w4,w125,w77,w0,w2],[w1,w4,w242,w8,w0,w2],[w1,w4,w77,w8,w0,w2],[w1,w4,w830,w0,w2],[w1,w4,w10,w0,w15],[w1,w4,w10,w0,w15,w2],[w1,w4,w6,w8,w0,w114,w2],[w1,w4,w6,w8,w0,w15,w2],[w1,w4,w6,w0,w23,w2],[w1,w4,w6,w0,w61,w2],[w1,w4,w6,w0,w216,w2],[w1,w4,w6,w0,w50,w2],[w1,w4,w6,w0,w26,w2],[w1,w4,w6,w0,w15,w2,w16],[w1,w234,w3,w0,w35,w2],[w1,w158,w11,w3,w0,w2],[w1,w158,w3,w0,w35,w2],[w1,w279,w3,w0,w2],[w1,w90,w17,w3,w0,w2],[w1,w200,w3,w0,w2],[w1,w17,w9,w0,w2],[w1,w17,w3,w8,w0,w2],[w1,w17,w3,w0,w23,w2],[w1,w17,w3,w0,w35,w2],[w1,w17,w3,w0,w2],[w1,w17,w3,w0,w2,w117],[w1,w17,w3,w0,w2,w118],[w1,w17,w3,w0,w2,w16],[w1,w201,w3,w8,w0,w2],[w1,w201,w3,w0,w2],[w1,w36,w14,w3,w0,w2],[w1,w36,w3,w6,w0,w2],[w1,w36,w3,w0,w47,w2],[w1,w14,w11,w3,w0,w2],[w1,w14,w31,w3,w0,w2],[w1,w14,w9,w3,w0,w2],[w1,w14,w3,w8,w0,w2],[w1,w14,w3,w0,w35,w2],[w1,w14,w3,w0,w2],[w1,w452,w3,w0,w2],[w1,w85,w3,w6,w0,w2],[w1,w78,w3,w6,w0,w2],[w1,w105,w3,w8,w0,w2],[w1,w105,w3,w0,w2,w16],[w1,w344,w3,w0,w2],[w1,w345,w3,w0,w2],[w1,w147,w3,w6,w0,w2],[w1,w175,w3,w6,w0,w2],[w272,w4,w11,w3,w0,w2],[w326,w4,w3,w0,w47,w2],[w128,w4,w11,w3,w0,w2],[w128,w4,w3,w0,w47,w2],[w676,w4,w3,w0,w47,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_7 : LevelN true s17_T 6 s17_d_6_7 := levelStep_fast (nl := 1360) (nx := s17_x_5) (decHints s17_P 5048 [0x551b51b0e5a4ba4b,0x1010255660e54040,0xf22df0bc0a05b510,0x3b3b045b56eb4df,0x51f50555b50e070,0x80183b66565b8830,0xa9a966003080305b,0x31b3202011202013,0x12727a0a03308803,0x330880331b330301,0x1127271344090934,0x33b331b333b00e30,0xf3b3b1c4df330880,0xdf3b09093b3bd53d,0x27278c8c3b3bc73,0x3b3b1b1b3b30303b,0xb301b34936630aa0,0xb301b34961c4df31,0x744a9a961c4df31,0x880331b330301107,0x707a9a952c4df330,0x1b30301e5313df50,0x1b317366302201b,0x1b31762c4df31b3,0x6b0b4462c4df31b2,0xb360630b0b30b0b3,0xb63601b30e0b66b,0x11272744a9a90bbb,0xb330660331b33030,0x830302727a9a90b0,0x1b30b0b300306608,0x20a0a014bb0b3600,0xf660b1e320201120,0xa0140b8c4df212d,0xb33202011202013a,0x20200909330b880,0x93497f660b1e3202,0x3202011202013090,0xb30b24b330b880b3,0x202020a9a95b531,0xa9a9140b550e0b2,0x55000b1e32020202,0x11202013a9a9140b,0xdf330b000b332020,0x20202011a9a912c3,0x30b30b3223700720,0xb94df31b30b30b30,0x7a0a0143035b535b,0x30b0e30b00e30070,0xa014702df660b0e,0xdf3303011070744a,0xdf5330b880b332e0,0x31b30b211df3691,0xb0e0b30302727a0a,0x727a0a00b0b3b0b3,0xb3b3b000b2e30302,0x1127271344a0a00,0x4df330b000b0e303,0xb2df4a0a0791dfec,0x6639009303027270,0xb30b30b3030b30b3,0xf3b3fb4df1d4df31,0x4df3030d4df6ec4d,0xe3007074409091d,0xf660b0e30b0e30b0,0xe6b070702024f1d,0x6b36b036b30243df,0x43f1df666b37736b,0x110707134409093,0xb35337af33500e3,0x3b3b57d4df330b88,0x413df50707550202,0xf415df35035301e5,0x1736630b880b5586,0xf31b30b3311df36b,0x90b9d4df9b867d4d,0xb0e0b30302727090,0xb2e3030272709099,0x9099b9b60b9b000,0x3303027279b214df,0x8ffd4df9b330b366,0x272743c43c6e0118,0x1df660e4df2e34e0,0x933030272706061f,0x6b26ba6b6ba00a39,0x663c61e4dfa3c722,0x11272713090934a,0xb3b330b000b0e303,0x3027278c8c09093,0x30b30b3663a00a3,0xaa3b3b31b30b30b3,0xe34b4b1b2df915df,0x5df82e4df3831b0,0x3830b3b3bfe1df8f,0xdf0b89d4df3b0b1b,0x7c0e3b7c3b3b32e4,0xb3b7c3b7c06063b6,0x27272b2dfa15df3,0x630b330b3b30303b,0x43b43b5e03001136,0xe03032e011272703,0xcc3df1e30b880b30,0xa3b4722540250a3b,0x94dfa9a3b8ad4df0,0x63b3bcb31b30b36,0x27273b2dfc15df06,0xe4df366338833030,0x4e4df0b8e30df3b4,0xb31b30ba9ec1df6,0xed4df8cd4df0a91b,0xdf31b30e4dfa9383,0x33b8dd4dfa91b3e4,0x30fa41df5b32eb38,0x42b42b192df3c3df,0xf5b3f15df35b2525,0xf025df3811df411d,0xf9d1df21f431df11,0xdfae4df9e4dfcd1d,0xf8911df39d1df431,0xb03070bbe4df8e1d,0xa9292df6b30f52f1,0xb30b030b300707a9,0x9a922b0b0b22f2e0,0x130b03130220202a,0x9a91422f660b220b,0xb0e30b00e300707a,0x3e42422f000b0e30,0xf0e37d50f2e33e2,0x2221f5bf4df52f35,0x50b5d3ad1dfee4df,0xf4df8e1df5552f86,0x2020244a9a9240b2,0x2230b0e30b00e302,0xf522f60b522f660b,0xdf07de1df60b225d,0xfc0f4f4df28030c2,0xdfd15df392df4c3d,0xc2df134dfa9a9263,0x1a2df0707054df70,0xf374df513df734df,0x95f03425df30343d,0xdfab4df96f525df3,0xf20b7e4df2662742,0x4e4f5f4df22f22c0,0xb00e303e244a9a92,0x22f660b2230b1e30,0x30a9a914891df0b,0x31e030016b16b6e,0xa922b5b666b23320,0x16b13030220202a9,0x2df0e6b220b770b1,0x6b30300606a9a949,0x6b200237735b5b6b,0xb66b26b2626b66b2,0x1344a9a934142626,0x1f33500e30110707,0xdf5330b000b3533f,0x9a96c6c592df5991,0x350353055070755a,0x200255ae0df725df,0xb2030b38d30b3663,0xeb21b30b3611df30,0x2a41df252f265b32,0x4df1b35bce0df2eb,0xb252bf4df841dfee,0xdf252bf4df635b2e,0x2542b42b692df5c3,0x1df5b3c25df35b25,0xa6fd25df3811df71,0xf4df2821f21b252f,0x911df355bd1df88e,0x242531f0b1b2820b,0x7d5e39e25e41e31e,0xd1df21f605df52f3,0x2b42b792df6c3dfc,0xfe25df794df25254,0xf3535b4f0dfe3f76,0xdf631dfae4df9e4d,0x21fdd1dfcd1dfdd1,0xb8be4dfaaf631df,0x242552b91dfef4df,0x301e202021e4a9a9,0x220b880b1e35d330,0x4542b2c531f5574f,0x535b02ff25df2525,0x7531f52e1df0b0b3,0x9f4df265301c2df0,0xa9363dfe15df2c55,0x606561c2df0e5a9,0x5055613df5aa2df,0xb55baf035df5303,0x52656229f4df0b22,0x156e0a9a914c91df,0x80b0e031e011eb51,0xb012520e32230b8,0xf1051f25074f21b2,0xf3505df27258ce4d,0x774f21b30ba11d,0xa9a92c55bf4df263,0xcaf335df30300606,0xf265622bf4df2882,0xf21b20b03275705d,0x5df1b0b635df674,0x1b20b0327fc1df67,0x32726ff4df1b0b2,0x6005df1b0b21b20b,0x3f4df8fe4df03027,0x4df03276105df282,0x26205df28264f80f,0xb305df21b20b0327,0x5df21b26b0302701,0x81f4df3002701b40,0x4f271b505df2825,0x5df262582f4df30,0x25e41e31e24221b6,0x805df0b3daf5e39e,0xe21e4a9a9240b87f,0xb1e3bf0df330305,0xf0b805df0b220b66,0x114b2df435df4487,0x3b3b9966881b1b33,0x6b4df1b594df2b2b,0xb6b3b8660e80e3b,0x81b83b032df3e80e,0x88551b6b774b4b0e,0xdf535df1be04df66,0x42df1b001b0cf5b2,0x30df88660e81b1b6,0x80e0b6b2df635dfe,0x27a9a90e81b81b0e,0x9441e82626303027,0x1b223030333e2a9a,0xf735dfa9a98661b8,0x3636303027277b2d,0xf30302727a9a91e8,0x833b633b363b7b4d,0x3be53df3b0e83b3b,0x73b3b1ba0a03b01b,0xb3b303021b27271b,0x8333b1b0e3b36363,0x5b3030272755a9a9,0xa90e855835635365,0x51b2020501b0e5a9,0x18330e5363620205,0xe1347b4a0a0801,0x31b2020332120208,0x1fa9a98661b1b80e,0x8836363e0272704,0xb2df935df773df80,0x600612df8113df88,0xa0a01b081b0e861b,0x7271b79b2df441b4,0xb343031b041b21b2,0x11a9a90660363641,0x2011b120201b011b,0x3a9a90660323220,0x9441e01e35e02727,0x303327270e13a9a,0xa0a080066081b0e3,0x38212727871341b4,0x600e31b0e303800e,0x2020801813a9a906,0x6603320203311b1,0x262630302727a9a9,0x630302727a9a91e8,0x4d2727a9a91e8262,0x9a91e8060630301b,0x6061b1b30302727a,0x5e03e2a9a98001b0,0x3e2a9a98661b81b,0x27a9a98661b0014e,0xa98331b001b4e027,0xe8767630302727a9,0xdfa35df1bcba9a91,0x8060630302727ab2,0xbb2dfb35df39391e,0x1b060630302727,0x80e027270ec39398,0x398331b001b083e0,0x3e080e0272701c39,0x7a9a98661b001b08,0x57658b4df3030272,0xb5a2a20e85587567,0x63030551b2727571,0xa9a986651b0e5767,0x4488060630302727,0xb81b88668eb4dfaa,0xba6a63b60b0b6b3,0x3021b27271b73b3b,0xb43ba66a88969630,0x1b743b4a0a03b043,0x9043b303021b2727,0xb72b4ba2a2a33a90,0x230302b4b2b27274,0xc35dfa6a6a66a929,0x2727213df8cb2df,0xa9a9066081b88303,0x8806063030272711,0x61130303e2a9a911,0x685b226b82288767,0x560b0ba9a981b886,0x26263030550b2626,0x205015a9a9266288,0x3327070202015120,0x2b2626562b5a2a22,0xa926627676303055,0xe86863e03e2a9,0x302626a9a9873df8,0x6a6a6066081b8830,0xb8830308894df262,0x271344a9a9266281,0x8806060e30301127,0x2dfd35df8c30df33,0xa981b88663384ddb,0x2727eb2dfe35dfa9,0xb1b0b30301b00b0b,0x3a9a930038806061,0x9a91e39e01127270,0x301b011b272711a,0x9393223060611b13,0x60630302727ec43,0x2727051fa9a93663,0x1ca9a9366381b5e0,0x1b083e080e027270,0x7270ec3939366300,0x45dfa6a636635e02,0x8994df2727fb2df0,0xe8f05df1b0e83030,0x5e41e31e23686330,0xa9a981b81b5e39e2,0x86862e30305e21e4,0x2626a9a92281b81b,0x81b0e830308a94df,0xb01e1442686220e,0x949330b0b31b0e30,0x36b16b16b17170e4,0x36b335f1df556b0e,0x1513171744344949,0xf815df6b3511eb51,0x33021df0e36bf11d,0x175749495315df35,0x1df36b556b516b17,0x1e56b0e5315df312,0x1174b7443404146b,0x5df33114b4b114b3,0x98f915df1e334f04,0x1df3514b42bdc3df,0x514b42b2c915dfd2,0xe17173e4143c15df,0xae1df0b50b0e30b0,0xb331101441430b33,0xbbe1df0b4e1df30,0x75b744140b225df3,0xb6b330016b16b1e0,0x174432e414336b35,0xf925df0b350e1317,0xf53533f1f0e30b73,0x47b40b892df5e91d,0xb50e0b38d30b1717,0xb40b992df50b0b50,0xb3b11df30b171747,0x1e1410b0b50b50e0,0xb5e35e11e35e41e3,0x1e35e41e14150b50,0xe25df025df1e35e1,0x37d2e3fd1df731df,0xe30b0b1e1011e414,0x8ff25dfd25df35d1,0xb1534df1e30a1dfa,0x30b11c0c25df0b30,0x35dfe11dfd25df0b,0xf0044a92df7c3df6,0x7954df7713df834d,0x443df474df433df7,0x394fa25dfc11df6b,0x414001a1df935df3,0x4df71e1934df311e,0xdf5e31574df177a5,0x31e4041f3a1df435,0xc4bec74b7ec4b003,0x1491fa35df003e4e,0x64df71a34df311e4,0x11674df774df1179,0xa1dfd35df051f1e3,0x44b92df8c3df332,0x64df7813dfb34df0,0x43df874dfb33df7a,0x5df55941df125df5,0xa1df535df0078fb2,0x25df5225df11c334,0x35df635df3335dff,0xb1b2b1b2e2b351fd,0xb2b22b25251b53b2,0x63b2b2b3b3b10102,0x210b2b440df0b3b6,0xb11ab660b0e10b21,0x2b0e0b2b0b0e2b10,0xb15b22b25251b53b,0x31e23b663b2b2b11,0x1b81b5e39e25e41e,0x88b011021b22e2b8,0xb221b210e2123df8,0xf11145df245df121,0x82b1e01e2f4f345d,0x1b5e05e21e02e2b8,0xb8c1e08c118c81b8,0xdf1b1b8c973df1b1,0xf11b1634df1e0783,0x120f1b1145df245d,0x4c2b1b2b1e1b13e0,0x101b345df21b28b,0xb2b81b1b0e81e1b1,0x1b28b0055df4c2b1,0x1b2e01b01b445df2,0x8811b11b1b1e01,0x2b1b2b82b0e80e2b,0xb1010282827b82b8,0xe281b81b1b0e81b1,0x21e02e2b882b1e01,0x1b2b81b81b16e05e,0x745df1b545df4c2b,0x811b3e01b0e021b2,0xb1b0e2b0011b11b8,0x22b2c45df1b2b1b2,0x1b10101b01b1b22b,0x73df82b2b81b81b1,0xb282e45df4c882ba,0xe81b8181010801b1,0xf573df2b1b2b81b1,0x1b645df21b2434d,0xe2b1e01e27e1b101,0xb1e1b16e07e21e05,0xe20c8851e12522e2,0x155df1125221b210,0x34df22b2b12b2b0c,0x227723a2df220102,0x55df455df1d6f121,0x55df0c50e21b2113,0x2720c227722bd0f5,0xc50e20b0b250e10e,0xe1821215b2b0d2b0,0x8f1811582df555b0,0x55df5b2b0d2b18f1,0x81885b5b25b255ba,0xf5b88582df115b18,0x2b0d2b18f18f842d,0x5b151e1212115b5b,0x15111b0e1622df88,0x21b25673df2b1b2b,0x85511b15b1b155df,0xb82b0e80e2b8550e,0x15b282827b82b1b2,0x11e28581b1b0e818,0xe22b552b2b882b1e,0xb1e11e28581b5e19,0xe19e22b552b2b882,0x12b2b8581b1e10c2,0xfe55df00220e0100,0xb1e210e01020df2d,0xe55df22010e012b2,0x2212e0120e07a2df,0x101024b24ba2ba2b,0x465df9bfa1df2c2c,0xba2ba2bfa1df2c2c,0x2c465df101024b24,0x2b1e01e20e2c9b0e,0x65df16e07e21e05e,0x1e01e20b1df2c2c5,0xdf16e05e21e05e2b,0xb1772b1df2c2c665,0xdf4b1e2004b100e2,0x865dfe6f0e121d92,0x104b0e2b1771e21,0xc10bf121222c4b22,0xb7a4a42211965df2,0x4ab666b0e41b2b72,0x51b0e5a4ba4b41b4,0xa45660e54040551b,0xb0e40b0b56b0ba4,0x5a4ba4b40b44ab66,0x541b46b550e0b50b,0x2b0e5a2ba4b5660e,0x660e542b46b552b5,5]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_8:=[[w22,w60,w3,w0,w2],[w22,w4,w17,w3,w0,w2],[w22,w4,w3,w8,w0,w2],[w22,w4,w3,w0,w23,w2],[w22,w4,w3,w0,w47,w2],[w22,w4,w3,w0,w2,w117],[w22,w4,w3,w0,w2,w126],[w22,w4,w3,w0,w2,w16],[w22,w4,w6,w0,w2],[w22,w17,w3,w0,w2],[w327,w4,w3,w8,w0,w2],[w63,w4,w85,w3,w0,w2],[w63,w4,w78,w3,w0,w2],[w63,w4,w3,w8,w0,w2],[w63,w4,w3,w0,w111,w2],[w63,w4,w3,w0,w2,w299],[w63,w4,w3,w0,w2,w16],[w433,w4,w3,w8,w0,w2],[w64,w4,w36,w3,w0,w2],[w64,w4,w11,w3,w0,w2],[w64,w4,w9,w3,w0,w2],[w64,w4,w3,w8,w0,w2],[w64,w4,w3,w0,w2,w511],[w64,w4,w3,w0,w2,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_8 : LevelN true s17_T 6 s17_d_6_8 := levelStep_fast (nl := 1360) (nx := s17_x_5) (decHints s17_P 566 [0x2e4b884b1e01e4b,0xe02e4b884b0e04b0,0x5b5bad3df81b81b5,0x5b0e0a5ba0e3df4c,0x88775df1e0385df0,0x5b05b1b1b975df5b,0xa75df4b444b0e040,0xfb84f084f05b1b1b,0x2dfd75df1bcba1ba,0x1b40405b4b1b4b2c,0xa1bafb81b1b0e81b,0xb4b0e75df1bf65df,0x8841b41b3e05b4b1,0x4b0e80e4ba8a4b00,0x1b1b0e840401b4b8,0x275df1b075df81b8,0x4b1b4b0f75dfa1ba,0x81b3e01b0e01b05b,0xba4ba4b0041b41b8,0x1b4b1b0e4b1b0e4,0xa5c4b4b81b81b404,0x3df83c2df085dfa8,0x81b840405b884b91,0xe4b0e000fe481b1e,0x4643df2e4ba13df2,0xf05f085dfd75df7e,0x4c5b5b1e3df5b1d,0x175df4c88ef3df1e,0xe0385df004c1b1b,0x1b285df5b88775df,0xf2e0712df2e05b1b,0xa1bacb81b81b942d,0x4b4c2df585df1bcb,0x2b5e1b40405b4b1b,0x22001e22b2ba2ba,0x2dfcccc885df4e01,0x2b2ba2ba2b0010ff,0xf885df1e022001e2,0x1008a2dfa1fe85d,0x1024b24ba2ba2b0e,0x5df9b9b1df7ccc10,0xa0e2b9b1dfcccca8,0x85df0014e03e2a2b,0xa2ba0e2ba1fccccc,0xb85df13e010e03e2,0x2ba2b000c1dfcccc,0xa85df101024b24ba,0xcb6bcc7ccc9b0ecc,0xb10b24b20ba2ba0b,0xb0b61f0b9b0e0b15,0xe22b2ba2ba2b22b0,0x2cf227cf21222cf2,0x11220b9b5c0b1e12,0x112121a4a4140b0b,0x82df0b61f0b0e10b,0x4140b095df10b117,0xb15b1e1212114a4a,0x15b0e10b5b495df0,0xba2ba0bcb6b15b1,0x9b0e0b15b10b24b2,0xe2b22b0b0b61f0b,0x5c0e0b3e13e2a2ba,0xa2ba2b5c5c229b0b,0x5b17f095df24b24b,0x9b61f0b61f0b15b1,0xb0b61f]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := (((s17_d_6_0 ++ s17_d_6_1) ++ (s17_d_6_2 ++ s17_d_6_3)) ++ ((s17_d_6_4 ++ s17_d_6_5) ++ (s17_d_6_6 ++ (s17_d_6_7 ++ s17_d_6_8))))
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append (LevelN_append s17_l_6_0 s17_l_6_1) (LevelN_append s17_l_6_2 s17_l_6_3)) (LevelN_append (LevelN_append s17_l_6_4 s17_l_6_5) (LevelN_append s17_l_6_6 (LevelN_append s17_l_6_7 s17_l_6_8))))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 2072 = s17_d_6.length := by decide +kernel
def s17_d_7_0:=[[w182,w7,w1,w4,w3,w0,w2],[w182,w30,w1,w4,w3,w0,w2],[w182,w1,w4,w11,w3,w0,w2],[w182,w1,w4,w3,w0,w15,w2],[w92,w7,w1,w4,w3,w0,w2],[w92,w30,w1,w4,w3,w0,w2],[w92,w18,w1,w3,w0,w2],[w92,w1,w4,w11,w3,w0,w2],[w92,w1,w4,w9,w3,w0],[w92,w1,w4,w3,w0,w15,w2],[w74,w30,w1,w4,w3,w0,w2],[w74,w21,w1,w4,w3,w0],[w74,w18,w1,w4,w3,w0,w2],[w74,w34,w1,w4,w3,w0,w2],[w74,w1,w19,w4,w3,w0],[w74,w1,w4,w65,w3,w0,w2],[w74,w1,w4,w3,w20,w0,w2],[w74,w1,w4,w3,w6,w0,w2],[w74,w1,w4,w3,w0,w35,w2],[w74,w1,w4,w3,w0,w47,w2],[w74,w1,w4,w3,w0,w15,w2],[w49,w1,w4,w3,w6,w0],[w49,w1,w4,w3,w6,w0,w2],[w49,w1,w4,w3,w0],[w24,w7,w1,w4,w3,w0,w2],[w24,w5,w1,w4,w3,w0],[w24,w30,w1,w4,w3,w0,w2],[w24,w12,w1,w4,w3,w0,w2],[w24,w18,w1,w4,w3,w0,w2],[w24,w44,w1,w4,w3,w0,w2],[w24,w34,w1,w4,w3,w0,w2],[w24,w1,w4,w65,w3,w0,w2],[w24,w1,w4,w11,w3,w0,w2],[w24,w1,w4,w3,w20,w0,w2],[w24,w1,w4,w3,w6,w0,w2],[w24,w1,w4,w3,w0,w35,w2],[w24,w1,w4,w3,w0,w47,w2],[w24,w1,w4,w3,w0,w15,w2],[w513,w1,w4,w3,w0,w47,w2],[w514,w1,w4,w3,w0,w15,w2],[w100,w5,w1,w4,w3,w0,w2],[w100,w1,w4,w3,w0,w2],[w516,w1,w4,w3,w0,w2],[w250,w5,w1,w4,w3,w0,w2],[w250,w1,w4,w3,w0,w2],[w219,w5,w1,w4,w3,w0,w2],[w251,w5,w1,w4,w3,w0,w2],[w80,w7,w1,w4,w3,w0,w2],[w80,w5,w1,w4,w3,w0,w2],[w80,w30,w1,w4,w3,w0,w2],[w80,w21,w1,w4,w3,w0,w2],[w80,w67,w4,w3,w0,w2],[w80,w34,w4,w3,w0,w2],[w80,w39,w4,w3,w0,w2],[w80,w1,w4,w11,w3,w0,w2],[w80,w1,w4,w9,w3,w0,w2],[w80,w1,w4,w3,w8,w0,w2],[w80,w1,w4,w3,w0,w15,w2],[w252,w1,w4,w3,w8,w0,w2],[w253,w5,w1,w4,w3,w0,w2],[w72,w7,w1,w4,w3,w0,w2],[w72,w5,w1,w4,w3,w0,w2],[w72,w30,w1,w4,w3,w0,w2],[w72,w21,w1,w4,w3,w0,w2],[w72,w18,w1,w3,w0,w2],[w72,w42,w1,w3,w0,w2],[w72,w1,w4,w11,w3,w0,w2],[w72,w1,w4,w9,w3,w0,w2],[w72,w1,w4,w3,w8,w0,w2],[w72,w1,w4,w3,w0,w15,w2],[w365,w1,w4,w3,w8,w0,w2],[w302,w1,w4,w3,w0,w2],[w56,w5,w1,w4,w3,w0,w2],[w56,w1,w4,w3,w0,w2],[w7,w5,w1,w4,w3,w0,w2],[w7,w43,w1,w4,w3,w0,w2],[w7,w66,w1,w4,w3,w0,w2],[w7,w30,w1,w4,w3,w0,w2],[w7,w30,w1,w4,w3,w2],[w7,w30,w1,w4,w0,w2],[w7,w21,w1,w4,w3,w0,w2],[w7,w21,w1,w4,w0,w2],[w7,w27,w1,w4,w3,w0,w2],[w7,w12,w1,w4,w0,w2],[w7,w18,w1,w4,w3,w0,w2],[w7,w42,w1,w4,w3,w0,w2],[w7,w67,w1,w4,w3,w0,w2],[w7,w34,w1,w4,w3,w0,w2],[w7,w39,w1,w4,w3,w0,w2],[w7,w25,w1,w4,w3,w0,w2],[w7,w52,w1,w4,w3,w0,w2],[w7,w38,w1,w4,w3,w0,w2],[w7,w38,w4,w3,w0,w2],[w7,w33,w1,w4,w3,w0,w2],[w7,w1,w22,w4,w3,w0,w2],[w7,w1,w28,w4,w3,w0,w2],[w7,w1,w60,w4,w3,w0,w2],[w7,w1,w60,w3,w0,w2],[w7,w1,w19,w4,w3,w0,w2],[w7,w1,w4,w17,w3,w0,w2],[w7,w1,w4,w65,w3,w0,w2],[w7,w1,w4,w11,w0,w2],[w7,w1,w4,w9,w0,w2],[w7,w1,w4,w3,w20,w0,w2],[w7,w1,w4,w3,w6,w0,w2],[w7,w1,w4,w3,w8,w0,w2],[w7,w1,w4,w3,w0,w23,w2],[w7,w1,w4,w3,w0,w35,w2],[w7,w1,w4,w3,w0,w47,w2],[w7,w1,w4,w3,w0,w15,w2],[w7,w1,w4,w3,w0,w2],[w7,w1,w4,w3,w0,w2,w117],[w7,w1,w4,w3,w0,w2,w118],[w7,w1,w4,w3,w0,w2,w126],[w7,w1,w4,w3,w0,w2,w301],[w7,w1,w4,w3,w0,w2,w16],[w7,w1,w4,w3,w15,w2],[w7,w1,w4,w6,w0,w2],[w7,w1,w17,w3,w0,w2],[w7,w22,w4,w3,w0,w2],[w53,w1,w4,w3,w8,w0,w2],[w53,w1,w4,w3,w0,w2],[w101,w1,w4,w3,w0,w2],[w51,w1,w4,w3,w6,w0,w2],[w51,w1,w4,w3,w0,w2],[w5,w43,w1,w4,w3,w0,w2],[w5,w66,w1,w4,w3,w0,w2],[w5,w30,w1,w4,w3,w0,w2],[w5,w21,w1,w4,w3,w0,w2],[w5,w27,w1,w4,w3,w0,w2],[w5,w12,w1,w4,w3,w0,w2],[w5,w18,w1,w4,w3,w0,w2],[w5,w42,w1,w4,w3,w0,w2],[w5,w67,w1,w4,w3,w0,w2],[w5,w44,w1,w4,w3,w0,w2],[w5,w34,w1,w4,w3,w0,w2],[w5,w39,w1,w4,w3,w0,w2],[w5,w25,w1,w4,w3,w0,w2],[w5,w102,w1,w4,w3,w0,w2],[w5,w52,w1,w4,w3,w0,w2],[w5,w108,w1,w4,w3,w0,w2],[w5,w33,w1,w4,w3,w0,w2],[w5,w1,w89,w4,w3,w0,w2],[w5,w1,w104,w4,w3,w0,w2],[w5,w1,w28,w4,w3,w0,w2],[w5,w1,w13,w4,w3,w0,w2],[w5,w1,w13,w3,w0,w2],[w5,w1,w19,w4,w3,w0,w2],[w5,w1,w4,w14,w3,w0,w2],[w5,w1,w4,w65,w3,w0,w2],[w5,w1,w4,w11,w3,w0,w2],[w5,w1,w4,w31,w3,w0,w2],[w5,w1,w4,w9,w3,w0,w2],[w5,w1,w4,w3,w54,w0,w2],[w5,w1,w4,w3,w20,w0,w2],[w5,w1,w4,w3,w6,w0,w2],[w5,w1,w4,w3,w8,w0],[w5,w1,w4,w3,w8,w0,w2],[w5,w1,w4,w3,w0,w35,w2],[w5,w1,w4,w3,w0,w47,w2],[w5,w1,w4,w3,w0,w15,w2],[w5,w1,w4,w3,w0,w2],[w5,w1,w14,w3,w0,w2],[w184,w1,w4,w3,w0,w2],[w138,w1,w4,w3,w0,w2],[w256,w1,w4,w3,w0,w2],[w257,w1,w4,w3,w0,w2],[w258,w1,w4,w3,w0,w2],[w43,w21,w1,w4,w0,w2],[w43,w67,w4,w3,w0,w2],[w43,w44,w4,w3,w0,w2],[w43,w34,w4,w3,w0,w2],[w43,w39,w4,w3,w0,w2],[w43,w1,w4,w11,w3,w0,w2],[w43,w1,w4,w9,w3,w0,w2],[w43,w1,w4,w9,w0,w2],[w43,w1,w4,w3,w8,w0,w2],[w186,w1,w4,w9,w3,w0,w2],[w223,w1,w4,w11,w3,w0,w2],[w66,w27,w1,w3,w0,w2],[w66,w12,w1,w3,w0,w2],[w66,w18,w1,w3,w0,w2],[w66,w42,w1,w3,w0,w2],[w66,w1,w4,w11,w3,w0,w2],[w66,w1,w4,w9,w3,w0,w2],[w66,w1,w4,w3,w8,w0,w2],[w308,w1,w4,w9,w3,w0,w2],[w375,w1,w4,w11,w3,w0,w2],[w187,w1,w4,w3,w0,w2],[w139,w1,w4,w3,w8,w0,w2],[w139,w1,w4,w3,w0,w2],[w30,w25,w1,w4,w3,w0,w2],[w30,w52,w1,w4,w3,w0,w2],[w30,w33,w1,w4,w3,w0,w2],[w30,w1,w28,w4,w3,w0,w2],[w30,w1,w19,w4,w3,w0,w2],[w30,w1,w4,w11,w3,w0,w2],[w30,w1,w4,w11,w3,w2],[w30,w1,w4,w9,w3,w0,w2],[w30,w1,w4,w3,w48,w0,w2],[w30,w1,w4,w3,w8,w0,w2],[w30,w1,w4,w3,w0,w2],[w30,w1,w4,w3,w0,w2,w879],[w30,w1,w4,w3,w0,w2,w16],[w30,w1,w4,w0,w15,w2],[w37,w1,w4,w9,w3,w0,w2],[w37,w1,w4,w3,w0,w2],[w97,w1,w4,w3,w0,w2],[w162,w1,w4,w3,w0,w2],[w21,w12,w1,w4,w0,w2],[w21,w25,w1,w4,w3,w0,w2],[w21,w102,w1,w4,w0,w2],[w21,w52,w1,w4,w3,w0,w2],[w21,w33,w1,w4,w3,w0,w2],[w21,w1,w28,w4,w3,w0,w2],[w21,w1,w19,w4,w3,w0,w2],[w21,w1,w4,w11,w3,w0,w2],[w21,w1,w4,w73,w3,w0,w2],[w21,w1,w4,w9,w3,w0],[w21,w1,w4,w9,w3,w0,w2],[w21,w1,w4,w3,w8,w0,w2],[w21,w1,w4,w3,w0,w61,w2],[w21,w1,w4,w3,w0,w2],[w21,w1,w4,w6,w0,w2],[w21,w1,w4,w0,w15,w2],[w189,w1,w4,w3,w0,w2],[w189,w1,w4,w0,w2],[w311,w1,w4,w3,w0,w2],[w381,w1,w4,w3,w0,w2],[w29,w1,w4,w11,w3,w0,w2],[w29,w1,w4,w3,w0,w2],[w27,w18,w1,w3,w0,w2],[w27,w42,w1,w3,w0,w2],[w27,w39,w4,w3,w0,w2],[w27,w1,w28,w3,w0,w2],[w27,w1,w19,w3,w0,w2],[w27,w1,w4,w11,w3,w0,w2],[w27,w1,w4,w9,w3,w0,w2],[w27,w1,w4,w3,w8,w0,w2],[w27,w1,w3,w6,w0,w2],[w315,w1,w4,w3,w0,w2],[w316,w1,w4,w3,w0,w2],[w12,w44,w1,w4,w0,w2],[w12,w34,w1,w4,w3,w0,w2],[w12,w39,w1,w4,w3,w0,w2],[w12,w59,w4,w3,w0,w2],[w12,w1,w4,w85,w3,w0,w2],[w12,w1,w4,w78,w3,w0,w2],[w12,w1,w4,w9,w0,w2],[w12,w1,w4,w3,w8,w0,w2],[w12,w1,w4,w3,w0,w111,w2],[w12,w1,w4,w3,w0,w35,w2],[w12,w1,w4,w3,w0,w2],[w12,w1,w4,w3,w0,w2,w299],[w12,w1,w4,w3,w0,w2,w118],[w12,w1,w4,w3,w0,w2,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 2072) (nx := s17_x_6) (decHints s17_P 14479 [0x61b6ab1df1b1b006,0xb08b111bfb1b001b,0x881b001b3391df31,0xb5991b0ea1b9441b,0xb44ab1b551b0e2b1,0xbdbdb1b441b1b661,0x3df4bb3360e1b441,0xb116b4bb3346467b,0xbbbea3df0b03306,0xab0e4542b49aa944,0x3cab1b3e4bbbb664,0xeb6dfab0066b116b,0x330e0ab6ab6ee6df,0xa9440babac6df0b0,0x1b2b52b5ab44aba9,0x41b1b4ab66ab441b,0x1b0e3401c111b41b,0x46461b881b847df0,0x944208df41b33633,0x42b445ec1e41ba9a,0x8f1b441b41b1e41b,0x1df1b1b006466463,0xf41b1b001b61b6bb,0x1b561dffb1b40b1d,0x1b3491df31b08b,0xe4b1b2b111b881b,0x1b258f21b73b2b1b,0x8b1b661b116b1b77,0x1b111b1b110e1b8b,0x16b3361b1bed1b5b,0x46b6b331616ab3df,0x1016b4a3dfbc6b0e,0xb6b0bba3df06b0e3,0x172272b14b0e10b6,0xbb0fbb10e6116b0e,0x4df77111b3e16b16,0xa4df2b4e7ec4dfd9,0x4df3e78b4df10e73,0x2b200f2b1e20e74b,0xc250c20e7121271f,0xb2b4b2b4b112b0c0,0xd0c11b16b4b552b4,0x6b6b1b551b10c51f,0x6d5df3c6b4448df4,0x1f6df6b6b0066b6b,0xd6df36b0e06b66b6,0x110b6b6b0b006b3b,0xe6b27274b2b4b2b,0xab666b111b1bab11,0x6eb5e65b5b11b1b1,0x3e636527df30e616,0x3b3b5b3bac3b5115,0x15ac3bac3b5b3b11,0x1eb5eb11eb112152,0x20f5bad5b0e6fd15,0x41b1b1ed5ba0f15b,0x1011b7d5dfdc1b0e,0xb881b747df01b0e3,0x8df11b3363316161,0x711b114b112b1110,0x11b1e11b9d127271,0xf1b111b11a0f1b2e,0x5d3df301661648,0x11003a3df40044,0xb0fa3df0e08a3df1,0x30e0313134343300,0x32e0301103bb36,0x16e301fe0804df3,0xe01e41e01e11e303,0x1c4df15022e01e11,0x5ab4df4b55221010,0xb157750e2172b2b5,0x82f41e10b5aa4df0,0x11510330113b3b11,0xe153e1562f510e6,0x5df43b0a00e150c5,0x93b0ea49aa404013,0x3b2bb25df2b3b4b9,0x3b525df0b43b4b4b,0x43b403305112e40b,0x3b3b08f3b2e43b66,0xb46df20e615e60e4,0xb113e51e6eb1e626,0xf3b08f3b5b113b53,0xf112e5313150e608,0x15b15581f1515110,0xe2179950ea4915b,0x7b15020221010775,0x114b6df55b6df515,0xf03301e145140e14,0x1661668f5111b130,0x11009900aa000e15,0xf0a87df30e04b100,0x1130097df0197d,0x13310343b43b0e03,0x1b34cf30e030300e,0x2b40044003633b3,0xdf30e7f007700220,0x1c7df02c7df08b7,0x50e0300433403143,0xf31e03301110f511,0x3663394f5331b3c0,0xf2b3b4b993b0ea49,0xb43b4b4b3b2b228d,0x3b0a0aa40401b883,0xe43b443b441f7df4,0x8f2d414154543b1,0xb443b0e43b30303b,0x8df4b554664678f3,0x7750e2172b2b5554,0x202210101b88515,0x514113b118f7df15,0xe1530301181f52e1,0x4001661672f51150,0x10011005d5df4004,0x1b080f7f00566df,0x3103433430008df3,0x30e03030e00e13,0xf2f2e22b2e43631b,0x1b7df2e4f2d4f2e3,0x2e31e242a8f5f4f5,0xf5e23222e42e2424,0xd23a2f1e3232e2e2,0x2b452e422c2f0e26,0xe7f051e3072501e2,0xdf53c7df54b7df25,0x22e42244324220c7,0x232e2f2f52251e23,0x288f2e3d4f53b2f3,0x5598f3e2e4f5221b,0x63630e62624e6d2f,0x42b42b433442253e,0x4fa4f252b4f52321,0xbec1df1b1b392f3c,0xdffb1b41b1df41b1,0x1b1ca1df11b1b461,0x591df31b0871df8b,0xc1b3b881b1b001b3,0xb53b3b1b1b7a0df7,0xb551b1b5a0dfa5f1,0x15f1b1b660e1b0b0,0xf1b0b40f1b05f25f,0xdf661b880e1b0bd0,0x3df02fe6053dfdf1,0x33f5cf83b845f861,0xe613f86cf8b8f58,0x5f3b91f3b53b55f5,0xb03f523f50b880b3,0xb3360b880b0b880,0xb330b0061d3df0b,0xb2a3dfbc0b0e40b,0xb07a3df6b0b0e10b,0xe0baa3df00b0e30,0xb6b0b3b0b7c0bbb,0xbb0b0e61e0b1b0b5,0x1e0bd0f0b0bd90df,0x984dfc54df5006bb,0x54284df455005656,0x13507750e2572b2b,0xc85f3b550cf50053,0xe0f3b3b75f7cd5f7,0xf56650b1b1b0b0e5,0x5fd8f55e0f5a1fc8,0x6770b226503f1e50,0xb4df4b0b0b220b67,0xb0e20b72b2b0b0bb,0xdf5b0b0e10b0b770,0x5f7c0b0b50e0b8a4,0xcf0b50b3b3b0b0be,0x50b0e61e0be8f0bd,0xb553f0bb1f9c5bcf,0xe0b40f0b550b50b0,0xb6415df7c3b00650,0x993b0ea3b9003b63,0xb4b3b1115df13b4b,0xbcb3b003b3433b04,0x29f83f7c53b7c3b3,0x1b1b0b3b3b557c7c,0x3b3b7c3b3b663b0b,0x63b35f3b3ba1ff0f,0xb9aa0b696990b6a,0x5df2b0b0b990b0ea,0xe40b0b4b4b0b0bc2,0xe0b125df025df0b0,0xb50b6b0b3b0b3b0,0xb0e61e0b95f0bc1f,0x3b0b0b3b7c73f3b0,0xb0e0b15f0b0b6b0b,0x750e2579950ea593,0x57b7b52262256567,0x5cb52b6df5b50e15,0xcf7cb5f3b3e53b1e,0xe56650b1b1b0b7c7,0x4648df40b0b555f0,0xdf10b0b3d5df3c0b,0x6366df6b0b1328,0xe00b3365f6df0b0b,0xb000b3cd6df30b0,0xbf8f0b3b7c0bab0e,0x1b0b0b6b0b56b0b0,0x9f65fab0b0e61e0b,0x93b0ea3b9ab3e0b0,0xb04b4b3b0e13b4b9,0x63b6047df03b0e33,0x987df7c3b336333b,0x7c0e3b7c0e3bcb3b,0xfc5f3b3b7c3b7c3b,0xb0b3b3b43f57c5c8,0x63b6ecf3b7c0b1b1,0x50e4553b91f0e3b6,0xe3507750e2572b2b,0x26225656247df050,0x7df57b7df6b7df52,0xc3bf0fc5f2c0e5eb,0x5e0f5e0f0e57c3b7,0xb5525f19f1e553f,0x656d1f5fcf0b1b1b,0x3b0ea3b9523f0e56,0xb2b428df2b3b4b99,0xdf3b0e43b3b4b4b3,0x1b3b1b3b347dfe37,0xb0b3b6b3b880f7df,0xb5b1f1b3b3b0e0b3,0xf8f63f1b9cf51b51,0xe3b8cf1b1bccf1b,0xdf4b553b663b3b88,0x750e2572b2b55748,0xb5447df5b50e1557,0xb6b1b887f7df1b51,0x50e0b50b56b3b1b3,0xe56b1b1b6b1b6b5,0x1b0e41b1b5665588,0x1b0e11b1b4d5dfdc,0x1b0e31b0466df1c,0x88ff7df1e1b547df,0xb5d8f19f7c3b1b3b,0xe0b1b0b09facf51,0x551b661b1b882e1b,0x2e22b2b55848df2b,0x775d37df152e1725,0xb222b225f7df251b,0x12211e250c1e2522,0x41b2e43e2588250e,0x266df11b2e12d5df,0x1b081bf7f01b1e30,0xe433433df7df31b,0x1b1e31b30e133113,0x883e31b8831b1e3,0x3dfdb2df883b89b8,0x8f2df89b2df58882,0x8c13df1b8d13df88,0x5fa3f80e18849f44,0xe859ffa0df83388f,0xe31b0e839f93f1b0,0x3528df21e390e3a0,0xf33dd7df2e377332,0x2e35e41e31e1df7d,0xa1e081b81b5e36e1,0xe0c28df200991e0a,0x7df0e060e05e7df2,0x2e2b882b1e01e2af,0x81b81b16e05e21e0,0xf6c2df83b89b870e,0xae2df8fe2df8833d,0x869f8b13df1b8588,0x5b11879f5822882b,0xe2a0e250e81b0e8,0xe23202a38df0e29,0xe11e25f7df225220,0x9e22b552b2b882b1,0x889b890e8581b5e1,0x2df588923dfeb2df,0x888e2df80f2df88b,0xb8aa88a13df1b83b,0x8801f4b0df8889f3,0xb0e85b0df4484b4b,0xdf883b8a883b0e81,0x6b2df588a23dffb2,0xdf88123df1f2df88,0x8e13df886e2df5e2,0x98806f3b8913df3b,0x9f87b7b882b2b889,0xb0e83b0e88b0df89,0xfb800a339a8a0093,0x83691df3808b118,0x980ea891b81b8440,0x3c87b4b882b2b889,0x8bb0dffb1b83b844,0xb8448dbdb1b1b844,0x8a8a66966a9891b1,0x2f2df8580c2df83b,0xf3b80e61e84e2df8,0x2b889980ea89913d,0x3c0df4487b4b882b,0xb83b88e1f3b3b0e8,0xa04df4bc3b0e83b3,0xc4403306b116b40b,0xb49aa92b3dfbbbbb,0xdf43b43c0e44b42,0x81e4bc0e40b46b5c,0x34949c04df43b339,0x3433b03b511543b3,0xb49aa93b663b4403,0xb44c0df480e44b42,0xc443b0e43b0e43b3,0x9299a993b0e41b4f,0xea4e9a0e91910e92,0x6e2b442b2b2ea2b6,0x43b426f4bb0df46b,0x45dfa99e1f3b3b6b,0xb2ea1e9a2e943e9f,0x44b36f2ea0e91ea7,0xb4b2b4b0b880b2b4,0x80b43b4b9f4840b2,0x2e9c45df99a9980b,0x3b2ea969699a2e94,0x4b2b444b0e93b6ea,0xdf2b4b2b4b2b4b2b,0xe3b43b43b41b41c0,0x300e46b116b0b0b1,0xb0d6dfabab3c4403,0xf3c0b440ba9a96b6,0x44882b4b2b4b1c0d,0x3b488416f3b3bc3f,0x607df3b00951153b,0x3b003b93b9157df,0x3b663b4403b33b30,0xf440e3ba9a926f3b,0x8c2b4b2b4b3b3bb9,0xa9f88c3f0e3b6c8c,0xb0b43b3b41b1b44,0x257df3b53b866df5,0xf7df1b3bcf6df3b,0xb96b3b3b663b1b3b,0xb3b3b0ba0ba9a90,0x4c3f2b4b2b4b3b3b,0x883b3b0e83b3b41b,0x6df080e3401c1184,0xa4a33933a00944df,0x9490e484dc1b81b8,0xb444bec441ba4a9a,0x3b41b4841b1e4842,0x3b53b966df50b0b4,0x1b3bbf6df3b357df,0xb3b3b663b63b1b6a,0xb46f0b3b3b90b96,0x6f2b7b2b7b3b3b0b,0x3b1b3b3bc9f1b1b5,0xf583b89b82881b1e,0x3e2df83f2df82b2d,0xb8813df58f13df88,0x9f87788f9f587b84,0x750e850e8cc0df8e,0x44800233744f8800,0x83791df3808b8fb,0x84b4b881b81b8110,0x7829d0df2877b2b8,0x8bcd81b858116b87,0x1b81181b1b81188b,0xb82826676687871b,0x2df84f2df8583b89,0x8813df580e61e82e,0x8778266f2872b84b,0x5858850e87d0df11,0x46bd04df16b50e85,0xbb6b11033010bbc4,0x2272b14b11b3df6b,0xb8d0df1516b0e17,0xdf1533781e16b0e1,0x153b445331717f04,0x65118f3df050e310,0x80e172272b14b156,0x150e150e13d516b1,0x4fe94df7750e11b1,0x70e20e71772b2e76,0xb24d0df2b20e70c7,0x50af20e712121af2,0xb4b112bad0df2af2,0x1810b4b552b0b880,0xf57780b80b1513af,0xe20e71772b2e774,0xf212125252767677,0xb4b112b0e755250a,0x1b14af1e54b2b4b2,0xb3c446b1e515151,0xbab6b1103300e10b,0xbd4b2b4b2bec6df6,0xaf6b0b110b27276b,0x1881d3f556b11884,0x707df5007553b445,0xdf350e05757557df,0xb2b5665110053627,0xe527276c6c4b2b4,0x886b1e5eb553af11,0x5cb515511b1b116b,0x6df5657df50b0b3b,0x6651b57f7df1b59f,0x27270b74b2b4b2b5,0x16b550b550b0af0b,0xdc4488550e85511b,0x11af6df080e31018,0x5e7df18337232007,0x18114b112b1b81b8,0x1b5d0df12727170e,0x1511b1811b1e1811,0x757df50b0b3b5cb5,0x5651b621b58f6df5,0x570b74b7b4b7b566,0x1b6b550b0b5af0b5,0xa9a1b1e51b556b1b,0x10874b1e2789a7a7,0x867b7b80e207b313,0xea227ba0e7df7b6,0x4b21211ea7b5ea11,0x8176f24b24b22822,0x81b81b11b12e0df1,0x3b88a33df9b8830e,0x23df1c2df88f82df,0x8ed2df85b2df588b,0xf8713df1b8023df8,0xdf5b88ae0df8ce0d,0xf3f5d8b6f7d884f0,0x87af86f1b0e80088,0xe0991e0aa1e01b0e,0xf2e0771e0728df21,0x5b8af8d7df00308d,0x50f88f1f1e011f5b,0x2f0096f1b1b9af,0x1b1be3f5b88a6f0e,0x6808081b81b5e05b,0xb33df9b883830606,0x2c2df88e82df3b88,0x2f84b2df588c23df,0x8713df1b80e61e83,0x8b81fa1df188fb44,0x83991df380f61df,0x6f88bafcaf1b0e80,0x3df301b0e81b1b8c,0x11009900aa00c7,0xd63df03b030e07b1,0xb377f38303131300,0x4fb003011a81df31,0x83df303031e034fb,0x12007b4004400f,0x43683df05030e077,0xb35b38360f030043,0x18b18b0030145b31,0x400214df303030e0,0x10011001a3df4004,0x3df0bb030e06a3df,0xb30e03131343430b,0x301e40330881df31,0x6f3030331e01e103,0x4df300c6fd0fe6fd,0x1e30305e301fe031,0x1e11e01e41e01e1,0x93dfb11dfcf0df1e,0xdf0601df40514df7,0x6b0f6f10ef0dfdf0,0x43431b01b00e3faf,0x30e0104f3e71df13,0x891df0bf31bbf0df,0x1b4eaf4840b4116b,0xb80b11b16b1810b4,0x4004400334df3080,0xf3df10011000f3df,0x343bf3df06030e04,0x681df3830313134,0x30330e03300330e,0xfd11dfa01df0030e,0x4f0711df43b05e3d,0x1df101f3df3b47f1,0x1df67f10304df161,0x3431b6061b00e321,0xdf31daf3081df134,0x781df411df31bbf0,0x41b437f41127f0e0,0xdf11b12bf41b457f,0x5b0201e1b11b1311,0xb0ea5b92210104b1,0xe15b775b0e217995,0x118b1844df555b0,0x1df11091df811033,0x381df11b1281df18,0x1df11e11dffb1411,0x1021df1f11df1112,0xb4e071e015b0e15b,0x2e010078e0384df4,0xdf4e060f5e0a74df,0xb118bf71df2e0d71,0xb221dfdb521dfdb8,0x8b18b24fdb621dfd,0xf721df34f18b18b1,0xb2b7f4df15bbaf05,0x2b2b5b4bcb4df4b5,0x5b0e10b775b0e217,0x16b1df411ba4df55,0x313000e1151dffb1,0xc71df11b18b1004f,0x2e1a21df0e1821df,0x21df15b0e10b1b18,0x21010515b02040f9,0x5b4b3f4df4b5b2b2,0x15b775b0e2172b2b,0xfb1419e4df665b0e,0xf1810daf313000e1,0xf0e1e21df8b1071d,0x5b1b0e11b0e1f21d,0xb4731df07015b0e1,0x31df0ea497740402,0x78b22b2431df7992,0x5df5511f1146b7,0x4004331f3408b411,0xa61df41b4961df48,0xb8b4bb0df40e1414,0x4441df4331df4116,0x9831df0ea49055df,0xbd25df2bc31df4b9,0xf0e40b4b4b931df2,0x110e4625df3b3b50,0x1df41b4fb403308b,0xcdcd221df482e486,0xb31df4a31df0e40b,0x403b4741df0a015f,0x99f31df0ea49aa40,0xf2ba45df2b341df5,0x96f0e43bf4b5041d,0x308b110e4645df66,0xdf4fb4951df48403,0x4f41b0e41b0e4e11,0xdf07044bf0e43bf2,0x8b08b0985df8b351,0x799fb0eae41df977,0xb6b778b22b2c41df,0x411475df558af116,0xb008b3b91df38b04,0xdf1b1b8b941df888,0xfbf41df114114a41,0x1df8b8b4d41df48b,0xf6b116be21df8b82,0xea751df90e427f5b,0xe2b651df4b99fb0,0xf440b0b7b4b451df,0x18b884a5df3b3bf1,0xf1b1bfb4403308b1,0xb4884fb851df841d,0x7f551df0b440bdbd,0x2e03b5df41e0a403,0xb040e07b7b002b2b,0x8b118b002b5df03,0x1df1b1bfb438fb1e,0x1e0231df5b5bfb64,0xf1b1bfb831df88fb,0xf0df0df1e0dbf31d,0xf2b1e0a3b5df0014,0xe04b5df7b1e09b5d,0xdf0e03b0e08b5df2,0xe0631df5b5bfb7b5,0x1b1bfb831df88fb1,0xf0e0c51df00541df,0xb1bb51df5b88a51d,0x7f2e0ef0df3e05b1,0xb761df09081b81b4,0xf0e9fb0fb08d5dff,0x61df599fb0ea161d,0x6bf7b5d51df0e2b0,0x1b3c5df669af443c,0xfbfb03308b118b1b,0xdfd31dffb8191df8,0x61dffb261df44e31,0xbdb41b1b41b1bfb3,0x7ff51dfeaf446bfd,0xf009403b5df44e05,0x4b4b00cd5df9d5d,0xad5df0bd5df040e,0x1df1e045b4e41df0,0x8b41b4161df48475,0x661df483fb1e0411,0x1df2b4041e0441b4,0x17b2ba51df0e4b3b,0xb2016df2c61df70e,0xdf55a6f110b0b778,0xf11df8b4fb48bc06,0x30a1df38b088cdcd,0x31df1b1b8b11008b,0xb8be61dfd61df8b1,0xf0b110b1b1b18818,0xb004b4b002bfb61d,0x536df11e02107b7,0x5b48b436df05013e,0xf05b0e08b5b5b8b4,0x1b1b8b1388b1e060,0x888b1e07bf05b05b,0x6b0e05b1b1b8b5b,0x1e0948df4b1e067f,0xdf536df004b5df7b,0x50e0836df2e0c28,0x8b5b5b8b736df0e,0xdf931df88451df1e,0xbf00041df1b1bd51,0x1b1b8b5b888b0e07,0x211df2e0faf3e05b,0xe4b4b1df2b81b81b,0x1df0707b2bb51df0,0x78b08b0b66df8bb7,0x8b2c46df2571df0e,0x6df66e3f116b6b77,0xb021df8b4fb48b64,0x8b36a1df38b01b1,0xdf8b8291df88b8b0,0x71df8b11c21dfb21,0xb11b1b8b8b771df6,0x71df5b6b116b11b1,0xf00311df5b371df4,0x2b2b00a48df9d5d,0x10e0710536df14e,0xc41dfe66df0f66df,0x10e0411fb431df11,0x81c61df1e0ea1df0,0x60f01011b1571df1,0x1b1a71df1838b1e0,0x995b0ea491010e01,0x221010775b0e217,0x555b0e15b7b15b02,0x261df140e146b6df,0x181481df03301e14,0x5b0e15b11b1581df,0xb1e04e6df006ce01,0xb880b1e06b5b5b6,0x91df003bf1b1b6bf,0x1b1b6b0b880b0e0f,0xbc11df2e012f005b,0x5b5df3b4e080b80,0x65e0828dfc66df0e,0x5bf1e060e0f7f3e0,0x51df1e0331df5b5b,0xbf51dfa31df1b1b5,0xe05a1df004bf1b1,0x471df5b1b1bb61df,0x4e05bed1b1b371df,0xaa001e1b8d0007f,0x30e04b1001100990,0x297df03b030e77df,0xdf4851df0e030011,0x30e0301331034361,0x1b3c81df3838bf30,0x22002b40044003,0x50303a7df30e077,0x43340330145c7df,0x671df1d61df2e030,0x1df3030303300301,0xe81dff81df3383d8,0xdfcb1b3b392f1b33,0xb56b5df3b1b1bb48,0x51b1b928dfd66df1,0x7df1b1b0b0b636df,0x41b4fb1b660e1bff,0xb011b18b34f7a1df,0x1b0bbf0df0b30300,0x1b1b0e81e1b0bd6f,0xf00c48dfad5df008,0xe66df007b5df2b5d,0x36df436df00a28df,0x1b0e061b01b0e07,0x8b08a1df41b4fb0e,0x8d1b3e01b0e011b1,0x9008831b81b1b1e0,0xb28df2b889980ea4,0x3a30900e484b4b88,0x41df1b83b89980a0,0x521df441b1e4844f,0xf4141271df48b8cd,0xf43030400e48d21d,0x41b41b1b84841b1b,0x72b2b88d48df4b88,0x230700e187780e21,0x11fb1b8587780202,0xe1811b1e180e14,0xb81811b17f130301,0xdf400440011b11b1,0x836df10011008b5,0x32e41b01b04e6df0,0x331e01332e10343,0xb31b81b81b3012f3,0x21e0991e0aa1e031,0xe032e0771e0c28df,0x4118b8d7df0e060,0xf0041b4fb484fb1e,0x11b18b1818b0e060,0x1b81b8d2e012f3e0,0xb00e48dfbd5df008,0xd28dff66df003b3,0x1b01b3e01b0e0550,0xaa1df41b4fb8d7df,0xb1e01b0e011b18b0,0x81b31b888d1b3e01,0x2b1b5991b0ea4900,0xe41b551b2be28df,0xb0606640401b661b,0x1df2e41b4ad7df41,0xdf4141971df48b62,0x304041b0e41b031,0xb41b8441b811df43,0x2b1b4bf48df4b1b2,0xe11b771b0e2172b,0xb0202210101b661b,0x1b11411fbbd7df11,0x11b0e11b1e11b11,0x8111b911df130301,0x11003b400440011b,0xf301b06030e05100,0xe01331034334cd7d,0x8331b8d3030e030,0x3b3b88058df5c880,0x5588f28df076df88,0xd7df1b80e61e8ab8,0xd7df880603630809,0xa1df484fbb31df8d,0x818b921df8721dfb,0x30801b1b8e6f881,0x81b1e81b8a11df83,0xe31e01e11e063ee0,0x1e11e30e03001e41,0x5b1df402e32e0300,0xc51dfdb40158df4,0xb777bf5b0ea1df17,0xf00e3318dfe91df5,0x8df8a1df0aa1df02,0x121df11d41df8bc1,0xdb4db4db4db43344,0xf18b1e61df8b0e04,0xf18b1771df8ba21d,0xaaf387fc91dff21d,0xdf1a1df2a1df04f3,0x3a2fb2f33a1df4a1,0x25fba1df7a1dfdaf,0x258dfcd5df1e0caf,0x36df009b5df2b1e0,0xe0d28df0e012e075,0x21f11051dfa28df0,0xfc31df88651df1e0,0xf00341df1b1b061d,0xf181c61df0e0ea1d,0xe0f6f3e011b1da1d,0xdf0081b81b611df2,0x58dfa48df1e093b5,0x42e0948df4b1e02,0xfc48df0e0e48df0e,0x751df1e045b4251d,0xdf0041b42b1df484,0xf5b883b1df0e05b1,0x1df3e05b1b1b4b1d,0x81b81b711df2e060,0xb1b1b358dfcb1b3b,0xdf176df1b50b5df3,0xb0b236df51b1b038,0x661b61b1b631b1b0,0x2c1df1b1b6c1df1b,0xb9c1df0c1dfcc1df,0xcb1df1b00b05b1b1,0x7e1b0b0bdb1df0b,0x8df21e0991e0aa1e,0x60e033e0771e013,0x5c1df8d7df0e030e,0xc1df1e01c1df5b5b,0xb8c1df3c1df1b1b7,0xdc1df004c1df1b1,0x1df5b1b1bac1df0e,0xeb1df2e05b1b1bbc,0xea9a1e1bfb1df2e0,0xb2121789dd1dfa02,0xe30fd1df1e30874,0x7df1b6861b8d1df8,0xa330ea11cd1dfa2d,0xeaed1df4eadd1dfa,0xbbd1df131e1df311,0x3fd1df14b14b1814,0x81b31b30e1df3383,0x2ee1df01e21e481b,0xf1df01e360f0aaf7,0x556e1df22d97df26,0x20e422443244c7df,0xf1df1e2ee1df1e23,0x4f1df3aaf0e32320,0xdf8f1df4e26f1df3,0x4a4982c2f1b227f1,0x8df2af1df27892ba,0xe3087fe1df8b02c2,0x7e1df80e202f1df1,0x222b0d7df1b6861b,0xb42b448442b43344,0x822fe1df8b232142,0xb21f1df8bce1df22,0x38332f1dfde1df21,0xf31b35f1df3f1df3,0x2df33881b81bbe1d,0xd1df3b8f73df3b80,0x3b0ea602df9333b3,0x2df0e1502df4b99,0x2df3b3b03307b4b3,0xb53b7c2df50e3b40,0x3b3bdf2df883b9b3,0xdf3bff2df3b3b0e6,0xdf3b102df0e3b002,0xe3b402df1e3b202,0x58293df5f02df338,0xf72b442b3350d1df,0x550330775212c02d,0x13df0e53b59b556b,0xdf55665af2df8854,0x2df5a02df0e5902,0x3df622df0e56b55b,0xf6bbc44bc834df99,0xdf6b212df0e1512d,0xb0b0bbbbb03305a3,0x1df9c2df53b9b9b3,0x6697f32f9bf885ef,0xb0b8c6f89bf5f2df,0xebf522df338bb0bb,0x43b3397f008134df,0x12df0e1422df53b4,0xe3222df03f3df5c,0xa7f666f3df0d12df,0xfbc2df53b9b9b3b6,0x8122df97f665ff1d,0xe2dfe12df8d13df,0xf3b3b6f12df1e2df,0x2df1b1bb12df322d,0xdf2280e6a7f0e6f1,0x223b4b4b84b4b032,0x2df0e2c22df79aa9,0x22df555b115b77a2,0x3b42f3b9b3b553bb,0x3bec2df883bcc2df,0xdf3b3b53b3b53b66,0x2df922df902dfd22,0x853b5b22df3b3b82,0x94dfe54df842df00,0x232df6afdd0df88,0xe2d32df72b442b0,0x39f3007af77732df,0xf3b0cf932df55013,0x2df9bc33df9bf32d,0x13dfbbfe72df3b63,0xf8c2df88132df554,0xdfb32dfac2df66ab,0x2dfa02df5bbf5532,0xfb12df832dfbafc3,0xb4b2b1e503f5932d,0x42df0e2052df72b4,0xb0b0b555b115b77e,0xf9bd33df9b252df3,0x2df88c72df3bd42d,0xa2dfef1dfbf2df13,0x2df3c2df66c7f553,0x2df152df822dfc4,0x850b50b1b1b8585b,0xb2b22c7f77877522,0x750e2a52df72b4b4,0xb6952df665b115b7,0xff1df5abf6659b53,0x63b561e58585c7f5,0x6551b5b52df852df,0x2df7780e6952df0e,0x9aa97752b582b5f5,0x11f77522b2d52df7,0x59b556b55ff4df11,0x885d92df5cf2df0e,0x9b53b0e5665e92df,0x80e56be1f9b002df,0xb8915df9b962df00,0xdf4b9aa9009bd9f9,0xb062df1215df1562,0x62df343362df04b4,0x9bcb262df3b3b001,0xb933dfdc2df9b59b,0x89b3b3bf72df59b9,0xbc92df669bb92df8,0xf462df102df3b9b3,0x3b35f3b262df532d,0xf2bb62df4b9aa91e,0xf4b4ba62df2be25d,0xb0b3b3bf15df4450,0xdf9b59bfc2df5880,0x9b3b3b582df9bef2,0x3b202df9b692df66,0xbaa83b0b3b0b83b8,0xea9b9aa9b998993,0x45df2b172df5993b,0x4496f4b5e62df2bb,0x50e6072df66445df,0xb9b3b9b3b9b59b3b,0x9b3b9b61e3b83b83,0x852df1e63b3b1b3b,0x780e6072df6f62df,0x3f58b85df5d72df7,0xb2772df79aa9775b,0x5175df118af77522,0xf003df1e53b556b5,0x472df372df55323d,0xf550e655572df885,0x3b972df0e53b672d,0xdf55872df3ba72df,0x2df0080e56b55c42,0xb9aa9003b4484468,0xb082df12b1282df4,0x3bcbf3b3b03307b4,0xb9b3b53b1d2df50e,0x3b3b663b272df883,0xe3bcbf1e3b382df,0x9aa94e5df3b792df,0x782df0e2b882df4b,0x3b1a5df44f1f7b4b,0x3b4d2df5880b0b3b,0xb862df3b303df3b5,0x3b982df3b663b9b3,0x9b3b0b3b0b3b883b,0x7b89f3b83b998a3b,0x7ba82df0e2bc82df,0xf49fea5dfae0df7b,0x83bb82df3b3bda5d,0x3df3b53b5d2df58,0x3b9b663b762df3b4,0xb3b883bd82df3b66,0x2df9980e3bb82df3,0x92df0e93baa8aa69,0x2b292df5993b0ea3,0xf449af7b5092df0e,0xf50e6192df66eb5d,0xdf3b54f3b53b7d2d,0x3b8e13df83b3b662,0x2df63bd62dfc62df,0x63b1b3b592df3b49,0xf3b80e6192df3b0e,0x92df4b90e3baa806,0xdf69f7e5df5e5dfa,0xdf44ce0df4b4b892,0x88cb992df3b3b6e5,0x9b392df88602df9b,0x9b482df5e22df9b5,0x2df9b663b9b702df,0x45f3b992df9b6669,0x4a2df0082b442b3b,0x12f92df700511811,0x9b556b5503307752,0xc52df885b7f1e53b,0xb0e56b55d7f55665,0x6df54c2df2b4b4b2,0x52116df25a2df7b7,0xb55906df11a6f77,0x88922df553b9b50b,0xdf55523dfc03df55,0x566580f5742df642,0xb50b0e588556a2df,0x56c2df7b4b4b7b50,0x8626df57a2df7782,0xdfa3f526df7d79f5,0xf553b9b556b55426,0xdf55885a22df9a2d,0xf442df55623dfd03,0xf5566580f665542d,0x2df885732df50b2d,0x2df7b80e56b1e5e4,0xdf7ba82df4b84b89,0x8df626df833df7a2,0xa26dfda2dfb6f8a3,0x58826dfba2dff5f8,0xdf5b26df1b2df1b5,0xdf082df5f22df8a2,0x2df062df302dfea2,0x55092dfa62df8878,0x3b2dffa2df5e62df,0xdf885342df242df5,0x2df88aa2df1e5e42,0x1bc12df55ca2df21,0x4b2b5b8f5581b2df,0x6df53c2df7782b4b,0xf2bb2df0e7522897,0x6df11e3f7752d46d,0x3b553b9b566b66f3,0x55042df5213df566,0x2df352df58f13df8,0xe651b5cb2df6545,0xdf2b0e66b6ab2df5,0x8f9f582b4b0df5e5,0x755626df57a2df22,0x6df5c2df555b115b,0x22dfe23df772dfc7,0x889b3b9b3bd52dfc,0xfc02df533dff92df,0x52df885a2dfd32d,0xdfa52df1b1bbb2df,0x2dfd02df513df1a2,0xf663c2df80f66523,0x9aa955cf55c2dfc7,0x779a2df0e2e23df7,0xd2df228229b7b7b8,0x2df555b115b7b7b3,0x92df0e53b53bcb8d,0xdf9b0d2df3b3b9b4,0xdf9b882d2df9b012,0x55f58d2df9b666d2,0xf1033df6b3c443c5,0x26df6baa2df1538d,0xb57df0c6df6f2df7,0x9b3b0b0babab0330,0x132df5a03df59b3b,0x2df66dbf70f9bf88,0xab0b9bf88bd2df52,0xdf6e5df8b0dfab0b,0x3dfcc0dfda5df5b0,0xba2df5b638df5b13,0xf8f2df826df426df,0xdf86e6df00836e6d,0xfdd2dfabab59ffa0,0xd2df9b3b9b3b7e6d,0x2df5b03df5162dff,0x6dbf70f6632f8823,0x2dfcd2df88522df6,0x3bab13fabdd2dfd1,0x738df1233df53b44,0xf008926df5ca2df1,0x38a57df807df5f2d,0x7df3de2df0e0dbf3,0xe2df6600cd2df372,0xf63b3b9b3b9b3b6b,0xdfabf5113df5f62d,0xe6ab2df832dfee2,0xf8023df8ce2dfdbf,0xdf812df712df612d,0xf12df0e61b1b6f12,0x5df4499f0e6be2df,0x2df0e1333dfe9fea,0xf5d8a26df526dfda,0xfed2df6e6df338f3,0xdf7f2dfbbbb06e6d,0xb3b362df223dfc57,0x42df5513df59b3b9,0x2f222dfde2df1e81,0x97f665f2df70f663,0xa9b9bb6cfbb7f2df,0x433df4b99d82df0e,0x3df04b4bea2df0e1,0x9e6df0fd2df0e322,0xf338339b8d1df9b8,0xf3b3bd77df9b203d,0xf3b9b972dfcb703d,0xb982df0e9b3b382d,0x2df423df9b592df9,0xf3b3b942df59b5b3,0xb66503df9b88103d,0x42b3b91f3b703df9,0xb2df0e2533df72b4,0x3393f302f086f770,0x13df7e1df6e1df80,0xa7df903df228225,0xb7df313df551a7df,0x423dfd22df872dfe,0x7f59b3b9b3b462df,0x6a2dfbbfb7fbbf5d,0x5b52dfcb2df152df,0xdfee2dfcaf723df5,0xfef1df88803df322,0xf6f03df013dfe03d,0xf5313dfff1df66d2,0x8b82df8992df8523,0x2df6b8733df5c2df,0xe6dd2df87f2df81b,0xf6bb22df8d2df6b4,0x62df402df703dfcb,0xb0b880b0b1b1b0b2,0xb0b932df6b313df6,0xb1b0b0b880b0b1b1,0xcb3b0e60b880b0b1,0x38dfc76df1b53b1b,0x7df1bb26df51b1b8,0x1b3b0e67e6df1bc5,0x72df66192df9b3b,0x952df666bc7f51b5,0x6be2df97f1b1bdbf,0x89980ea896e6a7f6,0x484b4b88938df2b8,0xa86a6990e88e6df4,0x3b9ba72df1b8696a,0xb2df851b1b89b0e8,0xdf652df8552df887,0x83b2e8912df887e2,0x84b886686a13df1b,0x85b1187780e2872b,0x1b8676228226770e,0x1b880f0e859b883b,0xe8a12df889e2df1b,0x886686b13df1b852,0x26df1c80e188dc44,0xe8ae6df080e380c,0x3b1b868633833600,0x85c32df723df9b88,0xf0e8bd2df752df8,0xdf1b81b2e81b1b87,0xba8a9b9886686c13,0xf2833df6c2df7893,0x8772b2df528a38d,0xe60ed2df3838f2df,0xb3b53b9b56613df1,0xf51e69b883b9b3b9,0xe680f885b7f5413d,0x13df2e670f8832f1,0xe5dfa92df2b82e66,0xa2df2bc82df01f87,0xdf87626df2b2df7,0xf133df181333df4f,0x733df1b0c0c8638d,0xff23dfb72df838df,0xdf282dfe52df722d,0x2df562df502df433,0x1b292dfb62df8888,0x33df2a2df172df1b,0x5a2df332dfe02df6,0x1b1bd23df052df88,0x12df88033dfb42df,0xb422df1b1b233df5,0xc33f1b0c8733df1,0x282143df7892ea9a,0xe60343df34340875,0x5f33df4453e6bea8,0x4243df1e6043df88,0xba8a743df987e648,0xa38df2b43df27892,0xf3131087843df522,0xb52255e60e20a43d,0x43df882b543df112,0x22843df521211e66,0xdf626266443df228,0xba4a4987e6181943,0xb38df2e43df17893,0xf1e30877c43df521,0x156602e60e30d43d,0x311e64843b433441,0x33d43df1e6181513,0xaa1e24e636366338,0xd97df2232e2991e2,0x7df9c7df1e2661e2,0x9e25e41e31e2428c,0x153df0b2e304f1e3,0x290e2a0e2ef1df0b,0xdf0e21d7df0e232e,0x21b7df4b7df222a7,0x1e39e25e41e31e24,0x1df55753df2e3daf,0x2e313343e361e3ff,0xbe3a4e363e3104df,0x1e43b2e43b43e13b,0x121211a111e3b5e1,0xe101195e1205df3e,0xfee12b2ea2b2ea00,0x3b3b663df1e1563d,0x1e3755df030002df,0xb63df14e05e3030,0x173df2e0073df5e,0x3b763df36e05e11e,0x99a3e9a99102df3b,0xa0a7b2ea4e9f25df,0xe4f63df2ea0e900e,0xb4b2b4b2b4b2b4b1,0x63df1e4963df2e42,0xf99a99202df3b3ba,0x9e45df99a2e9d45d,0xea0aa3b2ea96962e,0xb4b1e40e93b2ea01,0x2e42b4b2b4b2b4b2,0x31313001e3b1e43b,0xb3bc6df303e77df0,0xa0e0113c6df3ab30,0x11043c43c0031e09,0x30463df03b031e0,0xa87df0313130030e,0x63b07df3817df303,0xe033e09a0e0113b3,0x10330011043b43b0,0x363df0e63df0e01,0x130e033003030303,0x7df3b3b13b3d76df,0x33b3b3737df3b3d2,0x63df4110e3b6363b,0xb43b3b0a03ba4005,0xb43b43b3b963df43,0x6c3b16c16c06c103,0x3df0c63df013b3b1,0xbe76df53e3b0e326,0xdf1b3b30b3cb3b53,0xc67df0b3b33b34d7,0x3b3b663b0b3b1b0b,0xb9763df0e3b663df,0x3df3ba863dfa9a93,0x303014b14b3b3ba6,0x2df1e3b402df1e3b,0x3b1e0a0451150040,0x7df3b917df3b03b0,0xe0373df3b3b663a0,0xb473df3b03b3e040,0x3b6c08c07b2b03b3,0x40273df0673df0e0,0x116b1e03b00573df,0x3c0b3c431e0a046b,0xe06b6b1c6dfabab,0xa73df3c0b0b2e04,0x73df03b041e07b2b,0x7a7717700b73df09,0x2e7c44df2e70e20e,0x120121020e7d44df,0x41e14b121124b121,0x5283df5e11e47b2e,0xe3ef4df030902df5,0x583df44e05e30201,0xa83df2e0983df5e0,0x55383df5e05e41e0,0xe22b2e7177a02df,0x20e70c2e75b4df77,0x102483df7b1120e1,0x883df121120e7012,0xb552b4b2b4b2b1e1,0x177b02df556b5e14,0x7fe4df770e22b2e7,0x210251211276762e,0x2b1e10e751211201,0x31e55e11e54b2b4b,0xb3033a7df0300434,0x440145b35b30b35,0x16b16b0031e0721e,0x30183df05030e0,0xf038b7df03004343,0x50e360e35b35b3e7,0x1e0720e030044014,0xdf0e011eb5115003,0xb5003003306b0783,0x30b3eb7df0e53b5c,0xdf0b53536d7df1b5,0xf556650b51b0b267,0x3df0e542b42b283d,0x556b516b27275738,0x4456b1e56b553030,0x1e0e7f050201003b,0xb5566563315b55b5,0xe010e06c007b4b05,0xe055eb555b50e051,0xb83df106b0c83df0,0x201005b446b00500,0xb6b5b6b0b6b131e0,0xe011e07b4b05b6b5,0x5010e05b6b0b0b2,0xe370e3006b0e83df,0xf0e30e2031e23300,0x60e3d57df0e37d7d,0xe1221a1e57df0e3,0x232231ea7b3ea2e3,0x93df2e3212121212,0xcf593df493df1e33,0xb3b0bcb0b012df7,0xb00b0b1b0b50b6b,0xdf957df0b3f6df0b,0x16b10b4c9f40b857,0x1df0bcb1df30b30b,0xb0bbb0b97f2e0bdb,0x32320e390e3a0e30,0xa57df335f6df2e37,0x35e11e35e41e31e1,0xbbb0b2e3bf0df1e,0x13495df6b137397f,0x27719911aa117713,0x75df1516b0e17421,0x3df06b0e31014113,0x6bbb6b0b6b6b0bf9,0x116b41140e10a3df,0xaa43936b1e16b16b,0xb49940ea490903a3,0x5df43b40b0e44b42,0xe3406b110b40b3a,0xbbb0b44d93df00b,0x30b1e40b1e4e93df,0xe943431f5dfbc439,0xe4542b49940ea40,0x16b4bb2c5df6643c,0xc93df0bc0e3406b1,0xbc0e40bbc3b3df0b,0x1eaf1e4bb44bc0e4,0x786df0b13732b14b,0x12216df217070223,0xbb06df1510b0e177,0xe31010b16b4bc40,0xbbb0b11a93df00b,0xe16b110b1e1b93df,0xf6b13732b14b10b0,0x6df210e71313296d,0xe6116b0e17712e4,0xbc46b446df546df1,0xb6b0b033016b16b4,0xb1e16b116b2e10b6,0x6df0313134343116,0x40440fb6df3ab34e,0xb012f001e101101e,0xf0b0e0330893df0b,0x60305e39bf0b9a3d,0x1e45e01e11e3030,0x131343438e01e15e,0x6300f7f03008df03,0x110300440807df3,0xb04b3df0e01103,0x31343430030e0303,0x6df36bb3a08df331,0x3e13e40e3bb0e3fb,0xfbb0330bf1e3030,0xb3b0bcb0e0b330b7,0xb30b31b0b50b6b0,0xe61e0b00b036366,0xc40b857df957df0b,0xb030b3016b10b4b,0xe0bd6f0b0b3eb1df,0xb0bda3dfbb0b70f1,0x32320e390e3a0e30,0xdf0e360e30e00e37,0x3305e403301e1a57,0x3012f0033005e10,0x13434370f0bbb0b3,0xfbb3bb3e3ab0e313,0x31b0e33e13e4a57d,0x370f0bb0e0b30303,0xf396df53b5c5c3b3,0xbbab9a3df885153d,0xb57dfbbca3dfbb66,0xa3df16b16b4bb4bc,0xdfbb0b30308e6f89,0xb0bbb70fbb0bda3,0x60e34e6df2e313e3,0xe31e41e1a08df2e3,0x2f31e11e31e11e41,0xb443b1e380b80b31,0x308df0fc3df51153,0x6633e0f7f06c3df0,0x273df9c3df0807df,0x6bbc3df0263df00,0xe020f2c3df05c3df,0xf0bb3df1e0fc3df2,0x4c3df00bb1e06c3d,0xba1c3df90b612df,0x20b26b70b9fb3dfa,0x32d3df0d3df0076b,0xb0e0607c3df030b,0x57df8c3df60b6bb3,0x6bcb3df3c3df6ba,0x3df0b0363dfac3df,0xbbbb0c3df0ba9fec,0xb06bcc3df0eb3df,0xb3df6bbb6b0b6b6b,0xf002d3df0d3df00d,0xf0bbb3df0bb00b07,0x2df712df0bbbdc3d,0x2320e300e3a0e381,0xe360e300e393e373,0xdfaa2e33e1f47df0,0xe31eaad3df2ea9d3,0xd3df331bf1e35e11,0xcfdd3dfcd3df1e3b,0x3390e3a0e3912df8,0xe370e30e2031e2,0x1221e47df0e360e3,0x3df12232235e41e3,0x12121e3df112120e,0x2e3df6b2e317f1e3,0x134b130e1a12df6b,0x13b74df137131731,0xe3df3b1100e11e01,0x10110204df100e3f,0x54fc4fc4fc2e1606,0xb12df556e3df5e14,0x771313695df51373,0xf0e17421277191a1,0x3101411516b1575d,0x5cf3df5de3df050e,0xe1440e15665ee3df,0x7f11515114113b41,0x134a3a430e450e12,0x1100e30e0434313,0x446064043b044041,0x3b13b13d13d6e411,0xfe5df3b43931e3b1,0x4b42b49aa0e94343,0x3b3b40b45a5df0e4,0x3df03b0e34051154,0x43b1e43b663b44be,0x3b0e437f4fc443b4,0xea490903a3aa4393,0xc5df466542b49940,0x51150e64fb5df44,0xdf3bae3df03b0e34,0x43b464ce3df3bdf3,0xf4fc440e63b43b1e,0x13732b14b10e6457,0xf210e71313f86df5,0xd06df0e17712316d,0x513d1543b45510b1,0x5118e3df050e3101,0x1151e12f3df11566,0x32b14b150e12bf15,0x7070223996df5137,0xdf1667712f46df21,0x543b45eb616b1746,0x3df050e3106613b1,0x619e3df5ef3df57e,0x110e650e15f3df11,0x31343430e61311df,0xcc6df303cd7df031,0x30110300440e00b3,0x30ebf060308d0e0,0xdf3131343430030e,0x4f6df2e3dd7df4f6,0xe14432e42f6df1e3,0xd0411df1e300e131,0x11df0e3ebf660338,0xe12df7f3dfab1e34,0xe11e3030603016e3,0xe033e01e4035e01,0x1343430e036e01e1,0xf6df3a17df360313,0x3011046643004402,0xf0ff3df060016610,0xf3df0e033003bb3d,0x3bcbcb3bf12df669,0xb3665753dfc96df5,0xb38d7df1bbf3df30,0xf1baf3df0b00b031,0x6df0b7f3df1bac7d,0x43b40e3b69f3df3f,0x3015156e3df004df,0x1b1b3fb1df1b031b,0x7f2e6a7f2e69f3df,0xf6df5e313134343a,0x7df35f6df4f6df34,0x1b0e34e133e434a1,0x31b1e38d1b00e303,0xbf3df122dfaf3df3,0x320e390e3a0e3066,0xdf0e3dd7df3e3732,0x400e3401e10e05f6,0x1e62e100e301e61e,0x2e600330038d0330,0x8df3365e377e3433,0x3431e141e7f2e3d1,0xe12f3df13135e41e,0xe1df1e31e15f3df2,0x2df55004df364e3b,0xe37f6df7e313e332,0x3431e41e1f7f3365,0xd32e12e31e11e41e,0xe3a1e363e31e1b38,0x7df3e3732320e300,0xe360e3ce6df0e3ed,0x3e62ea2e3a31e100,0x4df31e62e12e313,0xe360e3811df0e34,0xf31313a3a31e6336,0x1a6363504df3604d,0xe35e615153e62ea1,0xe2031e23390e3a0,0xbe6df0e3fd7df0e3,0xe343122100e360e3,0xdf12232231e61e41,0x1e36262661212704,0xe31e6362e3911df,0x3e3732320e390e3a,0xe360e300e3dd7df,0x31e61e41e3431e10,0xa11df1e31e62e12e,0x6b3c443c1e6362e3,0x2fab31e060ab6b11,0x973df824df0e00b3,0xf0e0e83dfa24df00,0xab0e0893df0c11d,0xdf0b0b1e0624df1e,0xae53dfa024df9773,0x24df7d83df9d14df,0x7124df2853df24,0xb3693df003ebf3ab,0x6df724df6522df6a,0xf524dfc14df0e05f,0xf924df0914df614d,0xfe24dfe14df0463d,0xababf14dfa14df16,0x183dfb24df0b14df,0xdfd3ff24df224df0,0x14dfabab324df714,0x1df0234df034df08,0xebf00ab00893dfc1,0x5fababc24dfd24df,0x2273e2a1e2522df6,0xe20c3e26b4df3e21,0x4df2e272e213e2a3,0xe1c34df6e2b1e1a4,0x2822df9c9cd34df5,0x4df2e212273e261e,0xe213e2a4e263e20f,0x3e2b1e1722544df5,0x93b553b5e13b2b55,0x2e94b2e9499a99a9,0xe95ea71ea7aa9696,0xf2b52b4b52b1e450,0x44df3b0e54b5c34d,0x53b4543b4e11df40,0x7b24b1274b1e73b5,0x525524b7b24b4b21,0x2b4b112b0e7a774b,0x4b4b557b2b4b2b4b,0x2e70e21e7fbf10e7,0xf11df1244dff34df,0x55444df151344df1,0x24b1274b1e7922df,0x6524b3b24b4b213b,0xb112b1e7a0e74b62,0xb553b2b4b2b4b2b4,0xe2e34df5e71774b4,0xf3b1021df1644df0,0x13b553b13b51744d,0x12124b5b1002116b,0x6dfdc6df110330e0,0xf1ab12a6df0b115d,0xdf3ca9a914115a6d,0xdf11275b72127044,0xb0e15b1644df1244,0x15115b11614df555,0x10012124b5b10021,0xf1b17df103b31300,0xa6df3b10e6113a6d,0x3b3b13ba9a914116,0xb44df11275b72127,0x744df3b11344df11,0x3df5b944df5b1511,0xb3b5515115b0e1cb,0x2f96df3b167df3bc,0xb4b23b24b1b4b20b,0xb663b0b3b1b0b4b0,0xf3b3ba9a953b3b53,0x7144df7283df154d,0xdf444df2b34df272,0xf5515b15b3b3bd34,0x2b22df553b3bb22d,0xe2a3e20202e20272,0xe1348df2e2248df2,0x21e42b2e42a3e242,0x44df11121df1e127,0x4df3e2e44df21e1b,0xc154df2e2f44df05,0x1e0aa1e0d22df2c2,0xe0786df2e020099,0xb1e01e2e96df0e06,0xe23e01e2b0b2b2b0,0xb654df0b4e01005,0x991e0aa1e0132df,0x6df0e04e7df3e020,0xb1e01e2996df00d8,0x1007e23e02b552e2,0x1e0abf55b54df4e0,0x74e017e040098e07,0xb764df5e0c74df00,0x42b42b42b42b4112,0x54df12b12b12b12b,0xa0532dfa1f064dff,0x9aa4040165df42b0,0xf0b42b44992b0ea4,0xdf2b3b2b0b2b725d,0x431340722744d15,0x4b44664df4542b40,0xf221df1e42b2b2e4,0x403b42b0a04164d,0x4544992b0ea49aa4,0x2b145df2b745df2b,0x4722744245df66,0x64df4274df401343,0x2b0e44b442b42b45,0x264df24f1e4550e4,0xe0195df200a2b004,0xe0c85df0e0095df3,0x1e2d85df0e03b0,0x5e2022e05e2b0e01,0x64df364df15e0100,0x8df2b00632df75f4,0x8df20c85df2b0045,0x2e05e7df586df0c3,0xdf0886df1e0586df,0x1e20142b42b386,0x864df3e010102202,0xb0011e010d54df55,0xd85df2b00558df2,0x96df0e0650d38df2,0x2b0e050e0386df06,0x2202001e20142b4,0x474df864df01011e,0x2e0100854dfdd0df,0xe7f00e85df3b4e01,0x63e0837df3e061e0,0x8c0e04b0051151e0,0x558c164df8cb64df,0x515150072e0264df,0xe0e74df001eb51eb,0x3b832df55a64df12,0xdfcb658dfcb484df,0xf084dff85df3b364,0xb174df00b055eb7d,0xb864df01b03e7df1,0xdf0b1b1b0b086df0,0xf674df596df66b54,0x84df542b42bf54d,0x74df302727383df5,0xf974df300c1df018,0xdf556e3dfa64df34,0x2df55d64dfb7f932,0xf2b00758df2b0093,0xf0586df5e020095d,0x6df01b0786df586d,0xe2020042b42b0169,0xdf0012e0112e0103,0xb0ea49dd0df55074,0x86df882b42b44992,0x6df42b0a0aa40406,0x42b796df2b3b2b09,0x70e42b42b1e42b1e,0x430521df42427274,0xdf42b4b64df30401,0x991e0aa1e0454374,0xdf0e05e7df3e0200,0x2996df0e060e0786,0x2b42b42b0e01001e,0xe01005e2022e0454,0xdf2b00b7f550cf15,0x1b0e0203b2b00858,0x96df5053e0886df0,0x13e202004542b019,0x55e64df113e012e0,0x992b0ea4900e33df,0x5986df2b1b2b4544,0xf42b060664040566,0x70e451e450e4b96d,0x45621df42427274,0xdf44f64df1430304,0xdf5c584df3b45f33,0xdf3b3b464df5c958,0x6df88654df0e5184,0xf0606650505665b8,0xf774dfd96df5964d,0x5184df54542b064d,0x5721dff74df27275,0xe5d64df153030505,0xe5b7f0]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1:=[[w12,w1,w4,w20,w0,w2],[w12,w1,w4,w0,w15,w2],[w12,w1,w3,w6,w0,w2],[w12,w63,w4,w3,w0,w2],[w164,w1,w4,w3,w0,w2],[w58,w1,w4,w3,w0,w2],[w58,w1,w4,w0,w2],[w226,w1,w4,w3,w0,w2],[w141,w1,w4,w3,w8,w0,w2],[w141,w1,w4,w3,w0,w2],[w18,w44,w1,w4,w3,w0,w2],[w18,w34,w1,w4,w3,w0,w2],[w18,w39,w1,w4,w3,w0,w2],[w18,w25,w1,w3,w0,w2],[w18,w62,w4,w3,w0,w2],[w18,w1,w4,w36,w3,w0,w2],[w18,w1,w4,w11,w3,w0,w2],[w18,w1,w4,w9,w3,w0,w2],[w18,w1,w4,w3,w8,w0,w2],[w18,w1,w4,w3,w0,w35,w2],[w18,w1,w4,w3,w0,w2],[w18,w1,w4,w3,w0,w2,w511],[w18,w1,w4,w3,w0,w2,w118],[w18,w1,w4,w3,w0,w2,w16],[w18,w1,w3,w6,w0,w2],[w18,w1,w3,w0,w47,w2],[w18,w1,w3,w0,w2,w126],[w18,w64,w4,w3,w0,w2],[w32,w1,w4,w3,w0,w2],[w76,w1,w4,w3,w0,w2],[w76,w1,w3,w0,w2],[w142,w1,w4,w3,w0,w2],[w42,w44,w1,w4,w3,w0,w2],[w42,w34,w1,w4,w3,w0,w2],[w42,w39,w1,w4,w3,w0,w2],[w42,w25,w1,w3,w0,w2],[w42,w1,w4,w11,w3,w0,w2],[w42,w1,w4,w9,w3,w0,w2],[w42,w1,w4,w3,w8,w0,w2],[w42,w1,w4,w3,w0,w35,w2],[w42,w1,w4,w3,w0,w2],[w42,w1,w3,w6,w0,w2],[w42,w1,w3,w0,w47,w2],[w266,w1,w4,w3,w0,w2],[w266,w1,w3,w0,w2],[w594,w1,w4,w3,w0,w2],[w595,w1,w4,w3,w0,w2],[w87,w1,w4,w3,w0,w2],[w402,w1,w4,w3,w0,w2],[w600,w1,w4,w3,w0,w2],[w67,w1,w4,w11,w3,w0,w2],[w67,w1,w4,w9,w3,w0,w2],[w67,w1,w4,w3,w8,w0,w2],[w44,w1,w4,w3,w8,w0,w2],[w44,w1,w4,w3,w0,w47,w2],[w44,w1,w4,w3,w0,w2,w126],[w44,w1,w4,w3,w0,w2,w16],[w44,w1,w4,w6,w0,w2],[w167,w1,w4,w3,w0,w2],[w193,w1,w4,w3,w0,w2],[w194,w1,w4,w3,w8,w0,w2],[w34,w1,w4,w11,w3,w0,w2],[w34,w1,w4,w9,w3,w0,w2],[w34,w1,w4,w3,w8,w0,w2],[w34,w1,w4,w3,w0,w47,w2],[w34,w1,w4,w3,w0,w2,w126],[w34,w1,w4,w3,w0,w2,w16],[w55,w1,w4,w3,w0,w2],[w39,w1,w4,w11,w3,w0,w2],[w39,w1,w4,w9,w3,w0,w2],[w39,w1,w4,w3,w8,w0,w2],[w39,w1,w4,w3,w0,w47,w2],[w88,w1,w4,w3,w0,w2],[w406,w1,w4,w3,w0,w2],[w628,w1,w4,w3,w0,w2],[w69,w1,w4,w3,w0,w2],[w69,w1,w4,w0,w2],[w84,w1,w4,w3,w0,w2],[w82,w1,w4,w3,w0,w2],[w25,w1,w4,w11,w3,w0,w2],[w25,w1,w4,w9,w3,w0,w2],[w25,w1,w4,w3,w8,w0,w2],[w25,w1,w4,w3,w0,w15,w2],[w25,w1,w3,w6,w0,w2],[w25,w4,w3,w20,w0,w2],[w25,w4,w3,w0,w35,w2],[w62,w4,w3,w0,w2],[w59,w4,w3,w0,w2],[w197,w1,w3,w0,w2],[w102,w1,w4,w9,w0,w2],[w102,w1,w4,w3,w8,w0,w2],[w102,w4,w3,w20,w0,w2],[w656,w1,w4,w3,w0,w2],[w232,w1,w4,w3,w0,w2],[w198,w1,w4,w3,w8,w0,w2],[w52,w1,w4,w11,w3,w0,w2],[w52,w1,w4,w9,w3,w0,w2],[w52,w1,w4,w3,w8,w0,w2],[w52,w1,w4,w3,w0,w15,w2],[w52,w4,w3,w20,w0,w2],[w52,w4,w3,w0,w35,w2],[w271,w1,w4,w3,w0,w2],[w38,w4,w3,w0,w2],[w33,w1,w4,w11,w3,w0,w2],[w33,w1,w4,w9,w3,w0,w2],[w33,w1,w4,w3,w8,w0,w2],[w33,w1,w4,w3,w0,w15,w2],[w33,w4,w65,w3,w0,w2],[w33,w4,w3,w20,w0,w2],[w33,w4,w3,w0,w35,w2],[w155,w4,w3,w0,w2],[w325,w4,w3,w0,w2],[w170,w4,w3,w0,w2],[w1,w83,w4,w3,w0,w2],[w1,w129,w4,w3,w0,w2],[w1,w95,w4,w3,w0,w2],[w1,w276,w4,w3,w0,w2],[w1,w278,w4,w3,w0,w2],[w1,w330,w4,w3,w0,w2],[w1,w104,w4,w3,w8,w0,w2],[w1,w104,w3,w6,w0,w2],[w1,w331,w4,w3,w0,w2],[w1,w130,w4,w3,w0,w2],[w1,w146,w4,w3,w8,w0,w2],[w1,w28,w4,w11,w3,w0,w2],[w1,w28,w4,w9,w3,w0,w2],[w1,w28,w4,w3,w8,w0,w2],[w1,w28,w4,w3,w0,w15,w2],[w1,w28,w3,w6,w0,w2],[w1,w28,w3,w0,w47,w2],[w1,w28,w3,w0,w2,w126],[w1,w13,w3,w0,w2],[w1,w131,w4,w3,w0,w2],[w1,w60,w3,w0,w2],[w1,w157,w3,w0,w2],[w1,w19,w4,w11,w3,w0,w2],[w1,w19,w4,w9,w3,w0],[w1,w19,w4,w9,w3,w0,w2],[w1,w19,w4,w3,w8,w0,w2],[w1,w19,w4,w3,w0,w15,w2],[w1,w19,w3,w6,w0,w2],[w1,w19,w3,w0,w47,w2],[w1,w121,w3,w0,w2],[w1,w336,w3,w0,w2],[w1,w337,w3,w0,w2],[w1,w4,w719,w3,w0,w2],[w1,w4,w234,w3,w0,w2],[w1,w4,w158,w3,w0,w2],[w1,w4,w280,w3,w0,w2],[w1,w4,w17,w3,w0,w2],[w1,w4,w36,w3,w0,w2],[w1,w4,w14,w3,w0,w2],[w1,w4,w203,w3,w0,w2],[w1,w4,w85,w3,w0,w2],[w1,w4,w173,w3,w0,w2],[w1,w4,w78,w3,w0,w2],[w1,w4,w132,w3,w0,w2],[w1,w4,w342,w3,w0,w2],[w1,w4,w105,w3,w0,w2],[w1,w4,w147,w3,w0,w2],[w1,w4,w346,w3,w0,w2],[w1,w4,w175,w3,w0,w2],[w1,w4,w751,w3,w0,w2],[w1,w4,w205,w3,w0,w2],[w1,w4,w281,w3,w0,w2],[w1,w4,w206,w3,w0,w2],[w1,w4,w460,w3,w0,w2],[w1,w4,w159,w3,w0,w2],[w1,w4,w347,w3,w0,w2],[w1,w4,w65,w11,w3,w0,w2],[w1,w4,w65,w9,w3,w0,w2],[w1,w4,w65,w3,w8,w0,w2],[w1,w4,w65,w3,w0,w2,w16],[w1,w4,w106,w3,w8,w0,w2],[w1,w4,w106,w3,w0,w2],[w1,w4,w11,w3,w241,w0,w2],[w1,w4,w11,w3,w20,w0,w2],[w1,w4,w11,w3,w124,w0,w2],[w1,w4,w11,w3,w6,w0,w2],[w1,w4,w11,w3,w8,w0,w2],[w1,w4,w11,w3,w0,w35,w2],[w1,w4,w11,w3,w0,w47,w2],[w1,w4,w11,w3,w0,w15,w2],[w1,w4,w11,w3,w0,w2],[w1,w4,w11,w3,w0,w2,w118],[w1,w4,w11,w3,w0,w2,w126],[w1,w4,w11,w3,w0,w2,w300],[w1,w4,w11,w3,w0,w2,w301],[w1,w4,w11,w3,w0,w2,w16],[w1,w4,w11,w3,w15,w2],[w1,w4,w11,w0,w15,w2],[w1,w4,w31,w3,w0,w2],[w1,w4,w73,w3,w0,w2],[w1,w4,w235,w3,w0,w2],[w1,w4,w283,w3,w0,w2],[w1,w4,w236,w3,w0,w2],[w1,w4,w176,w3,w0,w2],[w1,w4,w9,w3,w151,w0,w2],[w1,w4,w9,w3,w20,w0,w2],[w1,w4,w9,w3,w93,w0,w2],[w1,w4,w9,w3,w6,w0,w2],[w1,w4,w9,w3,w8,w0,w2],[w1,w4,w9,w3,w0,w35,w2],[w1,w4,w9,w3,w0,w47,w2],[w1,w4,w9,w3,w0,w26,w2],[w1,w4,w9,w3,w0,w15,w2],[w1,w4,w9,w3,w0,w2],[w1,w4,w9,w3,w0,w301],[w1,w4,w9,w6,w0,w2],[w1,w4,w9,w0,w15,w2],[w1,w4,w70,w3,w0,w2],[w1,w4,w70,w0,w2],[w1,w4,w207,w3,w0,w2],[w1,w4,w207,w0,w2],[w1,w4,w468,w3,w0,w2],[w1,w4,w284,w3,w0,w2],[w1,w4,w284,w0,w2],[w1,w4,w350,w3,w0,w2],[w1,w4,w160,w3,w0,w2],[w1,w4,w3,w469,w0,w2],[w1,w4,w3,w133,w0,w2],[w1,w4,w3,w237,w0,w2],[w1,w4,w3,w238,w0,w2],[w1,w4,w3,w239,w0,w2],[w1,w4,w3,w48,w0,w2],[w1,w4,w3,w54,w0,w2],[w1,w4,w3,w287,w0,w2],[w1,w4,w3,w288,w0,w2],[w1,w4,w3,w148,w0,w2],[w1,w4,w3,w477,w0,w2],[w1,w4,w3,w798,w0,w2],[w1,w4,w3,w149,w0,w2],[w1,w4,w3,w210,w0,w2],[w1,w4,w3,w116,w0,w2],[w1,w4,w3,w150,w0,w2],[w1,w4,w3,w812,w0,w2],[w1,w4,w3,w68,w0,w2],[w1,w4,w3,w123,w0,w2],[w1,w4,w3,w178,w0,w2],[w1,w4,w3,w79,w0,w2],[w1,w4,w3,w152,w0,w2],[w1,w4,w3,w20,w8,w0,w2],[w1,w4,w3,w20,w0,w2,w16],[w1,w4,w3,w40,w6,w0,w2],[w1,w4,w3,w40,w0,w2],[w1,w4,w3,w124,w0,w2],[w1,w4,w3,w77,w0,w2],[w1,w4,w3,w10,w6,w0],[w1,w4,w3,w10,w6,w0,w2],[w1,w4,w3,w10,w0],[w1,w4,w3,w10,w0,w2],[w1,w4,w3,w93,w0,w2],[w1,w4,w3,w135,w0,w2],[w1,w4,w3,w6,w8,w0,w2],[w1,w4,w3,w6,w0,w2],[w1,w4,w3,w6,w0,w2,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 2072) (nx := s17_x_6) (decHints s17_P 14571 [0xe10e3991100e10,0x2b2b0e04e1010101,0x4b42b42b2b4b42b4,0xbd1df1137e173371,0x674df1313574df13,0x110b32dfc8f774df,0xc86df101100e3110,0x1e1a96df101100e1,0x4ec4b131314ec4ec,0xe02e173372e14ec,0x2dfd8ff74df974df,0x44e01313d74df1c3,0x8df2e0622e0195df,0xe0300d38df2e0c3,0x35e03002005e41e2,0xe0f184df084df7e2,0xdf3e020092b00bbf,0xdf0e0458df0e0758,0x1e2558df0e0858,0x42b42b42b42b0e01,0xf15e01005e2022e0,0x32df85f584df484d,0x21e0991e0aa1e0f,0xf0e06e7df3e0661e,0x996df0e030e0186d,0x7b4b7b0e04b001e7,0xe70072e04b557b4b,0x7e3df5e0784df005,0xa1e0042df55684df,0x771e021e0991e0a,0x60e0786df0e033e,0x4b0e01e7e86df0e,0x557b4b7b4b7b007b,0xe070194df070e04b,0xf0e0094df0e05e70,0x8e3df0e050e0a93d,0xf4b0642df55e84df,0xdf70b84df7b0294d,0x4df0094df0770194,0xb7b1e7d84df050c8,0xdf5e74b557b4b7b4,0x2aa1e2742df55f84,0xe200e23201e27220,0xb0e260e24b0e24b0,0xa2b2ea13312a3e24,0x24b2e24b2231e21e,0xf994df313131311e,0xb0b942df43fa94d,0x5df3b0b0ba58dfcb,0xf0b667df0b1b0b88,0xb50b0b70b0b406d,0x34df6b676df776df,0x94df0b2bb94df0bb,0xb5af0b520b20b6bc,0xe0b15b10b1b1b0b0,0xaa1e20b0b50bc7f0,0x200e23201e2991e2,0x11e22b2976df2252,0x2b552b0b2b2b0b1e,0x20c2e20af2e211e2,0xb1002c7f0b50b5e1,0xaa11001212065df4,0x3b14b10330119911,0x74b0e21711a05df1,0xb0b4bca4df0b12b7,0x2e12b12b5a4df554,0x7972a24b14b2e12b,0x990b0ea0b97a7292,0xe0bb15df440b2b0b,0xb72b0bc15df0b3b0,0xb5b110b770b0e20,0x4b2b2b4a4df0b50e,0xb4b2b0b2b0b0b2b,0xbf94df4b2b0b2b0b,0x2b22b23b4b2b2a20,0xe2b992b0ea2b9aa,0x45df662b5551f44,0x114b774b0e22b755,0xe2b0b4bda4df0b5b,0x2b2b4b2b4bc34df3,0x2b4b52b54b2b52b5,0xba2aa2b2b272b74b,0x52b20e71424122b2,0xf10e70e2875df2b2,0xc2e77b4df3e79b4d,0x4df0e2b1e12b0e70,0x1df16b2b551e2b1a,0xf556b1510a4df182,0xe213e2a2b22c42d,0x5df0e23b0e27b221,0xb2b0b1e11e22b238,0xaf4e211e21e2b0b2,0x4df0b5e1271f1e21,0x8df2b22d42df0b2a,0x8df22385df2b22b5,0x250e252121265243,0x270c2e21e2b22b0e,0xe120c0e22af0e212,0x10b0b1122780f571,0x485df3c11c58df41,0xe0723270b700211,0xb10b10013dd6df31,0x2b4b0b16b376df1a,0xb2e1270b721270b,0x4df0b50b0e10b6b1,0x110b7a4df10b1171,0x1585df3b11d58df4,0x1212567df5b10021,0x510013827df310e0,0x476df576df10e611,0x5b4b2b4b2b10a4df,0xb4df11275b721271,0x15fd0c0e13af2e11,0x5b0e10b5bfa4df0b,0xbe58dfcb0b0b1511,0xb1b0b685df3b0b0,0x20b2006df0b767df,0xe61e0b70b7262667,0xf6b676df776df0b0,0xb4df0b2b4b0bd34d,0xb0b270b720b276b2,0xb15b10b1b1b0b50,0xa2b90b0b50b80f0e,0x6df442b88992b0e,0xb3b2b7b4b2b4b2b1,0xb1a4df2b2b876df2,0xb4b2b0e0b2b0b0e2,0x27274b782b82b4b2,0xb2b14b15b4b2b22b,0x55ea4dfb1f0b4df2,0x1e2991e2aa1e24b,0xe260e272200e232,0xb0b1e11e272976df,0x271e22b552b0b2b2,0xb50b5e1271e274e,0x2b22f58df2b2280f,0x5253e2521210e23b,0x2122b552b25976df,0x3e12753e250e250e,0xa2b92280f7570b0b,0x6df442b52b992b0e,0x626652525660e520,0xe52b2b5a76df52b2,0x7571e52b552b52b0,0x1519a4df55b25272,0x3b55043df0b50b15,0xdf5c068df5cdb4df,0xdf654df883b3b2a4,0xe5306df153df867,0xc5b76df56a4df566,0xb552bf94df0b4df9,0x82755858553b4df4,0xb921df7a4df27872,0xb580f50b50b1515,0xe202785df2b4e20b,0x2722c28df3e20202,0x22b22b2e1338df2e,0x21df1e12725e2b1e,0xdf3e21e11b4df11a,0xb4df2a4f0c4e2ce1,0xe2152df53f3b4df2,0xe1438df2e260e279,0xe2b1e22b20b880b1,0x80b2722e12e21e11,0xc4e27ae20c1e280b,0x2e2b1e1a38df5e20,0x2e25e11e22b22b55,0x2443df3e21b551b1,0x10e213e292b0e272,0xf0e2f58df0e24b22,0xb0b1e11e22b2b58d,0x4e211e21e2b0b2b2,0xb5e1200f1e24d0df,0x90b252df0bdb4df0,0xdf7ba0baacc4df4b,0x272bc4df767992c4,0x30b37c4df00b6677,0xb6520b0e703c4df,0xdf1e7976df4c4df6,0x4b0b4b7b4b7b7e34,0x774b557b4b0b7b4b,0x3e7bc4df3e7ac4df,0xc4df5c4df0b0e70c,0x4df0bc21dfb21df9,0x8c4df0b9e3df556c,0x1e2452df352df0b5,0xe23201e271e2aa,0xb0e260e270e290e2,0xe12a2e26d4df2a24,0x210e2121ea2b2ea1,0xe24b0e24b0e24b0e,0x4df8d4df5e1224b0,0xfa2aa2552df9cf9d,0xb24b24b212126d4d,0xa7d4df3ea11a4b24,0xdf1d21df1ad4df1e,0xd4dfcd4df12d1bd4,0xe2aa1e2652df63fd,0xe200e23201e2991,0xe260e272025e7df,0xb13311e22b2766df,0x231e242b42b42b42,0x13129d2e25d0df2e,0x1e4df13130e4df13,0x2752dfacf2e4df,0x1191a100121254b1,0x905df1d05df10330,0x2b774b0e217114b1,0xb7e4df4bae4df4b1,0x2b2e12b12b52f664,0x4b52a24b0e14b0e1,0xe2b9aa9aa522b25,0x2b825df0ba15df44,0xe22b72b4b4b2b0b,0x4b2b2b5b114b774b,0xb2b4b2b2b6e4df66,0xe2b4b2b4b0e2b4b2,0x97a72927972a24b0,0x2b5442b669950ea5,0x750e22b70e6552b5,0xb3b4b3b4b3b114b7,0xb4b2b4b3b52b5562,0x1e6552b52b0e62b2,0x125a2a52757852df,0xe20e755252b21424,0x4df3e72f4df10e70,0x2b1e12b76762e71f,0xdf1e50e2b5e4df0e,0xe515151e21df14e4,0x255b1002113c1411,0x1fc6df10330e0121,0xb4b2b14e4df6b10b,0xf0e1275b721274b2,0x665b0e15bab0e14a,0x66514115b11814df,0x5310e07232757002,0x2b15eb6151510013,0x757212713b4b2b4b,0x2e6150e1de4df112,0x61db3df5bce4df5b,0xf665cb53b10e65b1,0x720b25753df5b54d,0xb0e50b70b721b275,0x2b4b2b3b56550b51,0x75721b275ee4df4b,0x6615b15b0e6551b2,0x2b9952df1e6952df,0x5df440e2b992b0ea,0x522b2d26df882bdf,0xb2b4b2b54b52a2aa,0x4b2b4b2e2b5e4df2,0x74b74b2b4b2b4b2b,0xb15b4b0e2b22b272,0x24b66be4df2b2b14,0xe23201e290e2a0e,0xe27262250e250e20,0x271e21e61e2b1e11,0x2e25e61e164e272e,0xe263e20202e2022b,0xb22b2e1722e26df2,0x12722b552e2b1e22,0xe1de4df11f21df1e,0xdf264e2de1df1e21,0x6dfce2b52df55ee4,0x1e2b1e172265e2f2,0x21e12b552b1e22b2,0xe21b551b2722e12e,0x3201e270e2a1e263,0x60e250e250e200e2,0x1ea1e1a2e2a260e2,0xe250e210e2123e6,0xe61e12260e260e25,0x26252521212a2a25,0x14f4df3e62ea11a6,0xe2a0e25e61031df,0x250e200e23201e29,0x1e252620260e250e,0x1e21e642b42b1331,0x663131262e252e23,0xe290e2a0e22e6363,0x70e250e200e23201,0x1e11e25260e260e2,0x252e211e21e61e2b,0xa5a5955e61e1262e,0x35051e727250e795,0xf4e7556565250535,0xb7b4b7b4b7b7f34d,0xf4df774b2e54b7b4,0x1e753e7cf4df2e7b,0xf131dfaf4df8f4df,0x11e59f4df2e5b93d,0x7727273790e1a0e,0xf16160e12e031310,0xb4b0b01101e7506d,0x70771704b557b0b7,0xb50b10101001007e,0x3790e1a0e1c52df0,0xe100313100772727,0x1101e70e050e150,0x717701e54b7b4b7b,0x510010010108e707,0x72b6b40076b4111e,0x40b46b40330e0474,0xa4a91414bf5df4ab,0x6b27276b411a96b9,0x6b41914df556b114,0x2b907df4007540e1,0x43927df340e04747,0x64af5df4c17df400,0x373df9a4a9141456,0x726f4563df1414a9,0xf105df6b41e54272,0x1541331df4116b11,0xf5df5b67df0e5cb5,0xb57572b1b570b79,0xb0e56650b51b0b2b,0xb9a6ba9663dfcb53,0xdf16b27276b6ba96,0xbcb6b1e56b5511c1,0xcbe38df0a6dfcb5c,0xb03b3b295df5cb,0xbcb01b09e7df1bcb,0xcb0b1b1b0b9e5df0,0x3df3bcb3b3f5df66,0xf54dff05dfa9a976,0xdf3b3b303014b14b,0xdf3b3bb05df9b262,0x2b774b0e21711262,0x202210106b884b1,0xf5df554b0f5df14b,0x14b0e1a1190e12b5,0x5df14b303014b1e,0x774b0e2170e13b1e,0x4bce5df4b1b4b12b,0x14b0202210103b66,0x11a1190e12b7f5df,0x5df30301e14b114b,0x3b5c14b543df11c0,0xc5cf38df1a6df5c5,0xde5df885c3b3b555,0x60663b03b03b663b,0x3b5c3b8f5df3b5c0,0x64df015dfa9a93b,0xbb05df303014b14b,0x41700e30e3b9b0e3,0xe18df400e477440,0x11446f5df4044044,0xb2b0e06e493390e4,0xb12b14b2b2b12b14,0xf05df34434434342,0x1e0462dff0f015df,0x48df21e0661e03,0xf0e0ae7df3e0771e,0x1e9a0e030e0ae5d,0xb0e02b005e90092e,0x2b3b2b7b2b7b2b7,0xfae3df2e0c93df2e,0x1e0662df3b3b315d,0x148df21e0991e03,0x60e0a0e033e0771e,0x92e01e9ee5df0e0,0xb2b7b0e02b005e90,0xdf2e02b3b2b7b2b7,0x515dfbe3df2e0d93,0xb0b1b0b862df3b3b,0x5df0b077df0b50b6,0xf0b3b0b0b90b0bc9,0x863dfcb0e5df1e5d,0xe0b46f0b3ba0ba0b,0x42c1df40b0b4b6b0,0xe40b0b3b0b9b0e0b,0x933a90b900a6b110,0xb40043ed6df340e0,0xb9a4a9ed5df4ab40,0xb4b2b0b0b2e4a90,0xf0b3b0b0e40b6b0b,0xbe15df40b44a14d,0xfc07df400a5110e4,0x7df340e04a4af67d,0xd5df6643b40043a2,0x1e4a9473df9a4a9f,0xb2b4bb9f0e4963df,0x43bacac164df42b4,0xf0e40b50f925df0b,0xb0b1b0b43b44a31d,0x5df0b177df0b50b6,0x90b966a669a0baa9,0xdf1e5df0b0e61e0b,0x9a0ba9a63dfcb0e5,0x2b0b0b3b0b0ba90b,0xe0b43c1df40b0b4b,0xb0b425df3b0b9b0,0x2b2b5b114b722788,0xb2e5df554b7b2b4b,0xb2ba9a982b82b2b4,0x2b46b2b4b0e0b2b0,0x2b6b6ba25df2b4b4,0x114b72272b4b2b3b,0xa2ba3b664b2b2b5b,0x3e5df2b4b22a222b,0xa9a92b2b4b2b2b4b,0x25df1e2b4b2b2b4b,0x643df0b2b0b42b42,0xc55c4a6df5882b4b,0xe3bb95df5c277df5,0x5c4e5df3b5c3b660,0x25dfa9a983b83b3b,0xdf2b4b2b4bf94dfa,0x3b4325dfb31dfe15,0x9b3b0b425df3b0b4,0xe9a35df9690b0b3b,0xb77b20b22b70b662,0x235df30b3635df00,0x5df60b63ba0b0e90,0xdf3e9935df3e9a33,0xb2b7b2b7b5e9a35,0x3b2b7b2b0b7b2b2b,0x31df41f435df0b2b,0xb3b535df0be31dfd,0xb3b735df0bce3df3,0x110e4d62dfc62df0,0xa4a3b2c6df400a6b,0xb41d6df40330e04,0xdf9a4a9044df43c4,0xe41c0df0e4a9a73,0xdf0e43bf2b52b5ab,0x43bf44b14df66345,0x33a93b900a511466,0x43b400433b340e09,0xa93b9a4a93b4643b,0x52b50e643b43b1e4,0x5df0e6ac264df42b,0x4eb3df96f945df34,0x6f62df640e64bf46,0xa3bcb3bcb5cb3b56,0xb90b9a1ba93b9a0b,0x63b3b0b3b1b0e3b0,0x3b9a1ba93bcb3bcb,0xb52b50e63b3b1ba9,0xf6644c1df4345df2,0x2755072df2e6072d,0xba6b884b5b114b72,0xb3b2b4b22a222ba2,0xa2ba92b4b2b4b1e2,0xb54b552b52ba92b9,0x42b4545df2b4b0e2,0x960e92b66845df55,0xb73b22b22b73b996,0x3ba3b03b33b33b03,0x9555df6e9a3b63b6,0x7b2b7b6e9655df2e,0x2b2b3b2b7b2b7b2b,0x455df155df2b2b3b,0x55df3be93df841df,0x391e3b355df2e3b2,0x43400742424743e9,0xd95df46460e42e03,0x4407e90994901e9,0x2b3b2b7b0b7b2b0b,0xb3b0b4040400400,0x47499696939272df,0xe40034340074242,0x4901e90e03b0e43b,0x7b2b7b04407e9099,0x40402b3b2b3b2b,0x91e031e01e3b4004,0x7df3e0771e021e09,0xe060e0395df0e0be,0xdf090e01e7595df0,0x70e05e90e090f55,0xe05e70e070e55df,0xe0f93df0e0d55df,0x55a55dfde3df0e05,0x990f55df90372df,0xc55df0770e55df7,0x1e7955df050855df,0x2df55b55df5e75e9,0xe74e9a65df92947,0xb3665df00b77272,0x65df0b0e70365df3,0xa85df465df60b652,0x5df3e9965df991e7,0xbae7865df775e9a6,0x5df0b941df765df0,0x50b550bee3df5556,0xe799696929572df,0xdf50535350577272,0x996e755b3f0e5265,0x6e9075df2e9f65df,0xfc65dfae7e65df77,0xe50a3dfa41dfd65d,0xb6b0074411672df6,0xb0e06b76b7477df6,0x6b0b006b3fd6df36,0x4c65df6bab6b0b6b,0xb11a96b9a6ba9411,0x44276b72b6b276b6,0xb118b6b4e4df0e6b,0xe16b6b1c14df556,0x677dfd07df500744,0x53b27df350e05757,0x65565df5d17df500,0xb9af75dfa9411456,0x85df3b13b13ba93,0x527572b975df273b,0x550a4df554a75df4,0xb8af775df6b1e5eb,0x515515bf275df116,0x5d08df777df1e53b,0x570b7b55dfa55df5,0x5df0b5757de7df1b,0x53b56650b51b0b26,0xb9a6ba93b185df0e,0x7575e75df3b6ba93,0xf16b556b52b6b272,0x116b1e56b5515c1d,0xcd55df01c0e31014,0x37331717765df881,0xf1b1b1cb65df11c3,0xe19dc41140e1d65d,0x27271711c11411a3,0x75df1e16b111c2b1,0xe2151675df18b12,0xe7477e55df02e707,0x14e65df2e7865df2,0xe2a20e411285df14,0x140e72e42b1e4a40,0x41a75df41d41df44,0xdf0e4242b75df441,0x5df42442c75dfd75,0xe101191872df55e7,0xdf2e9191f55df091,0xdf1e1f65df2e9965,0xe14b121e123e1285,0x2e1cd1df01fe14b2,0x99972df3b3b185df,0xf2e9a99a65df8e9a,0xb4b4b2b1e44b075d,0xaa20ea1a4df2b4b2,0xb4b2b4b4b6d4dfa2,0xa4f41df46b5e4df2,0xe943b4085df1aa1a,0x91eaa72df3b3b6b0,0x785df216e9119922,0x27b27b27b2483df1,0xf1151df1485df23b,0xb3b685df13b1585d,0x9019109229c72df3,0x583df1195df206e,0x101023b27b27b27b,0xdffe3df101e85df0,0x1e7e72df3b3bf85,0xb63df0ea06e700e7,0x95df404040405ea0,0xdf003b00f72df552,0x937df3e064e09a6,0xa0043b43b1e063e,0xe043b43b43b43b2e,0xe3b6c3b5b6c5b6c1,0xbaa6df53e3b43e01,0xb041b400b0cb3b53,0x3b0b3b1b0b40b403,0x93b3b795df3b3b66,0xe3b303014b14ba9a,0x12e0cbf1e3bcbf1,0x42e042e0755df32e,0x35e03005e11e31e0,0x382df3b3b795df5e,0xe020e031e0661e0,0xe030e040e043e07,0x1e05ea2e0a001ea9,0x3b4b3b4b5b4b5b4b,0x1e0aa1e01e3b46e0,0xe033e070e020e03,0xa001ea40e060e09,0xb5b4b0e04005ea2e,0x42e05b4b5b4b5b4,0x95fb95dfa95df42e,0x50b6b0b3b0b582df,0xb615df0b487df0b,0x3b0b735df0b0ba0b,0xb3b3bf95df355df,0xb2b1e0b90b90a5df,0xb6c1dfe95df0b0b7,0xb3c0e0b3b0b3b1e0,0xa339a0ba0096b110,0xb30e6df30b0e0,0xba9155df0bab0b44,0xb43c8a5dfa90b9a0,0xfb0b0b4b2b0b40b0,0xb4e14df0b3b0b44,0x3b00951153b3b40b,0x3b93b9387df017df,0x3b3c27df33b0e0,0x5df3b3b0e63b3b44,0xba93b9a9a5dfa925,0xba5df40e3baa5df3,0xc8c8c2b4b2b4b43b,0xbf1f7a5df0b0e3b6,0x3b4551df2a5df440,0xb50b6b0b3b0b43b,0x90b9515df0b587df,0xe61e0ba0ba66966a,0xbca5df355df3b0b0,0xe0b3ba90b9a0ba93,0x47c1df40b0b4b2b1,0x480b0b3b0b3b0e0b,0xf4dc4403301c111c,0x4455df1b1bdc055d,0xbec4a949a4a9481e,0x2a5df1e40b42b444,0x2e943b46a5df4fb4,0xe9a99a9900e9094b,0x2b2b42b44b555df2,0xb2b4b2b4b2b4b1ea,0x51df48a5df0e92b4,0xdf1ea43b4aa5df48,0xf3b3bca5df2eadd1,0xa99a3e94b2e9982d,0x44b655df2e9f45df,0x2b4b3ea0b880b2b4,0xd3df2ea4840b2b4b,0x80b0e943b4ba5df9,0x3ba6a66aa92ea80b,0xb74b20b23b70b9,0x63b90b0ea03b3434,0x3b3ea3b5ea93b60b,0x6b0b564df444b3ea,0xf40b3b4b3b4b0b4b,0xb3b0b43b43b4951d,0xe909901e93b3b0b3,0xb2b7b2b7b07b2b05,0xdf08b5df02b3b2b7,0xf3df03b5b5df01a3,0xf3b3b6b5df1f3df0,0x96b116bababe82d,0x3c9f77df5c6df3c0,0xc31e6df33c0e03c9,0xd6df3d6df3c0b003,0xdf44435df0b3c3c6,0x3c9abc5dfa93c8c5,0x3cdc5df3ccc5dfa9,0xb6bf2b52b54abab4,0x4f14df66cb5df44f,0x951156646bfdb5df,0xe0a339a117dfa00,0xf3b003b3e27df33b,0x5df64535df3b027d,0x93b9aec5dfa93b9c,0xd5df0e3bfc5df3ba,0xc8c2b52b540e63b0,0x7c5dfcb5df0e66c8,0xf1c5df640c3df9af,0xe60c5df40e6f51d,0xd87df3b53b1b6df5,0x9a1ba90b9315df3b,0x7df1b3b0ba0ba93b,0x63b735df0b3b3bbc,0xa93b1d5df3bac5df,0xb0e63b1ba93b9a1b,0x1df4cb5df2b52b53,0x192df0e60c5df48c,0xc111c41b192df1e6,0x494941f88dc03301,0xe4e35df4dc33933,0x4a949a4a91b0e4dc,0x5df42b445ec441b4,0xf44fb41c5df1e4db,0x79466465c5df6c5d,0x450e9a7e9a9970e9,0xb1ea1e52b52b52b4,0x5dfa6a60ea7b2ea7,0x549c5df4261df48c,0x2e9492df55ac5df4,0xdf2e9a9900e9094b,0x2b2b42b44ba99935,0xb4b2b4b2b4b2b2ea,0xdf4cc5df0e92b4b2,0x1ea43b4fc5df4361,0xd5dfa6a60eaed1df,0x94b2e9592df3b3b1,0x44ba99a99a35df6e,0x2b3ea2b4b2b4b2b4,0xdf2b4b2b4b7d4dfa,0xfad3df2ea41b4dc5,0xb3b1b0e943b40d5d,0x51e69e9a6a6aa1b3,0xdf1e62b52b52b52b,0x3df461df4d5df3d5,0x61e909901e95e62a,0x1e62b52b5052b01e,0x6603a3df05d5df0,0xf6e71e65e91e73e6,0xd5df6d5df3e63a4d,0x6a5e64a3df561df7,0xf2eaf63df7ea60ea,0xdf2dd5df74b4ea36,0x4340995df74b2354,0x2df63b93b0605df3,0x444b0ea9335df669,0xdf4b2e5df4b664df,0xdf6e4df4b3b4b4a4,0x4fd5df4861df4ed5,0xb3b0e5df1e5df43b,0xa90ea9a692df73f3,0xea0073df0ea01ea3,0x40074b20b26b70b7,0x5df9e5df0b2e0343,0x815df715df60b6be,0xdf4b0b4b6b0b0440,0x4004007e4df4bce5,0x2df0bde5df0b4040,0xea01ea3a60ea6ab9,0x5df74b7ea0173df2,0x340074b2554df22f,0xdf9e5df8e5df0034,0xd9fac0df3f7df4f5,0xdf41e0805df705df,0xf5df4b764df046f5,0x2f4b3b4b5a4df4b5,0x3f5df40040040405,0xa0a0e0c92df3b3b,0x5ea2e0a001e70e03,0x40e043e070e020e0,0x5e7071e040e060e0,0xdf559f5df45e0400,0x1e72a2b92ea9ad92,0x73ea2b3ea2b1ea7a,0x2b343400b772720e,0xf2b60b652b0b0e70,0x4961df40bbe7405d,0x2df0b50b454af5df,0x77a2e72a60ea6ae9,0xe74ea2b2ea2b1ea,0x2b50534340577272,0x4bf5dfee7552b0e5,0xbcb2e545454a61df,0xb00cf0e542b42b53,0xb0b10b105011b100,0x55cf5df556650b51,0xb1e56b5530302727,0x5e432232e011e06,0x12e012e0ef4df32e,0x33233232336e0300,0x10e0d7f55cf5df2,0xf5df2b1e01221001,0x621e01e5a15df2bd,0x30e010e013e031e0,0x1121212e020070e0,0x10e01e516e02112,0x6df2b1e01221001,0xb206df2bb15df2b1,0x1e0c28df21e051f2,0xe060e070e033e03,0x212121212e02001,0x6df006df12e012e,0xb3bcb0b3a2dfe8f3,0xb0b7b4b0b144df50,0x518dfaa7df0b0b50,0xb494df394df0b0b,0xf50b8c4df0b0b20b,0x6df0b55706df9f4d,0xdf0b550e0b70b780,0x50b51e0b9c1df606,0xb244df6b43c40e0b,0x76b0b0bbd0b2b4b0,0x2337d97df0b0b00,0x1000b32e6df30b0e,0xb278f4df0bab0b1,0xb416df270b7b16df,0xb6b516df10b0b16,0xb1224df0b50b118b,0xb344df543b4510b0,0x7556c6c4b2b4b2,0x57579a7df417df5,0x5110053037df350e,0x7e16df616df27566,0x55916df716df5275,0xb55eb1e515816df1,0x6df110ba6ff06df0,0xbcb0b1551b61dfa0,0xb2b4b0b444df50b3,0x8dfba7df0b0b50b0,0xf84dfe84df0b0b61,0xb20b2667660b70b7,0xdf9f4df50b0e61e0,0xb7026df0b275f16,0xc1df10b550e0b527,0x1c0b0b50b50e0b1a,0x184b112b11c4dc4,0x1c11094df01c0e31,0xf4df1b1b1c7f4df1,0x127181e1226df11a,0x10b11b12717126df,0xe06df18b1a06df1e,0xb14b12b72b1e7151,0xb2b2b7b227b2b4b4,0x2e7074b552b4b2b4,0xe2594df77194df0,0x416df0e7bf4df2e7,0xe61dfd61df226df1,0xdf151916df716df1,0xdf126df2a16df2f3,0xdfd16df2fe1dfee1,0xdf2b4f5e2f552c16,0x12b1e76a2df55f16,0xb227b2b0b880b4b1,0x70e23e74b552b2b7,0xf4df2e764f5f4df7,0xf12126df211810bc,0xb0e7151816df0e3d,0xb1e720e521b80b80,0x2e54b2b4b2b4b112,0x52e70e23e755227b,0x511b1516df74f577,0x2e5704df12521151,0x4b7b4e7843df5252,0x557b4b7b4b7b4b7b,0xfc26df726dfbe74b,0x55926df5a3dff61d,0xb2df55b26df3f3df,0xf2255a0b95a590b2,0xb905df112b5544d,0x270b1e50b2bd26df,0xdf35100b75522625,0xe2a84df05531718,0x26df217560b6570b,0x255f26df220b251e,0x1071df10b20e5252,0x1e7550b550b1515,0x57b4b7b4b7b07b4b,0x36df06e700e704b5,0xf4f3df0506a3df08,0xea1e74b2df55636d,0x4271df4a36dfbe79,0xf55c36df454b36df,0x44df6b43c46b7b2d,0x76b6b4b2b4b2b6,0x6b76b75a7df6b6b,0x8d6df6b6b0b0330e,0xb27115c4df0b6b6b,0x56df276b7a56df6,0x118b6b16bab10e6b,0xb16b6b1324df666b,0xdf11eb55ebeb55b5,0x6c5b5b6cac5b5744,0xe6ac6cac6c5b6c11,0x1b7df517dfebeb50,0x5eb5b313eb152131,0xeb5156df215eb5eb,0x756df356dfeb1121,0xeb5556df15eb1eb1,0x3df5b146df5b0e61,0x71df5b246df15b2c,0x2b4b2b3b543b4513,0x766ac666c3b3b4b,0x23374b7df617df50,0xf50053337df350e0,0xdf27616c4df5327d,0x6df52757d56df256,0x65656df55856df45,0xbe3fa46df6b6612e,0x2e6471df346df616,0xcb5ab2df66046df1,0x664b2b4b2b3b553b,0x70b7684df5bb7df5,0xb20b27575f7df1b5,0x4df0b55dc7df1b50,0xdf1b275e56df658c,0x6b50e651b2757f56,0xb0e6046df1bc1df1,0xb11c4dc41c6b1e66,0x1c0e31011b4b112,0x179c4df881c784df,0x13e4df11c3373317,0xf1271b0e1166df1e,0x6b111b112717066d,0xb11246df346df2e1,0x616846df946df118,0x4b14b12b72b1e716,0x4b2b2b3b223b2b4b,0x1e70774b552b4b2b,0xac4df2e7884df770,0x66df1056df0e70e2,0x56df1771df671df1,0x756df856df356df4,0x956df5f3df110f51,0x1f1df0f1df066df2,0x2f562b56dfc56df2,0xcb2df55e56df266f,0xb2b4b2b4b112b1e7,0xb552b2b3b223b2b4,0xdc4df77bc4df6e74,0x2111b16b0e2ec4df,0x56df1e3df12066df,0xb0e7181f51556df6,0xb1e7265621b1b551,0x64b3b4b3b4b3b4b3,0x6df366df1e65e71e,0x75e67a3df871df46,0x4b3b4b3b03b4b01e,0xdf01e61e707701e6,0x72e60608a3df0566,0xdf1e65e71e65ea1e,0x2925e64971df4666,0x3e61e91e172e292e,0x202262e252e214e2,0x260e250e2520230e,0x2e2525e61e12260e,0x61e2b0110a2e2925,0xe2520010e22e01e,0x2261e2b46df61e25,0xe250e2520030e200,0x660101022661e261,0xa2e29252e2523e60,0xe211e21e61e2b1e1,0xe260e250e250e210,0xe2520230e200e260,0x61e12260e260e270,0x1272e29294e2925e,0xe214e2c45df6e91e,0x230e20223b2e27b2,0x60e27b0e2a0e2720,0xdf3b3b866df5e122,0x2e2922b2e22b20c2,0x10e22e05e2b0110a,0x9d0df0e2016df200,0x2258f0e2c46df0e2,0x44f0e2720030e200,0x102260e2a66df0e2,0x66df1101c66df010,0xf52c2dfa5f076dfd,0xf92b5a44df22875d,0x2ba305df92ba276d,0x2b876df2ba05df11,0x65045df552bc15df,0xc65a38df238df22,0x2883df1338df2122,0x252ad0df5438df25,0x310ff5df220c50c2,0xc2df65750754df31,0x376df0e274c4df63,0x76df576df1c71df1,0x76df776df162f514,0xe22b23c2dfbcf556,0x2e2b1e1a2e2922b2,0xf0e210e211e22b55,0x6df0e266f0e2116d,0x230e200e20c0e2d4,0x2976df0e260e2720,0xf55c76df5e12260e,0xe29294e2926c2d,0xd45df7e913131272,0x223b2e27b2e234e2,0x27b0e27b20230e20,0xf131312260e27b0e,0xb3be76df1313d76d,0xf90b2b222b7c2df3,0xb0110a0b92ba486d,0x86df2b0b2b686df0,0x76b2270b145df2b9,0x983df1c38df2022,0x26b26b226b220b,0xc84df0313c86df1,0xa86df086df0b0e07,0x794df694df60b6,0x101d71df00c86df1,0x8c2df0bb86df0b10,0x2b1331a2e29242e2,0x2234e242b42b42b4,0x2e2e46df2e2216df,0xe2786df20230e20,0x12260e2196df2027,0xf6b31313e71df113,0xb52259c2df6b396d,0x505df92ba496df92,0xdf2b796df2b0110a,0x2265245df552bd15,0x83df1d38df202265,0x310022522525250a,0xdf086dff76df0031,0x6afed0dfbf7df896,0xdf11e0a54df954df,0x1001001f71df0a96,0x42e2ac2df55596df,0x42b42b1331a2e292,0x316df2234e24542b,0x30e202e2f46df2e2,0xe0df0e2286df202,0x310260e2996df0e2,0x96df31313081df11,0x30e01221bc2df55c,0xa020e05e9013e070,0x12121212e022e030,0xe060e010e013e02,0x2df3b3bf96df5e01,0x10a2e272a2e2a2cc,0xb20010e22e05ea01,0x4b0e24b0e24b0e24,0xe24b20030e20022,0x102260e24b0e24b,0xf1a6df0a6df10101,0xe9799229dc2df83,0x4b2270b8e9110e97,0xb24b1248df21227,0x100b24b24b224b22,0x64b4b0b0e204b313,0xa6df0b454df4b60b,0x6df1281df181df12,0xc2df0b3b0b13b13a,0xea1e1a2e272a2e2e,0xe24b2e24b2214e25,0xe270e2920230e202,0xdf6b5e12260e24b0,0x799229fc2df6b4a6,0x22658e9119697969,0x524b1348df212265,0x313104b225225252,0x23b0e4b3b0e4b04b,0x3b1381df15a6df0e,0x3b553b13b516a6df,0x5ea1e162e272a2e2,0x2e24b2e24b2214e2,0x24b0e24b20230e20,0x553b5e12260e290e,0x11e03070e012213b,0x21e03020e05ea0e0,0x13e0212121210e0,0xf16e010e060e010e,0xd2dfb5f8a6df7a6d,0xe1072e292e2920,0x2e27b200222e06e9,0x7b20030e2001e27b,0x2260e27b0e27b0e2,0xdf11019a6df01010,0x22aa1d2df3b3baa6,0x8ea11a7a9a7a90ea,0xb21212274b2270b,0x100b24b24b224b22,0x67b7b0b0e207b313,0x1df10ba34df7b60b,0xf0b130f1ba6df148,0x2e2922d2df0bca6d,0x211e25e91e172e29,0xe202e27b2e27b2e,0xe27b0e270e2a2023,0x2df3b3b6b5e12260,0x7a6a7a60ea22aa4d,0x21226522658ea11a,0x107b225225252521,0xbcf7df0e7b07b313,0xda6df0e2934df0e7,0xa6dffa6df1581df1,0xdf550b6df168f51e,0x1e172e262e2926d2,0xb2e27b2e211e25e9,0xe27b20230e202e27,0x5e12260e2a0e27b0,0xe147d2df551b6df,0x271148c5dfa9a914,0xe027b5b121200127,0xda6df176f10b0330,0x4df555b0e15b1ab1,0x9a9140e1415b1152,0x127271149c5df14a,0x10027b5b1212002e,0xba6df0393df31300,0x6dffa6df112e0df1,0x7b6df5b1516616ea,0x15115b0e13c3df5b,0xc5dfa9a90e53b53b,0x7a6df27273b3bcba,0x27b0b7bcb493dfcb,0xb0b20b27b1b7b21b,0x5bcb660b6df0b1b1,0x6df9b8d2df5515b1,0x2e53b558d2df553b,0xf27273b5a5a9a959,0x6df5c593df5c8a6d,0x27b57b56655c88ca,0x6df1515b25266526,0x3bcb0b0e59b0e53b,0xb0b56f9b6df0b0b,0xb0b0b6b5b0b0b56b,0xbdc3df0b0b30b0b1,0xbb6dfc24dfd24df0,0xf3e0b00b0cb6df0b,0x5b5b6b0b0bab0bdb,0x6df0b3e090a0e06b,0xababcb5df0bc3fab,0xb3e07020e0345df,0xe05b6b5b6b0b6b5b,0xf00134df001d3df2,0xdbf0bab0b4e0db6d,0x5df40b4e040e046b,0x416b04b087df04bc,0xf0187df040940e01,0x33c40b0042e0824d,0x9a0e0114ab44c6df,0x5df48a5df0e032e0,0xe013310301104cc,0x24df03b030c73df3,0xd1df30b030030309,0xf016b3ab36c6df3f,0x10e04116b02b087d,0xf91df0016b10b4e0,0x24df06a7df010710,0x16b36b10b0012e0a,0x43340304401416b,0x416df0e032e0720e,0xdf3060f001056df1,0x30b24df05030f83,0xf332f1df30b30e03,0xc4fab337c6df8c6d,0xb43c40b0b3bcb0b3,0x1b0b16b10b0b56b0,0xb30b3060660b00b0,0x4dfd24df0b0e61e0,0x300b03e6df0b30c2,0xab0b32f3e0b9c6df,0xe40b4a9a946b0b0b,0xd2b4b2b4b4dc5df1,0xf4141a36df46bbdb,0xdf4904df0e48ad4d,0x24df3b3bab6dfa04,0xd6df43c30304844e,0xb2b4ab42d6dff8f7,0xb127274116b4b2b4,0xdf15b0e1816b1e10,0x1811f24df555bd04,0x6b6b9d6df16b3030,0x32e40330044016b1,0x1332e10330011043,0xf01b0214df3030e0,0x303030331e0034d,0xdf09fad6df9c6df0,0x116b3ab34d6dfbd2,0x43c40b3e090a0e04,0xb3e07020e04ab43c,0x32e016b16b16b10,0x6df00134df0e060e,0xa932f0bab0b5e04e,0x6b2b52b51e4ab4a9,0xb4f4df4141666df4,0x664040ab66ab0e41,0x44534df4434df060,0xb404df430304041b,0xb4b2b4ab243df440,0x16df27274113c4b2,0x65b0e11b1e1ab115,0xf15b020221010ab6,0x10b303011b11634d,0xb187df016b943df1,0x56a7df04ab43c03,0xab3e0bb0e016b16b,0xb5e01b0134dfab0,0x30440e032f3ab0e,0x30e0133101104334,0xe030334df30ab060,0xb00d43df330b3032,0x15df7d6df5c3b5c3,0xdf57a7df54ab43ce,0x16b7a4df9d6df654,0x66abbb9a3df8816b,0xdf834dfab734dfab,0xb30309a3df88ad6,0x10b0bab32fab0bab,0xe35e01e41e35e01e,0x3e0314df32e01e11,0xdf404116b1e31e03,0x5df43344840b0b73,0x10b106b11041b4db,0xf0e311b16b133118,0xdf414df114df014d,0x24df01bdb6df0514,0xb80b80b0e0234df6,0xdf5b5b175df31b31,0xe6df1e090a0e0ff4,0xdf8e6df1a5df0e09,0xbabeb5dff15df3c0,0xf3e07020e0445dfa,0x6df5b7d0df5b906d,0x30e063e05bab5bf3,0xdf00134df0e030e0,0x7e6df6f3df5e0ae6,0xb4116bed2dfabab,0xb4334a49873dfa49,0x4fb5df444c0df440,0x3312176b2170b4ab,0xb16b16b116b110b1,0x81df33636f6df300,0x6ab00b0e30781df6,0x30b134df724df60b,0x781df681df7f6df3,0x6df0b3ab32f6df33,0x1e2df0e2df0bab3f,0xe04b1e090a0e01e7,0x4b557b4b7b4b7b0,0x3e05e7073e07020e,0xe060e030e05e7df,0xf5e0af6df00e04df,0x2e2df559f6df8f3d,0xe9093e09030e01e9,0xb0e02b1e07020e05,0x2b3b2b7b2b7b2b7,0xdf0e060e030e0a3e,0x3b2e0df6df00b04,0x4e2df3b3bcf6df0e,0xe0a1e030a0e01ea,0x5b4b3e07020e05ea,0x93e05b4b5b4b5b4b,0x40040e060e030e0,0xccf207df107df45e,0x1010e012217e2df,0xf2b6b2b307df2b3e,0x20e0545df2b407d,0x212121210e021e03,0x10e060e030e073e0,0xf6b507df6b4e0100,0xe040e04f75df9e2d,0xec5df49a5df0e043,0x14150404bb87df04,0xc87df0940e0acac,0x43b43e0409c3df,0xf49d1df4e07df004,0xe09a0e011366117d,0xfc5df4aa5df0e032,0xe00e13310301104,0xac3df0397df03b3,0xf07df0030033b303,0xf363117df30e1df3,0x1002bb87df01975d,0x2e011e010e04113b,0x56df256df11616df,0xf0ab7df0710e0111,0x11e0e7f10010bc3d,0x8e1df1217df00100,0x6616517df617df11,0x433403300440143,0x716df2e033e0720e,0xe011356df456df11,0xcc3df06c7df0530,0x7df3300303030303,0xf617df333f1df331,0xb3bcb3b36633517d,0x560c5df43b40e3bc,0x437dfb54df59b7df,0xe6046df1515a64df,0xf7df1b427df00b00,0x717df0b30b301b0d,0xb4c3df1bec7df1b,0xf1b3069f3dfdc3df,0xe61b1b301b0a37d,0xf1e6be2df669f3df,0xe4a9a94085dfbe2d,0xb40d5df1e4ba5df0,0xf45b64df42b4b2b4,0xcacbd4df4141b36d,0xec3df88ab6df43ba,0xf4ed3df0a0aa4040,0x43030401b0e4fd3d,0xdf443b43b44bd3df,0xb2b46646e17dff17,0x7274113b15b4b2b4,0x56df2e1816df0e12,0x6b885b1511556df6,0xe3df15b020221010,0x10c37df1301b0e13,0xdf227df115151130,0xdfc87df016616127,0x43b43bc63df00673,0x37df0c83dfab7df0,0x5e0ad146df151505,0x1d3dffc3df0fc3df,0x7f1b2e01b0ff3df0,0xdf717df1e01b2e0f,0x440366427dfce2,0x1033001104334033,0xd3df080e00e133,0x303032e0305d3df3,0x15363427df003300,0x3b03b3e090a0e041,0x1e07020e01e643b4,0x1e6eb615150e0e7f,0x1d3df0e0308df3e0,0x61e062e0f7f00300,0xe01e31e45e01e11e,0x4df36e01e3131e15,0x11a75df52e33e080,0x3b4408c4404b44df,0x4548c48c48c43b33,0x1916df52e0751070,0xf856dfeb51b4df15,0xe5de4df1eb51756d,0x2f0028df537df00,0xdf3f27df0e35c3df,0xdf35f1df4f1dfc37,0x66d4f563137df237,0x5dfee2df55437df3,0x5df0573df4041127,0xdf43b333b441b42a,0xb83df11041b41c5,0x37df3111b1a06df1,0x6df346df0e4df13c,0xbdb6df01a0f1b124,0xd3df2d3df6c3df01,0xe00e36d3df4d3df3,0x3b5b5361b632e1b0,0x47df2e090a0e05,0x5df3be37df3b003b,0xdf2e07020e01e602,0x1e65b55b50050247,0x60e01d3df0e033e0,0xf0e0547df0e030e0,0xf52e60e060e0aa3d,0x3bf37df053b2b6d,0xe6125df3b347df3b,0x5447df505147df01,0xf0547df01e68a4df,0xe01e72e60607c3d,0xb3b003b04b2e090a,0xe07020e01e64b3b4,0xf3e01e61e7007072,0x60e09b3df0e0408d,0xf0e0747df0e030e0,0xe72e60e060e0ba3d,0x64b3b4b3b03b4b01,0x7df01e61e707701e,0xe92e60608b3df064,0x61e9093e09030e01,0xe02b1e07020e01e,0x8df3e01e62b52b5,0xe060e06b3df0e05,0x60e062e0847df003,0xa2e030a0e01ea1e,0x7020e01e61ea00a,0x1e65b55b5004042e,0x30e060e040e043e0,0x60e060e040e040e0,0x1e61ea0aa01ea2e,0x69a4df5947df5044,0x12212e606040401e,0x7df2b013e01010e0,0x20e01e6225df2ba4,0x21621210e021e030,0x60e010e013e0266,0x1e60e062e010030e,0xb3e090a0e053b5b5,0x325df3bb47df3b03,0x47df1e07020e01e6,0x3e01e65b55b50e0c,0xe060e030e0308df,0x60e062e0d47df003,0x902e392e3931e11e,0xe3237312e33e61e,0x3391df4e31e61e12,0x1df0e3de6df3362e,0x71e63360e300e37b,0xe4a2e39342e3431e,0xe3237372e3731e61,0xd6df1e33e612e700,0x7df61e3491df0e3b,0xe3fe6df0e361e352,0x66332301e38b1df0,0x9342e3431e11e633,0x12e3131e61e4a2e3,0xe31e61e120e32373,0xe3591df0e3cd6df1,0xe35f6df0e360e360,0x11e63360e300e300,0x42e902e392e3933e,0x20e3237312e342e9,0x3b2e3691df4e35e1,0x3057df0e3a0e3033,0xdf3b3b257df3360e,0xa2e39342e31e72f2,0x700e32372e3735e4,0x3791df4e312e712e,0x44f32302e3627df3,0xdf3360e3457df0e3,0x1375df4f2df55657,0xdfa49895df433441,0xc0df43a5dfa49163,0x33144bb442c5df45,0x17083df217ef5df1,0x6df18d0df1b06df2,0xdf1b0fbb1446df54,0xfb6df330bb330807,0x891df881dfa08df3,0xb6df33bb33807df3,0x8c3df65f2df6bb08,0x7df957df0e31d3df,0x5f2dfd90dfbbbb85,0x5e4a2e39342e31e1,0x4e35e120e32372e3,0x2e3727df33991df,0xe3a57df0e360e3,0x8f2dfbbbbc57df33,0x2e372e393112211,0x33220322322346e9,0x12124b112124b122,0xdf0e3f57df6e30e2,0x360e3067df0e3fc1,0x1e742f3b3b167df3,0xba490b43347c44df,0x74547b47b40ba497,0xb7e720e72707733,0x335b330b2305b330,0x65267df0b1e3535b,0x50b193df093df60b,0x3112241af2df50b5,0x2232235e4a2e392e,0x2121212122332203,0x827df2e3dd6df31e,0x467df0e300e372e3,0x867df767df3360e3,0xd44df1e7bf2dfdcf,0x47ba495a49543347,0x700e73737454547b,0x230533057e720e72,0x7df533533535b35b,0x50e3550d1df0e526,0xa2e392e31122411e,0x23322032232235e4,0x352e31e212121212,0x31d1df0e3367df2e,0x11e71e53300e370e,0x36ea0e32303a2e37,0xe35e700e32372e37,0xdf2e3927df3331f4,0xdf0e32d1df0e3967,0x55b67df3360e3a67,0x90993399119cf2df,0x2177b2170b1331de,0x13b17b17b7b17b0b,0xf330b33077f3300b,0xb1e33b3b07df3377,0x73df60b63bc67df0,0x3b0b3b3b0be73dfd,0xe303a2e31e1df2df,0x20e3237312e36ea2,0xdf2e3ed6df1e35e1,0xdf0e300e392e3a27,0xdf177df3360e3e67,0x99119ef2dfc1f277,0x317e960e96909933,0xb17b2173b2173b13,0x303b13b3b17b3b17,0x81df33c6df3303b3,0x67df3b333b333b3a,0xe33b3b3d1df0e3bc,0x2e31e1ff2df2e3b0,0x2372e35ea62e303a,0xf2e33b5e35e120e3,0x90e34d1df0e3d67d,0x3931e71e3b3300e3,0x735e90320e39392e,0x12e700e3237372e3,0xf0e3fd6df1e312e7,0x50e3b27df0e3b91d,0x5d1df0e3377df0e3,0xdf3360e3577df0e3,0x3aa11a003df55777,0x3317ea0a90ea9aa3,0x4b10b2174b2170b1,0x8bf3300b14b14b1,0xf07df338bf330b33,0xdf977df0b1e34cf3,0x63dff53df60b6b77,0x1103df0bc77df0b0,0x35e902e392e3931e,0xe35e120e3237312e,0xe3c27df2e30e6df1,0xe3287df0e300e3a2,0x3df3b3b587df3360,0xea60ea330ea11a30,0x13e08df317ea0a60,0xb2174b2174b574df,0xf14b4b14b4b14b14,0xc6df3303b330117d,0xb33117df3c81df36,0x7df977df877df333,0xd1df7d1df608df88,0xdf0e3d53dfc53df8,0xfecf3b3b687df787,0x2e362e3931e1503d,0x20e3237312e35e90,0xdf2e31e6df1e35e1,0xdf0e3a77df2e3e27,0x7df3300e3a0e3ad1,0xcb185df54f3b3bd8,0xdf90ecb3b795df3b,0xbca5dfacba9a9f95,0x4dff08dfcb1d5dfc,0x4b14b994df5cb567,0x7df0bcb30303b3b1,0x32e1df1bcb31b397,0x7dfcb0b1b1b0b30b,0x3bcb66cb6687df78,0x3bf87df9b703df3b,0xc0e3b5c3b703df3b,0x3b93b3b5c3b5c3b5,0x74df018dfa3ba9a9,0x14b14ba94df55c57,0xc88c77df30303b3b,0xe87df3b5c3b663b5,0xf87df33b3663b363,0x3e43240e3b9b0e3b,0x7a16df0e2320e422,0xf1e2a16df2202022,0xfc91df00e302956d,0xdf3c91df0e323360,0xf2244f26f1df3f27,0xdf0e2a53df55797d,0xb97dfc97df1e26f1,0x2b75df2b26d88f22,0xa490b43344e44df2,0x42b442b440ba492b,0x276b2270b232142b,0xb26b26b226b220b0,0xd81df7118df3300,0xdf218df330b3387f,0xf3317df3387fd81,0x97df897df0b0e23c,0xbb53df953df60b6e,0x2b2803df0bf97df0,0xe2ba2e29201101e2,0xe2b16df22e022005,0x20022001e2a56df2,0x210101f91df01103,0xa7df0e270e2d97df,0x6b7a7df6b2260e24,0x42e343711e7a03df,0x372e3735e4a2e393,0x6df1e35e700e3237,0x7df0e30a1df0e32e,0xe3d97df0e350e303,0x3360e38a7df32300,0xe242c03df55ba7df,0x22e42e2422e42e31,0x6df5e2b56df2e232,0x321e3137df31e2c1,0x62e4f231a1df1e32,0xf3e1dfda7df497df,0x1df0e2b97df2253d,0x22e4223e4324227f,0x2020227c56df0e23,0x6dfc56df22d16df2,0x3e7f237df02e2b5,0x237df32a1df321e3,0x797df6252e3137df,0x2553df6e1df7c7df,0x52e28f1df2c97df2,0xea7dfca7df0e2e4f,0x2c75df2be03dffcf,0x2b42b43344f44df2,0xeb2eb232142b42b4,0x94f3517df2eb2eb2,0x81df818df37c6df3,0xb7df597df33a1dfe,0x75df5353df4e1df2,0x92b43344054df22d,0xb2b42b42ba492ba4,0x22652321442b5442,0xeb522eb525250265,0xdf3305330617df22,0xdff81df918df38c6,0x33517df617df34a1,0x897df697df3394f5,0xf5e1df908df3b7df,0xe2653df453df7e1d,0xb7df5fa7df0b7df0,0x2f03df013dfd1f55,0xba2e29201101e22b,0xf22e022002b552e2,0x2e2d56df3e2e16d,0x5a1df01103200220,0x2f0e2997df210101,0xe21b7df4b7df1e22,0x113df559b7df2261,0x4a2e39342e3711e7,0xe700e32362e3735e,0x37df0e36a1df4e35,0xe1df0e3a97df3e33,0xe31b7df4b7df1e3a,0x213df55bb7df2301,0xff08df154dfe75df,0xb42bcb3bcb3bf05d,0xcf084df5cf5df542,0x2727706df7084df0,0x2b4dff16df2c94df,0xdf3055ee4dfe56df,0x3dc1dfcc1df03a18,0xf437df7a1dfb18df,0x897df0b797df004d,0xcf1df1bbf1df21b2,0xa7df0b1b1b0b20b2,0x698f6fa7df0b7dfc,0x3df313df55753df6,0x72313df55fb7df41,0x4a2e292400e301e2,0x72e2722e0220205e,0x7f0360f0330232e2,0x4f0e2d97df23303e,0xe21b7df4b7df1e24,0x13df55eb7df22661,0x3b015df018df2c54,0xdf0e54542b5c3b5c,0x53b4df5184df5184,0x128df55252727575,0x3c47df5055ba1df,0xf153df88f97df353,0xf566565b7df5ea7d,0x665262db7df5cb7d,0x413df0e5fb7df252,229]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2:=[[w1,w4,w3,w8,w0,w297,w2],[w1,w4,w3,w8,w0,w35,w2],[w1,w4,w3,w8,w0,w248,w2],[w1,w4,w3,w8,w0,w47,w2],[w1,w4,w3,w8,w0,w114,w2],[w1,w4,w3,w8,w0,w15,w2],[w1,w4,w3,w8,w0,w2],[w1,w4,w3,w8,w0,w16],[w1,w4,w3,w244,w0,w2],[w1,w4,w3,w842,w0,w2],[w1,w4,w3,w843,w0,w2],[w1,w4,w3,w496,w0,w2],[w1,w4,w3,w497,w0,w2],[w1,w4,w3,w844,w0,w2],[w1,w4,w3,w0,w180,w2],[w1,w4,w3,w0,w498,w2],[w1,w4,w3,w0,w110,w2],[w1,w4,w3,w0,w113,w2],[w1,w4,w3,w0,w293,w2],[w1,w4,w3,w0,w23,w2],[w1,w4,w3,w0,w61,w2],[w1,w4,w3,w0,w181,w2],[w1,w4,w3,w0,w111,w2],[w1,w4,w3,w0,w215,w2],[w1,w4,w3,w0,w295,w2],[w1,w4,w3,w0,w504,w2],[w1,w4,w3,w0,w216,w2],[w1,w4,w3,w0,w217,w2],[w1,w4,w3,w0,w296,w2],[w1,w4,w3,w0,w247,w2],[w1,w4,w3,w0,w506,w2],[w1,w4,w3,w0,w99,w2],[w1,w4,w3,w0,w103,w2],[w1,w4,w3,w0,w35,w47,w2],[w1,w4,w3,w0,w35,w2,w126],[w1,w4,w3,w0,w35,w2,w16],[w1,w4,w3,w0,w869,w2],[w1,w4,w3,w0,w136,w47,w2],[w1,w4,w3,w0,w136,w2],[w1,w4,w3,w0,w248,w2],[w1,w4,w3,w0,w153,w2],[w1,w4,w3,w0,w47,w2],[w1,w4,w3,w0,w47,w2,w118],[w1,w4,w3,w0,w47,w2,w16],[w1,w4,w3,w0,w50,w15,w2],[w1,w4,w3,w0,w50,w2],[w1,w4,w3,w0,w114,w2],[w1,w4,w3,w0,w26,w2],[w1,w4,w3,w0,w15,w2],[w1,w4,w3,w0,w15,w2,w16],[w1,w4,w3,w0,w249,w2],[w1,w4,w133,w0,w2],[w1,w4,w237,w0,w2],[w1,w4,w68,w0,w2],[w1,w4,w20,w6,w0,w2],[w1,w4,w77,w0,w2],[w1,w4,w6,w0,w15,w2],[w1,w234,w3,w0,w2],[w1,w158,w3,w0,w2],[w1,w17,w3,w0,w2],[w1,w14,w3,w0,w2],[w1,w105,w3,w0,w2],[w272,w4,w3,w0,w2],[w326,w4,w3,w0,w2],[w128,w4,w3,w0,w2],[w22,w4,w3,w0,w2],[w63,w4,w3,w0,w2],[w64,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelN true s17_T 7 s17_d_7_2 := levelStep_fast (nl := 2072) (nx := s17_x_6) (decHints s17_P 3592 [0xa3b0a5df0b3b6b6b,0xb1b4b1b1b1e0ba0b,0x1b936df1b5b94df4,0x6df5d4df1b4d4df5,0xf1b1bff6df41b49b,0x1b61b1b91e3b7d3d,0xb661b1b3b3b1b3b6,0xba0ba9a90b96b6b1,0xb4b1b1b0e0b3b0b3,0x51bc36df1b52b4b2,0xb6dfcd4df1b8d4df,0xdf1b1b107df41b4a,0x3b83b3b882e3bcd3,0x2b1b661b83bcc7df,0xb56b3b1b3b6b2b1b,0xb1e0b20b25806df0,0xb1b1b6b11b15b1b1,0x1b561b61b1b71e56,0x2b4b2b1b661b1b55,0x7270b76b3b1b3b4b,0x1b1b0e0b50b520b2,0xe56b1b1b6b11b15b,0xf1b661b855855882,0xcb3b1b3b41b4e95d,0x1606df874dfa18df,0xb6dfed4df51b511b,0xb30b31bcb6df0bb,0xb61b61b1b03e1b1e,0xb3b41b4dc1b663e1,0xc974dfb18dfcb3b1,0xb01e4df51b511b11,0xc6df30b303db6df0,0x1df3e1b0e0b1b0b9,0xfc7df1b81b1b88ec,0xb53bcb51b661b81b,0x93ba1b90bcb3bcb3,0xf51e60b3b1b0ba0b,0x7521b70b0cf5eb7d,0xb1e60b51b0b20b,0xb1b1b0b30b01b31b,0x13df4e6613df5e60,0x87df3b53b3b6df56,0xb3b1b0bb05df3bf,0x425df0b8cc7df80b,0xbd64df5fb7df51e6,0xb1e60b880b0b51b0,0x8fc7df80b0b1b1b0,0x6f43df5e6da3df0b,0x6df56613df6053df,0xb03b097df053b4b,0x3b1b0ba0b93ba1b9,0x70b051c7df01e60b,0x60b51b0b20b7521b,0x1b0030b0031b001e,0x632e60e060600b00,0x90b4b3b4b3b1e75e,0xb3b4b0ba0b93ba4b,0x63e720e724e71e60,0xb30b01b31b00b1e,0xfe95e629e60b1b1b,0x2b70b2b52b51e604,0x1e60b52b0b20b752,0x1b0b30b01b31b00b,0xea96ea03fe60b1b,0xbf64df4451e65ea9,0xb51b0b20b7521b70,0xb3401b3400b1e60,0x12b522503fe641b4,0xb92ba1b90bc05df1,0x1211e60b2b1b0ba0,0x25220b22752270b2,0xb3101b3100b26262,0x15be60e21e611b10,0xa493ba490b433441,0x70b13311e643b40b,0xb1e61510b217521,0x331b330b3301b330,0xfe95e602e61e3636,0x2b8852b52b53e604,0xf22b78287326df75,0xc6df1e6fb4dfeb4d,0x3805e6dfea3df88a,0x1e703fe635b3df08,0x3b4b883b4b3b4b3b,0xdf8e71e6a4b98a89,0x4b4df20e722e74b4,0x83806b6b886b3e6,0x5b6df51e62de636b,0x883b03b197df053b,0x35df98a893b525df,0x885052c7df01e6a0,0xc4df782875aa4df,0xfa3df008001e62,0x6606603fa3df0038,0xf911991e636e60e0,0x9f25df5e9339205d,0x5df2e9f25df9904e,0xb17b817b7b1331e4,0xdf2178217036df77,0xdf13b17b0d4dffc4,0x330bc6df33833bc6,0xb3737df817df3308,0xe3b81b0e3104df33,0xf863b683d7df1b80,0x4847b43341e73d1d,0x374547ba498a497b,0x722e75b4df6e737,0xbfe4df2e75b4df27,0xb33082305b338335,0xf1b80e581b1e3535,0xdf0d1df865685d7d,0x5df844df6b6df475,0xdf0d63df297df000,0xa5df625df1b1b4a5,0xdfab35df91ba1b9f,0x7df0645df1b1b3c5,0x4df0683dfc18df5c,0xba4df1b1bc06dfa7,0xd4df71b21b7136df,0x9e4df1b1b646df21,0x31b000b3df01b0,0xf3df001b003bf3df,0x1b61bdd7df1b61bb,0xdf1b1b9d7df1b1b3,0x34411575df0e0713,0xb5df448445a5df43,0x1b44c5dfa498a491,0xfb74df13d18df314,0x17336df11811d06d,0xdf11b1746df21782,0x330cc6df33833cc6,0xb1e31b3a17df3308,0xbd13df81b8ac7df1,0x2990861b688d7df1,0x970e975e91194b92,0x28224b4b21214b4e,0x278224b74b6b4df2,0xf4df24b24b4ba4b2,0x1df815d6dfdc6df0,0x17df31083104b109,0x4b83b81b0e213b1b,0x22b4b864b681e7df,0x725df882b01102b2,0xb2bac35df98a892b,0x221c0120745df2b1,0xb21c22782271c228,0x3100310010010021,0xe0204df101837df0,0x682e7df1b81b81b0,0x7b4b7b1e76af861b,0x95a5954b7b4b7b4b,0x3e720e728e71e5a5,0x51b3df1b1bec6df,0x2560e562e5350535,0xb52250e7813df2e5,0x25df882bd05df112,0x21211e5a598a8958,0x2522782275228225,0x83105181fc6df25,0x55858550e2151531,0xa2a98ea2e7865687,0xb1e720e72ae73ea9,0x7df34083402b4846,0xf2b8581b0e7454c1,0xa01ea2b865687e7d,0xf403ea9a3a94ea0a,0xf884bc74df04e18d,0x2d4df782874bca4d,0x400ae4df4b1b4b2,0xe040403400340040,0x688e7df1b81b81b0,0x960e96ce9d9f861b,0x7b2b7b2b7b2b7b3e,0x3b22b73b22b73b2b,0xf1b1b0d6df2b3b2b,0x33b03b33b03b2b3d,0x3ba3b63ba3b62e3b,0x6a9cea0e9913df2e,0x274df444b1ea6a9a,0x782874bda4df884b,0x1d6df3b4b3b4b23b,0xb43b34083403b484,0xb3b83b83b3b0ea43,0x2ce91e79863b6893,0x722e77b4df8e73e9,0x1f4df2e77b4df20e,0x36b083806b6b886b,0xb0e7cf3df55d17df,0x568ce7df1b80e581,0x38e909901e9b3f86,0x4742b887b04403e9,0x4002b3b2b7b24742,0x37df034003400400,0xf483b81b0e044049,0xea6aea446464ee7d,0x4b374df444b5ea60,0xb21b74bea4df4b1b,0xdf4b3b4b23d4df74,0xf6df41b42d6dfbe4,0xdff17df3401b340e,0x91b61b478f3b4e17,0xbfe7df3b1b93b63b,0x96ce90eaa13df1b3,0x7b2b7b2b7b3e960e,0xb782877b2b2b82b8,0xf3d6df2b3b2b7b22,0x3b3df191df886d6d,0x38d3df08380007df,0xe9df3df3b3b027df,0x13df83b8bc7df1b0,0x80e2ba863b68a1be,0xb2ba8a9a98982b0e,0x2b282727870e82b4,0x4307df1815b2b4b8,0x22922a7791b2e848,0x2b83b81b8581b77a,0x92b94b2b4b2b4b2e,0x7274b72b4ba2ba9a,0xb15b1e2b4b2b22b2,0xb2b2b42b4a47df14,0xf2b4b4b663b82b81,0xba2ba222b22a2f7d,0xb83b0e83b5c3b2b4,0xb4df8a8a9a9893b3,0xd4df89d4df885850,0x7df87d6df2b884bd,0x84b47dfdd3df8820,0x3b2e8cc7df3b0e84,0x66a98986686fe7df,0x1101e783ba8a669,0x557ba2e1914b887b,0x7273727e700e704b,0x310031001001001e,0x7df18581b0e01010,0x2b222e2b1161614f,0xe21b4e271b0e21b2,0x257571b0e1222e11,0x52250e252e262588,0xb2b1b2be05df112b,0x52ba6b92ba1b92b6,0x6525252121845df5,0xb16b225225226522,0x27df3101b3106b11,0xb61b172f51127df2,0xb56f7df51b756571,0x1e2b1e14e2b13df1,0xf2e22b552ba2e292,0x11e2f56df5e2026d,0x2621e13200e2021e,0x25f7df21b551b72e,0x4b7b4b7b1e72260e,0x8a897b4b4b84b87b,0x2768e74b557ba4b9,0x888d6df6b1e72767,0x6b083806b6b291df,0xe7ef3df55327df3,0xbf13df858dc7df1b,0xe12e2865685f7df1,0x52ba2e2922b882b1,0xe11e275e273e22b5,0xb2721e13200e2021,0x2260e25f7df28581,0x2b1e52b0e52ba9a9,0x7df25272757552b5,0x51947df55b42b440,0x2b56658581b55151,0x52526652629f7df5,0x82b5c883ba25df85,0x7278755850e854b8,0x88507df89d6df282,0xe850e81815b2e3df,0x2787866866f7df52,0x4332e48528266726,0x331b30e1333e130e,0x1e31b2e303f7f1b0,0x3631b8831b01b81b,0x4411675df0e31b2e,0xb5df41b46a5df433,0xdf6c5dfa491ba49a,0x18df31438f1b45c5,0x1b1e06dfd74df13f,0xdf2171b217d36df1,0xf148f1b1846df946,0x330427df31b34d6d,0x331b33427df3301b,0x1b61b308df1b61b,0x3df1b1bef7df1b1b,0x931e41e31e10e3c1,0x3732e12e31e4a2e3,0xe33e6df31e120e32,0x1b02e362e3a37df5,0xdf3300e3df7df31e,0x5df944df7b6df775,0xdf0e63df397df010,0x9bb5df925df887a5,0xb7c5dfad35df98a8,0xdf6c7df0945df1b1,0xdfe74df0783df028,0x7e36dffa4df88f06,0xba46df2fd4df7828,0x3df00800ce4df1b1,0xb034b3df0038004b,0xc7df1b0e0ff3df01,0xf7df1b023df81b8e,0x403301e13861b68d,0xe301e4a2e3931e,0x1e120e323732e1,0x3f7f02e3004e6df,0xf7df381b81b0e033,0x4dc5c883b3360e3d,0xf885f74df128df48,0xe8ad6df1811c2e4d,0x3d47df801b1b8bb0,0xe8fc7df1b0e83830,0xf0e86686ef7df1b2,0x81b383060363308d,0x4a2e2921e41e31e2,0x6df5e2126df2e21e,0x37df32321e31e206,0x281b81b244f21e3c,0x661e2708df808df2,0x643b43b43341e722,0x3e68b4df3e73371e,0x7df639b1df30f6df,0x33441151e6366352,0x1513311e643b43b4,0x591df36f6df1e615,0xe93391e71e636363,0xf2e79b4df3e73376,0x36d1df3b08df2f4d,0xf55d08df353c08df,0x32e1285df141323d,0x42b2e42b43e39334,0xb2e14b1314e3731e,0x1e1df6e370e31e14,0xff08dfbe3e08df33,0xf1e7423dfc5f018d,0x47b47b47b43347fb,0xdf3118df6e733745,0x18df353418df30a1,0x1e31e141523df556,0x6df13132e42e31e4,0x166df13e3731e122,0xe375e3218df331e1,0xf3e3818df918df4,0xf19f128dfb18df36,0x2251e3f18df3723d,0xdf2b228df2b01105,0xf6252501201e6b25,0x66010102662b46d,0x115df112b52253e6,0xe6c25df2b428df2b,0x8df2626252521211,0x222b5e61ca1df132,0xf2bb28df2b01102b,0x5df2be28df2bd25d,0xf1df2016df0120a4,0x101023cf2628df2a,0xdf304df101828df0,0x3df5a0dff28df928,0x15df112b2b222bc2,0xbe25df2b938df2b2,0xdf2121b45df2b0c2,0x2238df2b43df2116,0xf1fa1df1538df20c,0xc0c838df10c1738d,0xea0110a22a833df0,0x4b24b24b24b01205,0xdfe38df101010102,0xea1e7933df29ff38,0x4448df1e65e71e65,0xaa01ea5e640b1df,0x548df504401e61ea,0x6040401e6ab4df5,0x84df4451e69ea2e6,0x1e6bb4df5748df52,0xa5e641b1df4648df,0x158df405ea0aa01e,0x4bd48df4b384df04,0xdf4bf48df4bcb4df,0xb48df404040403f4,0xab33df7a0df058df,0x4b01205ea0110a22,0x10101024b24b24b2,0xfd5f958df658df10,0x6ea110ea22aac33d,0x24b24b24b24b2121,0x58df16b1df1c58df,0x68dfe58df182f1d,0xd33dfe5f]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7 : List (List Nat) := (s17_d_7_0 ++ (s17_d_7_1 ++ s17_d_7_2))
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append s17_l_7_0 (LevelN_append s17_l_7_1 s17_l_7_2))
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_7 : 580 = s17_d_7.length := by decide +kernel
def s17_d_8:=[[w182,w1,w4,w3,w0,w2],[w92,w1,w4,w3,w0,w2],[w74,w1,w4,w3,w0,w2],[w24,w1,w4,w3,w0,w2],[w80,w1,w4,w3,w0,w2],[w72,w1,w4,w3,w0,w2],[w7,w1,w4,w3,w0,w2],[w5,w1,w4,w3,w0,w2],[w43,w1,w4,w3,w0,w2],[w66,w1,w4,w3,w0,w2],[w30,w1,w4,w3,w0,w2],[w21,w1,w4,w3,w0,w2],[w27,w1,w4,w3,w0,w2],[w12,w1,w4,w3,w0,w2],[w18,w1,w4,w3,w0,w2],[w42,w1,w4,w3,w0,w2],[w67,w1,w4,w3,w0,w2],[w44,w1,w4,w3,w0,w2],[w34,w1,w4,w3,w0,w2],[w39,w1,w4,w3,w0,w2],[w25,w1,w4,w3,w0,w2],[w102,w1,w4,w3,w0,w2],[w52,w1,w4,w3,w0,w2],[w33,w1,w4,w3,w0,w2],[w1,w104,w4,w3,w0,w2],[w1,w28,w4,w3,w0,w2],[w1,w19,w4,w3,w0,w2],[w1,w4,w65,w3,w0,w2],[w1,w4,w11,w3,w0,w2],[w1,w4,w9,w3,w0,w2],[w1,w4,w3,w20,w0,w2],[w1,w4,w3,w6,w0,w2],[w1,w4,w3,w8,w0,w2],[w1,w4,w3,w0,w35,w2],[w1,w4,w3,w0,w47,w2],[w1,w4,w3,w0,w15,w2],[w1,w4,w3,w0,w2,w118],[w1,w4,w3,w0,w2,w126],[w1,w4,w3,w0,w2,w301],[w1,w4,w3,w0,w2,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 580) (nx := s17_x_7) (decHints s17_P 2726 [0x670e6ad1df0e6966,0x6f12df0e6422df0e,0x6352df0e6752df0e,0x2b52b5692e69e90e,0xf71f20f1e62b52b5,0x1e6782dfa9e6ed38,0x22df1e67669b1df9,0xdfd12df1e6c72df5,0xdf0e6852df0e6e12,0xb3b4b3b1e70e6252,0xd6e71e64b3b4b3b4,0xffdb0fad672e69,0x82dfa0e605e6a0f6,0xf0e608b1df90e608,0xdf70e60282dfbd1d,0x2df660712df608d1,0x1f50e6152df66095,0x68f3b03b62f053b8,0xcf50530f01e62d3b,0xc0f01e610f63cf54,0xfa6e658f1e6048f0,0x1e67b1df91e6982d,0xdf71e6382dfcd1df,0xd72df622df1e67d1,0xf66c12dfb12df1e6,0x2f3b53be2f50e680,0xa4f3bd4f3bd2f3bf,0xf56d5b2f5c4f51e6,0x2f82f88fb4f1e6c2,0x1df971e9692f6e6a,0xe9722df0e970e9dd,0x96960e9a99b02df0,0x5f7e95cf2e9462df,0xb2b7b2b7b13f2e95,0xf2b3b2b7b2b7b2b7,0x3b91f45f03f33f6c,0x735f3b3b23fb8f3b,0x7822df3e790e7a0e,0xe7272df77a02df0e,0xb7b1e7062df76760,0x57b4b7b4b7b4b7b4,0xfe0f2e7d8f7e74b5,0x5543f75f65f53f85,0xdf90a1f55b1fc8f,0x19fa0a82dfab9f7a,0x49f70fa1df95a0df,0xf0482dfed1df26f,0x5f0ec1df739fe5fd,0x72dfa9f01f002dff,0x89f6068b0dff0f09,0x1f09fa3fd1fc52df,0xb0dfc5f073f59f0c,0x38f99f29fecf03f4,0xcf0e8f16f69f0fcf,0x90df65f5b0dfd5fc,0xf5f0dcffd06f93fd,0x83fbcfa5fa9f01f,0x8fb5f0bb0dffa0df,0x25f95f82fe1f79ff,0x5d0dfa15fa7d0df9,0x1df9afdd0df78cf9,0xdf40f05f582df0e,0xfacfcc1df766fad,0x4fa8fa22df2e0dff,0xf0e6802df0e0dff,0xfed0df2af80f11f5,0x36f7af3aff9fac0d,0xaf35f96f4d0dfd3f,0x6f8d0df1af664af0,0xf8af9d0dfd9fc9f8,0xfe9f665afcc0dfa1,0x6676f46f95ff1f6a,0x692f0e611f50f56f,0x371931e1df1730e9,0x2df993a52df993a9,0x99332df963699313,0x902f0e9399f3f911,0x331aaf2e94f0df2e,0xc6f13b17b17b17b1,0xd33b3cafbaf373f3,0x3a77336f3b3b04f5,0x773742df730e7977,0x773c22df773b52df,0xf0df1e7e22df7636,0x547b47b47b43347c,0xf2e7df0df0e73774,0x8f3fafeaf2e7ef0d,0xc9f55e6f353d6f3e,0x3e1df17394a3a493,0x4f972df8d371b6f3,0x1df07f3002df47f1,0x1bf922df2bf63631,0xf445f417f4334411,0x127f13314ed4a01d,0xf14f100f137f175f,0x7f83fbcfa5f8d347,0x2f411df67f348f35,0xf17394a3a49346fa,0x7f366371e3f35e1d,0xff4f3d52df621df0,0xf24f34f902df221d,0x1df4411b11df712d,0xb8f4d11df45d33c1,0x821df31466e11df4,0xc8f1f11dfa11df13,0xf3121df166021df1,0x4f34f3f8fb5f921d,0xf66521df658f6632,0xb22df192a920e756,0xe52df9926e1df192,0xf96269928e1df992,0xe91197979277ae1d,0xdf7831df27231df7,0x1df272331df72cf0,0x131df272431df703,0x3b1631df109f121f,0xac0df3b3b731df1,0xa0b82dfac41df2b9,0xbf20a1df9e31df2b,0xf931df0770742df5,0x1dfd0f0f52df341d,0x1dfa31df02e1dff3,0x74e1df041df60664,0x31df01941df10722,0xbc31df2b441df2bb,0x270d31df2b741df2,0x272727df0df775bf,0xf01ccf0a41df1027,0x1df4bfa11df1013b,0x61df2b92d9fb2f84,0x751df2ba2c82dfa4,0x72df261df2f91df9,0x6f2d22df1931df22,0x251df20e73c1df1b,0xfd1df851df6266bf,0x2b7031df22651df7,0x2bc51df2b351df11,0xdf2bf51df2b451df,0xef0df7161df27551,0x27d8f77261df2772,0xf1951df29d7361df,0xf13cf1a51df1d90d,0xc0dfc2f061dfb51d,0x1df266295a2a592c,0x1df1e3f2f22df1a3,0xf2162df5251df22c,0xc61df1e7dc1df540,0x61df112b7131df22,0xba61df2b071df2b9,0x7271df27b61df662,0x2e0f7371df272eaf,0xdcf1d61df6766277,0x66f61df166e61df1,0xe7032df3e7a77e9f,0xe7262df0e7db1df0,0x1df76760e7eb1df0,0x9af3f9aa9792e7fb,0xdf9e7a9a9a5cf9aa,0x454c71df4c1f4b71,0xa700eaf9f55d71df,0x70ea0682df7e1dfa,0x362dfaa09901a1df,0xfa606aa0bb1dfaa0,0x2f99aa90a9a9cb1d,0x281df40a9a9a9a90,0x4bf71df4bb31df04,0xdf4b081df4b351df,0xe71df40404040961,0xa71ead3fd2f181df,0xa232df0ea70ea22f,0x6a60ea0e96a1df0e,0xdf9aa9a9a9ab1dfa,0x9a955f99aa99a4f0,0xb77f4bc31df444ba,0xf4ba81df4b451df4,0xdf4ecf4681dfa61d,0xf8bf881df42d4781,0xbe1dfa7a0e60afa4,0x1df0eaabf0ea70ea,0x1df0ea562df0ea5a,0xa9a231df9aa1e9ea,0x99a13f9aa9aaaf9a,0x4bd31df444b690e6,0x664b551df4b091df,0xf4fcf4d81dfb61df,0xaf66f81df466e81d,0x72df532df4e79771,0xe7591df491df1e7e,0xe7691df0e7662df0,0x92e797791df76760,0x74e9e91df2e987f9,0xe7651df5e7c91df7,0xb91df891dfc61df2,0x1df55991df1bfd1f,0x9700e92af5531fb1,0xf990a907990de1df,0x6990291df990762d,0x4a1df3e9391df960,0x7b2b7b04406e9099,0xf040402b3b2b7b2b,0xa1dfc11df4042a1d,0x1df971e93af3b3b3,0xe9732df0e970e9fe,0x96960e9a99481df0,0x2e9ca1df3e9191df,0x2b7b2b7b5e9da1df,0x2b3b2b7b2b7b2b7b,0x17fc5fba1df8a1df,0xa1dfd11df3b3b60f,0x9790e64d0df3b3ba,0x32df0e970e91f1df,0x62df0e9381df0e99,0xdf99a99c81df0e99,0xdf2e95b1df2e94b1,0xb7b990e6960e96b1,0x67b2b7b2b7b2b7b2,0x29f3b1df0b1df2b6,0x11df661b1dfa01df,0x7a7704af662b1dfe,0xb7b4b7b01102e709,0x41df700e74b557b4,0x71df770d62df7705,0xf77a71df76067709,0x1010106e70771c1d,0xe78d0df550c1df10,0xb7b7331df3e797a0,0x57b4b7b4b7b4b7b4,0x82dff32df4e74b5,0xf77f41dfe41df1e7,0x871df76760e7d51d,0x7ac1df2e79c1df77,0xf5c1df0e7bc1df3e,0x56c1df27fd5f8c1d,0xdf557c1dff11df5,0x431df3e797a0e79d,0xb7b4b7b4b7b4b7b7,0x2df0e70e64b667b4,0x2df0e7d41df0e754,0x77bf77561df0e717,0xe76d1df2e75d1df7,0x1df0d1df770e6760,0x1df2d1df37f93f4d,0xd1df021df10f661d,0x192e7927975af663,0xaa9a4b1df9a9a9a1,0x1272727272727992,0xdfaa2f6f1a2ce1df,0xf1dfaa263faa2ee1,0xa3f12f1dfa26a620,0x4f1df181f13f1df1,0x1dfed0dfe2f5f1df,0xb71df21f2f1df89,0xa09bf0dfa8f1df9,0xf1df8a1df0c6f44f,0xdf0b1df681df6cfd,0x1df70d81df20f102,0x931df0712fbbfaf,0xdf5c1df0fafbf1df,0xd1df951df85fef1,0xf5f0d61dfad202df,0xf0211df47f14fb3f,0x21df606302df7f1d,0x602dfff1dff21dfe,0x47f14ff5f0702df,0xcf1df121df0402df,0x991df6afb4f502df,0xc71df631df3f1df,0xdf0a09dafae02df9,0xf0cafbaff02df2a1,0x1df781df91f9bf60,0x12df70e81df661b,0xa31df070bf442df,0xf3bf0d6f912df97f,0xfa51df43f70f6c1d,0xdfa0f661d1df2d1d,0x12df7f1df0660e61,0xf611dff0f0872df5,0x721df24f34f711d,0xfa0df0a12df612df,0xf34f606812df657f,0x87f976f66212df24,0x2ea934a1df99aa11,0x5b1df9aa9aca1df9,0x1df13f72df31aa9a,0x4b051df173a37194,0x44f99314b14b14b1,0xa362f3f02df359f3,0xaa33c0dfaa3632df,0xdfb7fa36a63832df,0x2c91df77aff2fb32,0x43f72df347831df2,0x42ba492a294281df,0x1c1df7742b42b42b,0x75bf541df25bf273,0xdf7161df2729c1df,0xdf773271df2725d1,0x7f316f69fcbf3bf1,0x821df330f3912df9,0xb72df2d32dfc32df,0xdfb6f25c0df4c0df,0x2df342df042df142,0xf272f694f78f6224,0xfc4f842df642dfe3,0xf731df4f1df31f86,0xf04fb7f3a1dfd71d,0xa942df97a1dfe71d,0xfaa1dfa581df97cf,0x62b1df881df23fc7,0x642df0c1dff81df6,0x42df74c1df4bfe6f,0xf151df79cf072dfb,0x1fc42df7c1df251d,0x1df663d1dfb51dfb,0x42df7f1df6f1dff6,0xdfc3f1c0df772dfd,0xe42dfcf1df07f601,0x1df66212df67f79f,0xae0df11f50f0e652,0x911f50f0e6052df6,0xf99a9a9aa9ae91df,0xa6b1df92ea99da1d,0xdf4b441df444baa9,0x1dfa7ac51df4ba62,0x1dfa661dfa70eafc,0x71df4bb62df4b76,0x2dfa44b0df4df1df,0x8f49bf811df2eac0,0xd4fc62dfc7f0e946,0x7aa6a6a862dfa96f,0xdf2bf71df112b722,0xb92a292b77f2ba62,0x91df2b372df2ba2,0xdf277ac1df772727,0xf7261dfd51df2261,0xf1df371df2726d1d,0xf2d02df115b0df1e,0xf911df1d0f2b72d,0xdfc42df0e714cf17,0x2dfe62df8af6d472,0x91df40f26e4f62f6,0x3f4ba1df4334411b,0x43b1dfa493a39443,0xa41df13cbf31471f,0x2df371153f18c1df,0x14d1df861df173b7,0xdf602dfff1df1b0f,0x1df38d3a9f01f702,0xf3a12df612df8d21,0x9fb3f01f921df3c0,0x1f88fa72dfe42dfa,0x98f63672df572dff,0x9a9a9a9a9a9f4f36,0x741df4456a3e696a,0x72e6f51df5372df5,0xf6471df2e69d1df6,0xe6499f4102df571d,0x1df2e6122df6a7f2,0x452df2e6b21df6a2,0xb72270e6ce0df2e6,0xbb62df2b081df112,0xa6626292e6a81df2,0x1df272bc1df72727,0xdf67bf2620e67636,0x222df2e6106f1202,0x2df2e6c21df66262,0x1150e6a6f6626255,0x392e643b43b43344,0x2e615151331a6636,0x402df671df663637,0xe6812df63bb0df3,0x652df3e6721df363,0x5f1df50e67d66363,0x81df3bb32df3b53b,0x2e68bf3bc62df3b1,0x41df5842df5a2e69,0x2e6061df5472df58,0xdf502df771df2e67,0xdf2e6411dfe1fa72,0x52df6d21df2e6322,0x1e6ae0df3e60]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_x_8 := toC16 s17_d_8
theorem s17_n_8 : 40 = s17_d_8.length := rfl
def s17_d_9:=[[w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_9 : LevelN true s17_T 9 s17_d_9 := levelStep_fast (nl := 40) (nx := s17_x_8) (decHints s17_P 40 [0xf94f62f3cfb2fc0f,0xfdf2f78f30fa0fa4,0x2f4cf38f6d72f68f,0xfc4f92f2db0fe2f8,0x81fed88fa2f10f00,0x4fd2f48f9dd4fc2f,0x71f98fb4f58f20fe,173]) s17_cfg s17_l_8 s17_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 10 := lowSearch s17_B s17_l_9 (by decide +kernel)

def stop_T : Nat := 15879371636137175726
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,4,20),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,10,[1,3,2,0,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,10,[1,3,2,0,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[63],[61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [9223372036854775808]
def stop_QM : List Nat := [2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 1 1 1 2 1 1 stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10:=[[w1,w4,w3,w0,w2,w885]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [0xcafe0]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 15879371636137175726
def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 6) (p2 := 38) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127880__k13

theorem PEqualNP.Outside.V_meta_127880__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15879371636137175726 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15879371636137175726 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127880__k13.upper, PEqualNP.Outside.V_meta_127880__k13.lower⟩
