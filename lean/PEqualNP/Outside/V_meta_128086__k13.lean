import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128086__k13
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
def w0 : Nat := 0xf0f0f0f0f0f0f0f0
def w1 : Nat := 0xffff0000ffff0000
def w2 : Nat := 0xff00ff00ff00ff00
def w3 : Nat := 0xffffffff00000000
def w4 : Nat := 0xcccccccccccccccc
def w5 : Nat := 0xaaaaaaaaaaaaaaaa
def w6 : Nat := 0xaa00aa00aa00aa00
def w7 : Nat := 0xffffffffffff0000
def w8 : Nat := 0xff000000ff000000
def w9 : Nat := 0xfcfcfcfcfcfcfcfc
def w10 : Nat := 0xffffaa00ffffaa00
def w11 : Nat := 0xff00ff00
def w12 : Nat := 0xaaaa0000aaaa
def w13 : Nat := 0xf0f0f0f00000000
def w14 : Nat := 0xff00ff00ff000000
def w15 : Nat := 0xc0c0c0c0c0c0c0c
def w16 : Nat := 0xf0f00000f0f0
def w17 : Nat := 0xffffff00ffffff00
def w18 : Nat := 0xff00
def w19 : Nat := 0xfffff0f0fffff0f0
def w20 : Nat := 0xffffaa00
def w21 : Nat := 0xfcfc0000fcfc
def w22 : Nat := 0xfffffffff0f0f0f0
def w23 : Nat := 0xffff0000ffffff00
def w24 : Nat := 0xf000f000f000f0
def w25 : Nat := 0xff000000ff00
def w26 : Nat := 0xf0f0f0f0fcfcfcfc
def w27 : Nat := 0xffffffffaa00aa00
def w28 : Nat := 0xcccc0000cccc
def w29 : Nat := 0xffff0f0fffff0000
def w30 : Nat := 0x55ff55ff00000000
def w31 : Nat := 0xf000f000f000f00
def w32 : Nat := 0xffffccccffffcccc
def w33 : Nat := 0xffff00000000
def w34 : Nat := 0xf0f0f0f0f0f0000
def w35 : Nat := 0xf000f000ff00ff00
def w36 : Nat := 0xffff55ffffff0000
def w37 : Nat := 0xffaaffaaffaaffaa
def w38 : Nat := 0xccccfcfcccccfcfc
def w39 : Nat := 0xfaf0faf0faf0faf0
def w40 : Nat := 0xaa00aa00
def w41 : Nat := 0xcccccccc
def w42 : Nat := 0xcccccccc00000000
def w43 : Nat := 0xffffffffffffaa00
def w44 : Nat := 0xeeeeeeeeeeeeeeee
def w45 : Nat := 0xf0000000f0
def w46 : Nat := 0xff00ff0000000000
def w47 : Nat := 0xaa000000aa00
def w48 : Nat := 0xf0f0f0f0faf0faf0
def w49 : Nat := 0xaa00aa0000000000
def w50 : Nat := 0x2222222222222222
def w51 : Nat := 0xf0f0f0f0fffffaf0
def w52 : Nat := 0xfff0fff0fff0fff0
def w53 : Nat := 0xff00fff0ff00fff0
def w54 : Nat := 0xcccc0c0ccccc0c0c
def w55 : Nat := 0xfffffffffffff0f0
def w56 : Nat := 0xf0f0fcfcf0f0fcfc
def w57 : Nat := 0xf0f0f0f0fff0fff0
def w58 : Nat := 0xffff0000ffffaa00
def w59 : Nat := 0x3030303030303030
def w60 : Nat := 0xffffffffff000000
def w61 : Nat := 0x88008800cccccccc
def w62 : Nat := 0xf0f0f000f0f0f000
def w63 : Nat := 0xffff00f0ffff00f0
def w64 : Nat := 0xffffccccffff0000
def w65 : Nat := 0xa000a000a000a00
def w66 : Nat := 0xff000f00ff000000
def w67 : Nat := 0xff005500ff005500
def w68 : Nat := 0xf0f0f0f0f0f0fcfc
def w69 : Nat := 0xf0f0a000f0f0a00
def w70 : Nat := 0xaa00aa00aa00aa
def w71 : Nat := 0x3333000033330000
def w72 : Nat := 0xf0f00000fcfc
def w73 : Nat := 0xffffaa0000000000
def w74 : Nat := 0xff00aa00ff00aa00
def w75 : Nat := 0xffff0000
def w76 : Nat := 0xff000000ff00ff00
def w77 : Nat := 0xf000f00
def w78 : Nat := 0xf0f0c0c0f0f0c0c
def w79 : Nat := 0x44cc44cc44cc44cc
def w80 : Nat := 0x8800880088008800
def w81 : Nat := 0x55ff55ff55ff0000
def w82 : Nat := 0xf0f00000f0f0000
def w83 : Nat := 0xf0f00000f0f00000
def w84 : Nat := 0xf0f0f000f0f0f00
def w85 : Nat := 0xaaaa0a0aaaaa0a0a
def w86 : Nat := 0xfff00000fff0
def w87 : Nat := 0xee00ee00ee00ee
def w88 : Nat := 0xcccccccccccc0000
def w89 : Nat := 0xcccccccc000044cc
def w90 : Nat := 0xff0fff00ff0fff00
def w91 : Nat := 0xff00cc00ff000000
def w92 : Nat := 0xf5fff5ff00000000
def w93 : Nat := 0xff00f000ff00f0
def w94 : Nat := 0xf0000000ff00
def w95 : Nat := 0xfffff000ffffff00
def w96 : Nat := 0xffffaa00ffff0000
def w97 : Nat := 0xfaf0faf000000000
def w98 : Nat := 0xf0f0a000ffffaa00
def w99 : Nat := 0xf0f0f0f0000050f0
def w100 : Nat := 0xff000000ff0000
def w101 : Nat := 0xaaaafafaaaaafafa
def w102 : Nat := 0xff00ff00ff00f000
def w103 : Nat := 0xcccccccc44cc44cc
def w104 : Nat := 0xf0f0f0f0a000a00
def w105 : Nat := 0xfffffff0fffffff0
def w106 : Nat := 0xccccccfcccccccfc
def w107 : Nat := 0xffaa0f0affaa0f0a
def w108 : Nat := 0xffaaff0affaaff0a
def w109 : Nat := 0xffffaaaaffffaaaa
def w110 : Nat := 0xf0f0fffff0f0f0f0
def w111 : Nat := 0xf0f0f0f0fffff0f0
def w112 : Nat := 0xaaaaaaaa0000aaaa
def w113 : Nat := 0xaaaaaa00aaaaaa
def w114 : Nat := 0xff00f000ff00f000
def w115 : Nat := 0xc0c00000c0c
def w116 : Nat := 0xfcfcfcfcf0f0f0f0
def w117 : Nat := 0xffff0c0cffff0c0c
def w118 : Nat := 0xffffff00ff0000
def w119 : Nat := 0xf000f000f000ff00
def w120 : Nat := 0xa8a80000a8a8
def w121 : Nat := 0xffffffff0a000a00
def w122 : Nat := 0xf0f0f5fff0f0f0f0
def w123 : Nat := 0xfcfcfcfc000054fc
def w124 : Nat := 0xffccffccffccffcc
def w125 : Nat := 0xff22ff22ff22ff22
def w126 : Nat := 0xcccccccc00cc00cc
def w127 : Nat := 0xf000f0000000000
def w128 : Nat := 0xffff0000f0f0
def w129 : Nat := 0x33003300ff00ff00
def w130 : Nat := 0xff00ff00ff003300
def w131 : Nat := 0xf0f0f0f0fcf0fcf0
def w132 : Nat := 0xf000f000fc00fc00
def w133 : Nat := 0x88000000cccc
def w134 : Nat := 0xffffccccffff44cc
def w135 : Nat := 0xccccccccffffeecc
def w136 : Nat := 0xf0f0f5ff00000000
def w137 : Nat := 0xff0f0000ff0f0000
def w138 : Nat := 0xc0c0f0f0c0c0f0f0
def w139 : Nat := 0xf0ff0f00f0ff0f0
def w140 : Nat := 0xffff000000000000
def w141 : Nat := 0xff0000000000
def w142 : Nat := 0xffffff00ffff0000
def w143 : Nat := 0xff003300ff003300
def w144 : Nat := 0x55ff00000000
def w145 : Nat := 0xf000f000f000000
def w146 : Nat := 0xaa00aa00aa000000
def w147 : Nat := 0xffff0000ffff0f00
def w148 : Nat := 0xffff0000ffffcc00
def w149 : Nat := 0x33000000ff00
def w150 : Nat := 0xfffffaf0fffffaf0
def w151 : Nat := 0xa0a0a8a8a0a0a8a8
def w152 : Nat := 0xf5fff5fff0f0f0f0
def w153 : Nat := 0xddffddffcccccccc
def w154 : Nat := 0xfaf0faf0f0f0f0f0
def w155 : Nat := 0xffff0a00ffff0a00
def w156 : Nat := 0xbb33bb3300000000
def w157 : Nat := 0xffff8800ffff8800
def w158 : Nat := 0xf0f0f0f0f0f0faf0
def w159 : Nat := 0xcccccccccccc44cc
def w160 : Nat := 0xff000f00ff000300
def w161 : Nat := 0xfffff000fffffc00
def w162 : Nat := 0x55ff55ffaa00aa00
def w163 : Nat := 0xfcfcfcfcf4fcf4fc
def w164 : Nat := 0xc0c0c0c0c0c0c0c0
def w165 : Nat := 0xff30ff30ff30ff30
def w166 : Nat := 0xccfcccfcccfcccfc
def w167 : Nat := 0xfff0ff00fff0ff00
def w168 : Nat := 0xffff3030ffff3030
def w169 : Nat := 0xaaf0fa00aaf0fa
def w170 : Nat := 0xeeee0e0eeeee0e0e
def w171 : Nat := 0x5555000055550000
def w172 : Nat := 0xfafafafafafafafa
def w173 : Nat := 0xcc00cc00cc00cc00
def w174 : Nat := 0xff00ff00f000f000
def w175 : Nat := 0xf0f0ffff00000000
def w176 : Nat := 0xffff0000ffffcccc
def w177 : Nat := 0xffff55ff00000000
def w178 : Nat := 0xffffffff0000aa00
def w179 : Nat := 0xf0f0faf0f0f0faf0
def w180 : Nat := 0xff0f0f0fff000000
def w181 : Nat := 0x55ff55ff50f050f0
def w182 : Nat := 0xf0f0fcfc00000000
def w183 : Nat := 0xff00ff00ff005500
def w184 : Nat := 0xffffffff44cc44cc
def w185 : Nat := 0xffff44ccffff44cc
def w186 : Nat := 0x880088008800cccc
def w187 : Nat := 0xfcfcfcfc54fc54fc
def w188 : Nat := 0xffffccccffffeecc
def w189 : Nat := 0xfcfcfcfcfefcfefc
def w190 : Nat := 0xf0f0f4fcf0f0f4fc
def w191 : Nat := 0xfffff5ffffff0000

def s0_T : Nat := 5642533481369980494
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 14612714913291487946
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 4668615201137508554
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s2_s_0
  · exact s2_s_1
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,6,7,14],[0,2,4,5,8,9,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,3,1]]
def s2_d_3 : List (List Nat) := [[w70,w5,w4,w0],[w5,w164,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 2 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 2) (nx := s2_x_3) (decHints s2_P 4 [0x3210]) s2_cfg (s2_l_3) s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 1 = s2_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 8391460049216894068
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 3530313026206839038
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,6,7,12,13],[0,8,9,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3459029419618791662
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s5_s_0
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6,7,12,13,14,15,28,29],[0,4,8,9,10,11,16,17,18,19,20,21,22,23,24,25,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 (Nat.pow 2 20 - 1) 12 20 (Nat.pow 2 20) (mkRep 20 12) (Nat.pow 2 240 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w5,w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x5e0]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 1 = s5_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 7378697629483820646
def s6_R : List Nat := [0,1]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 17795682518166861558
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s7_s_0
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,4,5,6,7],[0,3])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [0x1e0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 14033993530586874562
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,2],true) := mkSlice (w := 1) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[1,2],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s8_s_0
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x1e0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 4666363366963560642
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(71777214294589695,4,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,6,7,14],[0,2,3,4,5,8,9,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,4,3,5,2,6]]
def s9_d_3 : List (List Nat) := [[0x8a8a8a8a8a8a8a8a,w4,w0,w2],[0xa2a2a2a2a2a2a2a2,w4,w0,w2],[w5,w164,w9,w2],[w5,w4,w0,0xff0cff0cff0cff0c],[w5,w4,w0,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 5 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w15,w5,w4,w0,w2],[w59,w5,w4,w0,w2],[w5,w164,w4,w0,w2],[w5,w4,w0,w9,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 5) (nx := s9_x_3) (decHints s9_P 10 [0x2216501430]) s9_cfg (s9_l_3) s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 4 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (decHints s9_P 8 [0x5e13542be0]) s9_cfg (s9_l_4) s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 6221254864074593878
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s10_s_0
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,4,6],[0,3,5,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x2e0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 6655295901103053916
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 13599952493558414524
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s12_s_0
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x1e0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 13491864453208914748
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (23925738098196565,3,[1,2],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(23925738098196565,3,[1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s13_s_0
  · exact s13_s_1
  · exact s13_s_2
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,8,9,11,12,13,15],[0,1,6,7,10,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 3 3 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2]]
def s13_d_5 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 10 [0x7e01e22e03e12e0]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 9404222468949967490
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,3,[1,2],true) := mkSlice (w := 1) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,3,[1,2],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s14_s_0
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x1e0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 14466345691984873666
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s15_s_0
  · exact s15_s_1
  · exact s15_s_2
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,6,7,11,14,15],[0,2,3,4,5,8,9,10,12,13])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 3 3 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,0,2]]
def s15_d_5 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 12 [0xe03e21e03e1005e1,0x1]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 1 = s15_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 3670489703535096560
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,5,6,7,9,12,13],[0,1,2,3,8,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 2309818903927070734
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(3689348814741910323,4,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,13],[0,4,5,6,7,8,9,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,4,3,5,2,6]]
def s17_d_3 : List (List Nat) := [[0xa0aaa0aaa0aaa0aa,w4,w0,w2],[0xaa0aaa0aaa0aaa0a,w4,w0,w2],[w5,w4,0xf000f000f000f000,w52],[w5,w166,w0,w2],[w5,0xcfcccfcccfcccfcc,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 5 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w24,w5,w4,w0,w2],[w31,w5,w4,w0,w2],[w5,w4,0xf000f000f000f000,w0,w2],[w5,w4,w0,w2,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 5) (nx := s17_x_3) (decHints s17_P 10 [0x2206510431]) s17_cfg (s17_l_3) s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 4 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (decHints s17_P 10 [0x35425e05e13e0]) s17_cfg (s17_l_4) s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 1 = s17_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 17298027165724373006
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s18_s_0
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,12,13,14,15],[0,4,5,6,7,8,9,10,11])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0xae0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 3468035656802955278
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (12297829382473034410,6,[1,2,3,4],true) := mkSlice (w := 1) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (4919131752989213764,4,[2,3,4],true) := mkSlice (w := 2) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (2459565876494606882,4,[2,3,4],true) := mkSlice (w := 1) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (9838263505978427528,4,[2,3,4],true) := mkSlice (w := 3) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (47851476196393130,4,[1,2,4],true) := mkSlice (w := 1) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SliceProp true s19_R s19_T (225176545447116,3,[2,3],true) := mkSlice (w := 2) s19_B s6_B s6_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,6,[1,2,3,4],true),(3689348814741910323,6,[0,2,3,4],false),(71777214294589695,6,[0,1,2,4],false),(4919131752989213764,4,[2,3,4],true),(2459565876494606882,4,[2,3,4],true),(9838263505978427528,4,[2,3,4],true),(11574427654092267680,3,[1,3,4],false),(47851476196393130,4,[1,2,4],true),(93823560602965,4,[1,2,3],false),(14355442858917939,4,[0,2,4],false),(56294136361779,4,[0,2,3],false),(225176545447116,3,[2,3],true)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s19_s_0
  · exact s19_s_1
  · exact s19_s_2
  · exact s19_s_3
  · exact s19_s_4
  · exact s19_s_5
  · exact s19_s_6
  · exact s19_s_7
  · exact s19_s_8
  · exact s19_s_9
  · exact s19_s_10
  · exact s19_s_11
  · exact s19_s_12
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(11,[]),(6,[]),(10,[]),(7,[]),(9,[]),(12,[]),(4,[]),(8,[]),(3,[(2,2,3)]),(3,[]),(3,[(1,2,3)]),(2,[]),(5,[]),(3,[(0,2,3)]),(6,[(1,1,2)]),(1,[]),(0,[]),(1,[(2,1,3)]),(6,[(2,0,2)]),(3,[(2,3,2)]),(1,[(1,2,3)]),(0,[(2,1,2)]),(2,[(2,1,3),(2,0,4)]),(0,[(1,1,2)]),(4,[(2,0,2)]),(6,[(1,0,2)]),(5,[(1,1,2)]),(3,[(2,2,3),(2,0,4)]),(1,[(1,2,3),(2,1,3)]),(0,[(2,1,2),(1,3,4)]),(6,[(2,0,2),(1,1,2)]),(3,[(2,2,3),(1,1,4)]),(4,[(1,0,2)]),(0,[(2,1,3),(2,0,4)]),(3,[(1,2,3),(0,2,3)]),(1,[(0,1,3)]),(1,[(1,2,3),(0,1,3)]),(9,[(2,0,1)]),(3,[(2,3,2),(1,1,4)]),(5,[(2,2,1)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,12,13,14,15,21,28,29],[0,4,5,6,7,8,9,10,11,16,17,18,19,20,22,23,24,25,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 40 40 (Nat.pow 2 22 - 1) 10 22 (Nat.pow 2 22) (mkRep 22 10) (Nat.pow 2 220 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,3,2,4,7,5,8,6,9,12,10,13,14,11,17],[15,18,16,19,21,41,42,22,46,40,26,75,49,48,87,58],[23,27,72,54,55,62,47,86,56,134,31,73,60,67,68,45],[50,78,57,76,83,25,30,29,33,71,81,53,52,44,70,28],[77,88,66,51,59,65,63,93,24,125,61,69,74,43,80,79],[82,64,85,101,106,137,130,142,84,132,89,102,96,99,90,105],[94,97,91,98,107,110,135,119,141,127,126,128,118,136,129,131],[124,144,146,147,156,20,34,176,140,180,95,100,103,108,112,114],[113,116,111,32,120,121,122,123,133,138,148,173,158,192,143,202],[37,92,139,152,154,160,161,104,163,184,178,179,181,188,115,155],[157,166,174,189,149,198,150,151,196,200,153,175,185,187,167,193],[168,117,109,201,145,203,39,36,177,186,197,170,182,159,172,191],[183,164,162,171,190,169,194,195,165,199,38,35]]
def s19_d_3 : List (List Nat) := [[w16,w4,0xf0a0f0aaf0a0f0aa,w17],[0xf0f0ff00f0f0ff0,w4,w37,w1],[w54,w0,w108,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 3 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w45,w84,w4,w37,w1],[w16,w84,w4,w37,w17],[w16,w5,w4,0xcfcfcf00cfcfcf00,w2],[w16,w5,w38,w0,w90],[w16,w5,0xcfcfcfcccfcfcfcc,w2,w17],[w16,w54,w0,w37,w17],[w16,w4,w62,w37,w17],[w16,w4,w0,w125,w17],[w16,w4,w0,w107,w17],[w16,w4,w0,w108,w17],[w16,w38,w0,w37,w17],[w86,w4,w0,w108,w1],[0xaa00fa00aa00fa,w4,w0,w53,w1],[w169,w54,w0,w2,w1],[w169,w38,w0,w2,w1],[0xee000e00ee000e,w4,w0,w2,w1],[w87,w24,w59,w0,w1],[w87,w24,w71,w0,w1],[w87,w93,w4,w0,w1],[w87,w138,w0,w2,w1],[0xfff0f000fff0f0,w5,w38,w0,w2],[0xf0f0ff00f0f0ff0,w5,w4,w2,w1],[w139,w5,w38,w0,w2],[w139,w5,0xcfcffcfccfcffcfc,w0,w2],[0x2e2e0e0e2e2e0e0e,w138,w0,w2,w1],[w71,w44,w0,w2,w63],[0xaaaa000aaaaa000a,0xcccc000ccccc000c,w0,w2,w1],[w85,w54,w0,w2,w19],[w85,w54,w0,w2,w17],[0xaaaaaa0aaaaaaa0a,0xcccccc0ccccccc0c,w0,w2,w1],[w5,w54,w0,w53,w17],[w5,w4,w62,w53,w1],[w5,w4,w0,w2,0xff0f00f0ff0f00f0],[w5,w106,w0,w2,w137],[w5,w106,w0,w2,w63],[w5,w38,w0,w2,w63],[0xccc0fff0ccc0fff0,w44,w0,w2,w1],[w54,w0,w2,w107,w1],[w54,w0,w2,w108,w1],[w4,0xeeee000eeeee000e,w0,w2,w1],[w4,w170,w0,w2,w17],[w4,0xeeeeee0eeeeeee0e,w0,w2,w1],[w4,0xf0a0f0aaf0a0f0aa,w0,w1,w17],[w4,w62,w37,w1,w105],[w4,w0,w2,0xff220f02ff220f02,w1],[w4,w0,w2,0xffeeff0effeeff0e,w1],[w4,w0,w53,w108,w1],[w4,w0,w107,w1,w17],[w38,w0,w2,w107,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 3) (nx := s19_x_3) (decHints s19_P 16 [0x6cbb3fbbd6ebbdab,0xabebbbfbbbab3]) s19_cfg (s19_l_3) s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4 : 49 = s19_d_4.length := by decide +kernel
def s19_d_5_0 : List (List Nat) := [[w45,w84,w5,w4,w2,w1],[w45,w50,w4,w0,w2,w1],[w45,w85,w4,w0,w2,w1],[w45,0xaaaaaa0aaaaaaa0a,w4,w0,w2,w1],[w45,w5,w54,w0,w2,w1],[w45,w5,0xcccccc0ccccccc0c,w0,w2,w1],[w45,w5,w4,w62,w2,w1],[w45,w5,w4,w0,w2,w137],[w45,w5,w4,w0,w2,w63],[w45,w5,w4,w0,w53,w1],[w45,w5,w106,w0,w2,w1],[w45,w5,w38,w0,w2,w1],[w45,0xaaaaaafaaaaaaafa,w4,w0,w2,w1],[w45,w101,w4,w0,w2,w1],[w45,w4,w44,w0,w2,w1],[w45,w4,w0,w37,w1,w17],[0xfc000000fc,w5,w4,w0,w2,w1],[w16,w70,w54,w0,w2,w1],[w16,w70,w4,w0,w2,w19],[w16,w70,w38,w0,w2,w1],[w16,0xaa00fa00aa00fa,w4,w0,w2,w1],[w16,w169,w4,w0,w2,w1],[w16,w87,w4,w0,w2,w1],[w16,w24,w5,w4,w0,w17],[w16,w100,w5,w38,w0,w2],[w16,w100,w101,w4,w0,w2],[w16,w93,w5,w4,w0,w2],[w16,0xfff0f000fff0f0,w5,w4,w0,w2],[w16,w82,w5,w38,w0,w2],[w16,w84,w5,w4,w2,w1],[w16,w84,w5,w4,w2,w17],[w16,w139,w5,w4,w0,w2],[w16,w50,w4,w0,w2,w19],[w16,w50,w4,w0,w2,w17],[w16,0x2222f2f22222f2f2,w4,w0,w2,w1],[w16,w59,w5,w4,w2,w19],[w16,w59,w5,w4,w2,w17],[w16,w85,w54,w0,w2,w1],[w16,w85,w4,w0,w2,w19],[w16,w85,w4,w0,w2,w17],[w16,w85,w38,w0,w2,w1],[w16,w5,w54,w0,w2,w19],[w16,w5,w54,w0,w2,w17],[w16,w5,w4,w62,w2,w1],[w16,w5,w4,w62,w2,w17],[w16,w5,w4,w0,w2,w90],[w16,w5,w4,w0,w2,w63],[w16,w5,w4,w0,w2,w168],[w16,w5,w4,w0,w53,w17],[w16,w5,w4,w0,w90],[w16,w5,w4,w0,w124,w17],[w16,w5,w4,w9,w2,w17],[w16,w5,w106,w0,w2,w1],[w16,w5,w38,w0,w2,w1],[w16,w5,w38,w0,w2,w19],[w16,w5,w38,w0,w2,w17],[w16,w101,w54,w0,w2,w1],[w16,w101,w4,w0,w2,w17],[w16,w101,w38,w0,w2,w1],[w16,w54,w0,w2,w37,w1],[w16,w4,w170,w0,w2,w1],[w16,w4,w44,w0,w2,w17],[w16,w4,w0,w2,w125,w1],[w16,w4,w0,w2,w107,w1],[w16,w4,w0,w2,w108,w1],[w16,w4,w0,w37,w1,w17],[w16,w4,w0,w37,w17],[w16,w38,w0,w2,w37,w1],[w21,w5,w4,w0,w2,w17],[0xff300000ff30,w5,w4,w0,w2,w1],[w86,w24,w5,w4,w0,w1],[w86,w50,w4,w0,w2,w1],[w86,0xaaaa000aaaaa000a,w4,w0,w2,w1],[w86,w5,0xcccc000ccccc000c,w0,w2,w1],[w86,w5,0xccccfffcccccfffc,w0,w2,w1],[w86,0xaaaafffaaaaafffa,w4,w0,w2,w1],[w86,w4,w44,w0,w2,w1],[0xaa000a00aa000a,w4,w0,w2,w53,w1],[0xc000f000c000f0,w5,w4,w0,w2,w1],[w87,w24,w4,w0,w1],[w87,w59,w0,w2,w1],[w87,w71,w0,w2,w1],[w87,w4,w0,w2,w1,w19],[0xf0000000f00000,w5,w4,w0,w2,w63],[w24,w84,w5,w4,w1,w17],[w24,w50,w4,w0,w52,w1],[w24,w50,w4,w0,w1,w17],[w24,w50,w166,w0,w2,w1],[w24,w59,w44,w0,w2,w1],[w24,w71,w44,w0,w2,w1],[w24,w5,w4,w83,w0,w17],[w24,w5,w4,w62,w1,w17],[w24,w5,w4,w0,w53,w1],[w24,w5,w4,w0,w137,w17],[w24,w5,w4,w0,w90,w1],[w24,w5,w4,w0,w165,w1],[w24,w5,w4,w0,0xff33ff00ff33ff00,w1],[w24,w5,w4,w0,w167,w1],[w24,w5,w4,w0,w63,w17],[w24,w5,w106,w0,w2,w1],[w24,w5,w38,w0,w2,w1],[w24,w5,0xcfcfcccccfcfcccc,w0,w2,w1],[w24,w4,w44,w0,w1,w17],[0xf300f000f300f0,w5,w4,w0,w2,w1],[0xfc00fc00fc00fc,w5,w4,w0,w1,w17],[0xff003000ff0030,w5,w4,w0,w2,w1],[w93,w50,w4,w0,w2,w1],[w93,w5,w4,w83,w0,w2],[w93,w5,w4,w0,w1,w17],[w93,w4,w44,w0,w2,w1],[w84,w50,w4,w0,w2,w1],[w84,w4,w0,w37,w1,w17],[w139,w5,w4,w0,w2],[w50,w4,w62,w0,w2,w1],[w50,w4,w0,w2,w53,w1],[w50,w4,w0,w2,w1,w63],[w50,w4,w0,w2,w1,w105],[w71,w5,w4,w0,w2,w63],[w71,w44,w0,w2,w52,w1],[0x33f300f033f300f0,w5,w4,w0,w2,w1],[w85,w54,w0,w2,w1],[w85,w4,w0,w2,w53,w1],[w5,0xccc0fff0ccc0fff0,w4,w0,w2,w1],[w5,w54,w0,w2,w53,w1],[w5,w4,0xcfcfcf00cfcfcf00,w0,w2,w1],[w5,w4,0xf030f000f030f000,w0,w2,w1],[w5,w4,w83,w0,w2,w63],[w5,w4,w62,w2,w1,w19],[w5,w4,w62,w2,w1,w105],[w5,w4,w0,0xfcfcfc00fcfcfc00,w2,w1],[w5,w4,w0,w2,0xff00fffcff00fffc,w1],[w5,w4,w0,w2,0xffc0fff0ffc0fff0,w1],[w5,w4,w0,w2,w1,0xffff00fcffff00fc],[w5,w4,w0,w2,w1,0xffffff30ffffff30],[w5,w4,w0,w2,w63,w32],[w5,w4,w0,w2,w168,w17],[w5,w4,w0,w53,w1,w17],[w5,w106,w0,w2,w1,w17],[w5,w38,w0,w2,w53,w1],[w5,w38,w0,w2,w52,w1],[w5,w38,w0,w2,w1,w19],[w5,w38,w0,w2,w1,w17],[w5,0xccccfffcccccfffc,w0,w2,w52,w1],[w5,0xcfcfcfcccfcfcfcc,w0,w2,w1,w17],[w101,w4,w0,w2,w53,w1],[w138,w44,w0,w2,w1],[w4,w170,w0,w2,w1],[w4,w44,w62,w0,w2,w1],[w4,w44,w0,w2,w53,w1],[w4,w44,w0,w2,w1,w63]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5_0 : LevelN true s19_T 5 s19_d_5_0 := levelStep_fast (nl := 49) (nx := s19_x_4) (decHints s19_P 421 [0x1cdcb85011aebf0f,0x101fafcddacd01f8,0x11fcd7c0d4b3fed0,0x111f0810edb3fb3f,0xfdaa1a16ca140c38,0xf881eb0b4fbfb2b,0x10fa144388c11dd0,0x336319c500f8c45,0xb21fac41d4b7f01d,0xfbfb00ac42ab20f6,0xabdbd6bb02a66bc5,0xdcb11c6c3d42d2d8,0xbed04d330f3dfb02,0xf30f88cd0ccd42d,0xbd60422e021f424,0xb5dfc0e0810881bd,0xd50fa1a840f2fb1c,0xa166231f0622cb64,0x2c2250f60fbcd1fa,0xb2b1c4b4b6ccc6d8,0xf44334d5d343cfbf,0xbdbd5540f2c40f40,0xf13abdb40f40f66,0x1011a08812b2b5d6,0x4081170fa80f70f8,0x508811cc41faa1a1,0x1e61ea7d3dc2e31e,0x7d33190f0e166dc3,0xf2dc06607c4c5136,0xc0d11f2e07d0a0,0x50011a4c0e013030,0xbab1b1b51ffbfb2b,0xa0f1a420e0b0f42e,0xdcbcbdd6dcbcb8d0,0xd4141cc55f3d55f2,0xbb08816030fdda18,0x52b2b004166f0f9d,0xf20f2b2b812b5ed,0xf0e60e161f11411,0xe60ecb60ecb1e69,0x110631f0e269c71f,0x10a0f9c]) s19_cfg (s19_l_4) s19_n_4 rfl (by decide +kernel)
def s19_d_5_1 : List (List Nat) := [[w4,0xf000f0f0f000f0f0,w0,0xfaaafafafaaafafa,w2,w1],[w4,0xf0a0ffaaf0a0ffaa,w0,w2,w1],[w4,w83,w0,w37,w17],[w4,w62,w0,w37,w1,w17],[w4,w0,w2,w53,0xffaafffaffaafffa,w1],[w4,w0,w2,w90,0xffafffaaffafffaa,w1],[w4,w0,w2,w125,w1,w19],[w4,w0,w2,w107,w1],[w4,w0,w90,w37,w1],[w4,w0,w90,0xffafffaaffafffaa,w1],[w4,w0,w125,w1,w17],[w4,w0,w37,w167,w1],[w4,w0,w37,w1,w19,w17],[w4,w0,w37,w1,w17,w105]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5_1 : LevelN true s19_T 5 s19_d_5_1 := levelStep_fast (nl := 49) (nx := s19_x_4) (decHints s19_P 60 [0xfc7f7466335e4114,0x10f9ddb1b1b8b4c7,0xc6c3c0e6c22110e4,0xe4226622e41e2666,0x66550efb6bc4e622,0x79d71e4]) s19_cfg (s19_l_4) s19_n_4 rfl (by decide +kernel)
def s19_d_5 : List (List Nat) := (s19_d_5_0 ++ s19_d_5_1)
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := (LevelN_append s19_l_5_0 s19_l_5_1)
def s19_x_5 := toC16 s19_d_5
set_option maxHeartbeats 0 in
theorem s19_n_5 : 164 = s19_d_5.length := by decide +kernel
def s19_d_6 : List (List Nat) := [[w45,w16,w5,w4,w0,w2,w1],[w45,w24,w5,w4,w0,w2,w1],[w45,w5,w4,w0,w2,w1],[w45,w5,w4,w0,w2,w1,w17],[0x303000003030,w16,w5,w4,w0,w2,w1],[w16,w70,w4,w0,w2,w1],[w16,w24,w5,w4,w0,w2,w1],[w16,w100,w5,w4,w0,w2],[w16,w82,w5,w4,w0,w2],[w16,w50,w4,w0,w2,w1],[w16,w59,w5,w4,w0,w2,w1],[w16,w59,w5,w4,w2,w1],[w16,w85,w4,w0,w2,w1],[w16,w5,w54,w0,w2,w1],[w16,w5,w4,w38,w0,w2,w1],[w16,w5,w4,w0,w9,w2,w1],[w16,w5,w4,w0,w2,w53,w1],[w16,w5,w4,w0,w2,w124,w1],[w16,w5,w4,w0,w2,w52,w1],[w16,w5,w4,w0,w2,w1],[w16,w5,w4,w0,w2,w1,w19],[w16,w5,w4,w0,w2,w1,w17],[w16,w5,w4,w0,w2,w19],[w16,w5,w4,w0,w2,w17],[w16,w5,w4,w9,w2,w1],[w16,w5,w38,w0,w2,w1],[w16,w101,w4,w0,w2,w1],[w16,w4,w44,w0,w2,w1],[w16,w4,w0,w2,w37,w1],[w21,w5,w4,w0,w2,w1],[w86,w5,w4,w0,w2,w52,w1],[w86,w5,w4,w0,w2,w1],[0x30003000300030,w24,w5,w4,w0,w2,w1],[w70,w4,w0,w2,w1,w19],[w87,w4,w0,w2,w1],[0xf0000000f00000,w24,w5,w4,w0,w2,w1],[w24,w82,w5,w4,w0,w2,w1],[w24,w50,w4,w0,w2,w1],[w24,w59,w5,w4,w0,w2,w1],[w24,w71,w5,w4,w0,w2,w1],[w24,w5,w4,w166,w0,w2,w1],[w24,w5,w4,w83,w0,w2,w1],[w24,w5,w4,w0,w9,w2,w1],[w24,w5,w4,w0,w2,w137,w1],[w24,w5,w4,w0,w2,w1,w63],[w24,w5,w4,w0,w2,w1,w32],[w24,w5,w4,w0,w2,w1,w19],[w24,w5,w4,w0,w52,w1],[w24,w5,w4,w0,w1,w17],[w24,w4,w44,w0,w2,w1],[0xfc00fc00fc00fc,w5,w4,w0,w2,w1],[w93,w5,w4,w0,w2,w1],[w93,w5,w4,w0,w2,w1,w19],[w82,w4,w0,w2,w37,w1],[w84,w5,w4,w0,w2,w1],[w84,w5,w4,w0,w2,w1,w17],[w50,w4,w0,w2,w52,w1],[w50,w4,w0,w2,w1,w19],[w50,w4,w0,w2,w1,w17],[w59,w5,w4,w0,w2,w52,w1],[w59,w5,w4,w0,w2,w1,w19],[w59,w5,w4,w0,w2,w1,w17],[w59,w5,w4,w2,w1,w19],[w59,w44,w0,w2,w1],[0x3322332233223322,w4,w0,w2,w1],[0x3330333033303330,w5,w4,w0,w2,w52,w1],[w71,w5,w4,w0,w2,w52,w1],[w71,w44,w0,w2,w1],[0x3333303033333030,w5,w4,w0,w2,w1,w19],[0x3333330033333300,w5,w4,w0,w2,w1,w17],[w5,w138,w4,w0,w2,w1],[w5,w4,0xf000f0f0f000f0f0,w0,w2,w1],[w5,w4,w83,w0,w2,w52,w1],[w5,w4,w83,w0,w2,w19],[w5,w4,w83,w0,w2,w17],[w5,w4,w62,w0,w2,w1],[w5,w4,w62,w0,w2,w1,w17],[w5,w4,w0,0xf0fff0f0f0fff0f0,w2,w1],[w5,w4,w0,0xf3f3f0f0f3f3f0f0,w2,w1],[w5,w4,w0,w9,w2,w1,w17],[w5,w4,w0,w2,w53,w1],[w5,w4,w0,w2,w90,w1],[w5,w4,w0,w2,w165,w1],[w5,w4,w0,w2,0xff33ff00ff33ff00,w1],[w5,w4,w0,w2,w124,w1,w19],[w5,w4,w0,w2,0xfff00000fff00000,w52,w1],[w5,w4,w0,w2,w167,w1],[w5,w4,w0,w2,w52,w1,w32],[w5,w4,w0,w2,w1,w63],[w5,w4,w0,w2,w1,w168],[w5,w4,w0,w2,w1,w19],[w5,w4,w0,w2,w1,w19,w17],[w5,w4,w0,w2,w1,w17,0xffffffccffffffcc],[w5,w4,w0,w2,w1,w17,w105],[w5,w4,w0,w2,w1,w105],[w5,w4,w0,w90,w1],[w5,w4,w0,w124,w1,w17],[w5,w4,w9,w2,w1,w19],[w5,w38,w0,w2,w1],[w5,0xcfcfcccccfcfcccc,w0,w2,w1],[w4,0xcceecceecceeccee,w0,w2,w1],[w4,w44,w0,w2,w52,w1],[w4,w44,w0,w2,w1,w19],[w4,w44,w0,w2,w1,w17],[w4,w83,w0,w2,w37,w1],[w4,w0,w2,w125,w1],[w4,w0,w2,w37,w1,w19],[w4,w0,w37,w1,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 164) (nx := s19_x_5) (decHints s19_P 1710 [0xb00fcc9d065f44b5,0x5f9b5071c20f80fb,0x110f4bc2ce1f1b37,0x4d0e15d04421f0e,0xab8c0b2c71c1bdb0,0xc0b0bc3f0d7f4577,0x13c0c0f44b0ebdb9,0xf30e4554f0f4088,0x44c1e744337d0e89,0x44c4d0fd0f4b4b66,0x3e1f3d3f9b502e74,0x1f04a0f02db0f0cc,0x77007022552e06,0xf225e03d4285f0ed,0xa11f14200e2f1f71,0xc5ab95f52e05e60e,0xd667c1e602f0e67,0xc06b603c08811e06,0xc000ed0f6b2e00,0xf6b6b666b6b02e6b,0xb0e4b08d0e0d0fd0,0x4a5fcb50f0e831fc,0xf6646d6cbbb5f6c4,0x1f446d4d0fd0f4c5,0xfdd50f0ea12fdd44,0x20fd5f30010c0fa5,0xfd0e07d22f0e0fd3,0xb1e6001081051f00,0x5fe5f26b008811e6,0xf44b71c7d5ff5fb,0xf6b6631133881026,0xe4b221b306f5c232,0xe72e0110c0f00e42,0x2770220e07700221,0xc3f016f452e0e3f4,0x1f9d042f770e0b,0x27c22e0fd52f6d20,0x1f62f70f0e20c24c,0x60f5003051ff3f04,0x740f0d81f0e720e7,0xf7732f8d72f7791f,0xf6b0030f22d1fb0,0xed0f0e6b222e00ed,0xf0e182f8072f1e00,0xc80ff5ffc2e08831,0xb90f92f66e3f52ff,0x61ff3f03d52f06b6,0x4aa12f0e182fa0e4,0xd4b6622500fe5f54,0x6a0f62f42246b6b1,0x6e7f604f2e60e02e,0x60e0662258c26f56,0xf3081f0220e6ac2e,0xb1e7443322f0e192,0xb6b22f7f4b14f2e4,0x2f70e42244b4b666,0x53e05e82e17791f4,0xe0100e82e15dc08f,0xf0318f5c2024f221,0x4434f0e136f422a2,0xe1b0e054f0e144f0,0xf0e774f64f220e71,0x26631b2f337722a2,0x44131384f84f1e42,0x53e34c41e0b0e44c,0xe3a4f8e394f2e38e,0xe566acb4f63c2f1,0x2f9b50b0c4fa1f77,0xe1e2f01e9b3ec3d,0x550ab46f03e0f2e3,0x12e3f2f33e0f0e3,0x13f28f0303f5b2f,0x1333f523f056f01,0xa1f066f771b1be2f,0xec9b5bc00b33b1f5,0xf52e4f02cc4fd4f5,0xf22e5228b0110076,0xf0551e2ba2f0e2e0,0xfc1f00ec200d4fe4,0xf2243fb0fb1f33f2,0x86f0223e51e35553,0x333f303f39b9b08c,0x5c1f5220e5c2f553,0x10dc38f0111e35e1,0x363f22130e13882e,0xb22500331104114,0x220b0b73f96f770b,0xf2250bf4f70f83f,0x6f8b1e23320e1227,0x248f22110e21e8ba,0x22111e23e40e2664,0xb0e01e20020e1224,0xb20e8b2b6f2024e8,0x1b0058f4501f0e28,0x22eb230f53fc6f1e,0xf1e3e0f3e31e5c33,0x6d6f22074f93f0e0,0x73f593f50e67cae,0xf3be633e6f30e67c,0xb6fab93ff6f0d0f2,0x2e2030e2351e0500,0xf105f1007f2b2b0c,0xead8d0132b2b668,0x84fadad66adad0e0,0xe10c00adad1e084f,0x234e694f01fe6335,0x7e37e18ea7e6203f,0x2200e207e61e31e6,0xe117f8e10115f78f,0x3f15f34e6a4f6e63,0x2b60e3001e28e033,0x8817f2e82e10132b,0x513f88f51e03e81,0x4198f444e010012e,0x770e02e75e0773e,0xf20244200221b71e,0x83f0e2b3fb3f85,0xe072e01b1b25f1b4,0x7f0022b1f1b8b050,0x10101b1b1414f6f2,0x37f1b1b03e1b77db,0xf43f8b8b00547f9d,0x5e044e200db57fd1,0x25e0b220e00b0b,0xe0235f25006e84e1,0x4f063f572f1332b1,0x7795f26f1dc1a8f2,0x101aa467f41b8f14,0xc3f1c71b1b77e1f7,0xe4a6f8b440077277,0xec28b5e01e41c8f3,0x1e37e071f020e0b2,0xf05f012e3b2f37e1,0xd8f23f3be82e1077,0x2310ad665e0213f2,0xb1b87f1b40022712,0x1b1ba1f1b3e01e41,0x46f86f011016e077,0x6f76f1410ecd0b0b,0xb00e0bcc66f10105,0x3c0ae80e12c73e0,0x1197f505f5007f1e,0xb1e24e02e20b0b00,0xf4f5237f45f201e0,0xa7f3301332b77277,0xb293f277f4f257f,0x2720b3e212201e2,0x8b9e04e4e8f3e43e,0xe2b2e0f1f1e02ec2,0xb1e00e31e2b33661,0xe00e2b0032f02b32,0x222e00e84f0ead52,0xfe8be121e01e20,0xfe3f0fcd3f06ffc,0xfe8be10fc16f00c,0x31e17e02d2f2f8f0,0xe69e56e14e32e11e,0x15f3123e3225c5c5,0x264f20251e25e533,0x4f0e62e02e60e066,0x62096f2251e25e6b,0x6e52e64e0332e606,0xe528c227f81f0c1f,0xb477466131451e00,0xe21e09f1e1b87f1,0x6fe34425f41b2e4,0x6f32e602fd6f61ea,0x22366adad1ea0e3e,0xe0b45f441e240e21,0x3f0e2b32b3273e22,0xb32b34332b3360ea,0x42f45f25f41ea3f2,0x4c6f9ca7f47f491f,0xe58ea3f]) s19_cfg (s19_l_5) s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
set_option maxHeartbeats 0 in
theorem s19_n_6 : 108 = s19_d_6.length := by decide +kernel
def s19_d_7 : List (List Nat) := [[w16,w5,w4,w0,w2,w1],[w70,w4,w0,w2,w1],[w24,w5,w4,w0,w2,w1],[w100,w5,w4,w0,w2,w1],[w82,w5,w4,w0,w2,w1],[w50,w4,w0,w2,w1],[w59,w5,w4,w0,w2,w1],[w71,w5,w4,w0,w2,w1],[w5,w4,w83,w0,w2,w1],[w5,w4,w0,w9,w2,w1],[w5,w4,w0,w2,w124,w1],[w5,w4,w0,w2,w52,w1],[w5,w4,w0,w2,w1,w32],[w5,w4,w0,w2,w1,w19],[w5,w4,w0,w2,w1,w17],[w4,w44,w0,w2,w1],[w4,w0,w2,w37,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 108) (nx := s19_x_6) (decHints s19_P 726 [0x44b4b5b4b70f4b44,0x4f1a0f8c007b410f,0x70e03b000f0120fe,0xac1d77bbeb94fdc7,0x44b401c42d4b0b1f,0xc01e474d43d4b44b,0x707d080f5d061f9,0xc0ac1d007db4c71e,0xf88bc07b0ff0f002,0x383831e495e7b8d3,0x9444d0d41e94382e,0xf339b9b1e59b9b0e,0xc93c92e317c131,0xf5309dbbab03fd1f,0xe59b59b550f9bf1,0x6d351f359b59b1e9,0x93c93341f371f2e3,0x960f998ddbccfd0e,0x4f0e067f5e08e40e,0x1e93e43e01e9007,0x93e0bc1e01e900fe,0x5f2e07b2e45b2e49,0x4f1e0b1f003b2e07,0xf3e46e0991e0b2fa,0xe028d28b9e04e4c0,0x7f3e7b0e5b2e02c2,0x50f12f39e3b4e7b9,0xe10382f001c62f03,0xf0e150e1b4f10e3a,0x9e114f0e1000e133,0xb111e3b110e3b9e8,0x2f04f036d22f33b3,0xbe10381f0080f5d0,0x1c4f0e1a2f0e113f,0xe89e192f0e12e30e,0x41f91f36e0111e07,0xfe07e463f8e4ee03,0x50e0f2f0e090f01,0x54f01bfd34f1b0e,0x5e804fe10e044f4e,0xe3111e3b6e11e3b,0x261f9ca1f20251f2,0xf0e100e132f0e133,0x4e8be103c2f01101,0xe11e3b4e17b0e15b,0x53f031e14e31ae30,0x10e30e923f92e07d,0xe212f5cd2f230331,0x555c5c555c5c3e92,0x23e322f22325c25c,0x391f3e2f3142f331,0x924c234f2e93c0e9,0x30fec20e0f1e93c9,0x4e11e0ce8be102ed,0xe14e0371fe2f35e0,0xf4c1f22e01e15e01,0xe420d473f242e262,0x4f2a1f201244123,0x123e00b053f002f,0x54f02cc20b124f0,0xb0b00b43f3e0ac1d,0xf1d72f65f52ec20,0x454082f435f50ac9,0x3e41e983f9a3f0e5,0x9081f0c2f0554455,0x1f0e0300330e923f,0x960f1e9177f001e,0x64f0b0ff0f43f44f,0xf3fbb21fecd4f36f,0xe7b0e51e02e9052f,0xb92f6e3b14f2e3b0,0x1fd2f54e5b11f5e5,0x30535f002dc1f05f,0x313c5f1e5b2e3131,0x3d73f63f1e5b1e91,0xe983f997b7b5bc0f,0x1e5b0]) s19_cfg (s19_l_6) s19_n_6 rfl (by decide +kernel)
def s19_x_7 := toC16 s19_d_7
theorem s19_n_7 : 17 = s19_d_7.length := rfl
def s19_d_8 : List (List Nat) := [[w5,w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := levelStep_fast (nl := 17) (nx := s19_x_7) (decHints s19_P 44 [0x5b7b3b4d7b9c5b3b,0x7b9ab7bdc5b95b7b,0x3bdb3b1c3b5b7b5b,0xf9bc3b10f3b93b5d,0x920feb00f2c9bb80,0x21f98c]) s19_cfg (s19_l_7) s19_n_7 rfl (by decide +kernel)
def s19_x_8 := toC16 s19_d_8
theorem s19_n_8 : 1 = s19_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 9 := lowSearch s19_B s19_l_8 (by decide +kernel)

def s20_T : Nat := 4051049678932293688
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s20_s_0
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5],[0,1,2,6,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x1e0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 18390729698632597304
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s21_B s7_B s7_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,8,9,10,11,12,13,14,15],[0,1,2,6,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x7e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 1 = s21_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 3527498233489404148
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,4,5,6,7,12,13],[0,1,3,8,9,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 17315478880572469324
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s23_s_0
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,6,12,13,14,15],[0,1,4,5,7,8,9,10,11])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x5e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 1 = s23_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 3459028723834089548
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s24_B s9_B s9_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s24_s_0
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,6,12,13,14,15,28,29],[0,1,4,5,7,8,9,10,11,16,17,18,19,20,21,22,23,24,25,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 (Nat.pow 2 23 - 1) 9 23 (Nat.pow 2 23) (mkRep 23 9) (Nat.pow 2 207 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_6 : List (List Nat) := [[w5,w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x20fe0]) s24_cfg (LevelN_nil true s24_T 5) rfl rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 1 = s24_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 1302123111085380114
def s25_R : List Nat := [0,1,2]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s25_s_0
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,4],[0,2,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x1e0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 1 = s25_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 8680820740569200760
def s26_R : List Nat := [0,1,2]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s26_B s6_B s6_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s26_s_0
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,5,6],[0,1,2,7])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x2e0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 3978990985365960504
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s27_s_0
  · exact s27_s_1
  · exact s27_s_2
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,4,5,8,9,10,12,13],[0,1,2,6,7,11,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2]]
def s27_d_5 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 10 [0x3e15e01e23e13e0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 1 = s27_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 15770157678700714714
def s28_R : List Nat := [0,1,2]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s28_s_0
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,6,7],[0,2,5])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x1e0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 1 = s28_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 14774846973815737610
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,3,[1,2,3],true) := mkSlice (w := 1) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s29_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,3,[1,2,3],true),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s29_s_0
  · exact s29_s_1
  · exact s29_s_2
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(2,[(2,2,1)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,8,10,11,14,15],[0,2,4,5,6,7,9,12,13])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 4 4 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,5,4,2,3,6]]
def s29_d_3 : List (List Nat) := [[w5,w4,w39,w2],[w5,0xcceecceecceeccee,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 2 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w70,w5,w4,w0,w2],[0x3300330033003300,w5,w0,w2],[w6,w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 2) (nx := s29_x_3) (decHints s29_P 7 [0x13550e02]) s29_cfg (s29_l_3) s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 3 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 3) (nx := s29_x_4) (decHints s29_P 13 [0xe126e043463e11e0,0x1]) s29_cfg (s29_l_4) s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 1 = s29_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 14978708069014245280
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,21,23),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s30_B s20_B s20_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(47851476196393130,4,[1,2,4],false),(225176545447116,4,[0,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s30_s_0
  · exact s30_s_1
  · exact s30_s_2
  · exact s30_s_3
  · exact s30_s_4
  · exact s30_s_5
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(3,[]),(3,[(2,0,2)]),(3,[(2,3,1)]),(0,[]),(3,[(1,2,3)]),(1,[(1,2,3)]),(0,[(2,3,0)]),(1,[(2,0,2)]),(1,[]),(2,[]),(3,[(2,3,1),(2,0,2)]),(0,[(1,2,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[5,7,8,9,10,11,16,17,18,19,20,22,23,24,25,26,27,30,31],[0,1,2,3,4,6,12,13,14,15,21,28,29])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := s30_t.mts.map (Nat.pow 2)
def s30_QM : List Nat := s30_t.xts.map (Nat.pow 2)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 14 14 (Nat.pow 2 13 - 1) 19 13 (Nat.pow 2 13) (mkRep 13 19) (Nat.pow 2 247 - 1) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,8,3,14,4,6,5,2,12,9,7,11,13,10,15],[16]]
def s30_d_5 : List (List Nat) := [[w70,w71,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 8 [0xaa992299]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 1 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w70,w4,w0,w2,w1],[w71,w5,w0,w2,w1],[w5,w4,w0,w2,w1,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 1) (nx := s30_x_5) (decHints s30_P 54 [0x46ea3e34e02e32e0,0xe54e156e1b1e05e3,0x661e15e52e241e23,0xb113e0b663e00e2b,0x1e10e05e6112e0]) s30_cfg (s30_l_5) s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 3 = s30_d_6.length := rfl
def s30_d_7 : List (List Nat) := [[w5,w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 3) (nx := s30_x_6) (decHints s30_P 20 [0x3e82e741e72e82e7,0x105b05e84b6e3b]) s30_cfg (s30_l_6) s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 1 = s30_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def s31_T : Nat := 9548902814626120836
def s31_R : List Nat := [0,1,2]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (14757395258967641292,3,[0,2],true) := mkSlice (w := 2) s31_B s6_B s6_L (by decide +kernel)
def s31_Z : List SliceD := [(14757395258967641292,3,[0,2],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s31_s_0
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,7],[0,1,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_3 : List (List Nat) := [[w5,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x1e0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 1 = s31_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 17939236946756040948
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (14757395258967641292,4,[0,2,3],true) := mkSlice (w := 2) s32_B s25_B s25_L (by decide +kernel)
def s32_Z : List SliceD := [(14757395258967641292,4,[0,2,3],true)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s32_s_0
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,4,5,6,7,11,12,13,14,15],[0,1,3,8,9,10])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := s32_t.mts.map (Nat.pow 2)
def s32_QM : List Nat := s32_t.xts.map (Nat.pow 2)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x7e0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 1 = s32_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 17330115579364831308
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s33_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (14757395258967641292,6,[0,2,3,4],true) := mkSlice (w := 2) s33_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s33_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (93823560602965,3,[1,2,3],false) := mkSlice (w := 0) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (57421771435671756,4,[0,2,4],true) := mkSlice (w := 2) s33_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s33_B s31_B s31_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(14757395258967641292,6,[0,2,3,4],true),(281470681808895,5,[0,1,2,3],false),(93823560602965,3,[1,2,3],false),(57421771435671756,4,[0,2,4],true),(67555025218437360,4,[0,1,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s33_s_0
  · exact s33_s_1
  · exact s33_s_2
  · exact s33_s_3
  · exact s33_s_4
  · exact s33_s_5
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(4,[]),(2,[]),(1,[]),(0,[]),(0,[(1,2,3)]),(1,[(0,0,1)]),(3,[]),(1,[(2,1,3)]),(0,[(2,0,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,6,12,13,14,15,23,28,29,30,31],[0,1,4,5,7,8,9,10,11,16,17,18,19,20,21,22,24,25,26,27])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := s33_t.mts.map (Nat.pow 2)
def s33_QM : List Nat := s33_t.xts.map (Nat.pow 2)
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 10 10 (Nat.pow 2 20 - 1) 12 20 (Nat.pow 2 20) (mkRep 20 12) (Nat.pow 2 240 - 1) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,1,2,4,7,8,3,6,5,9,14,11,12,10,15,16],[13]]
def s33_d_6 : List (List Nat) := [[w16,w5,w4,w0,w2,w1],[w70,w4,w0,w2,w1],[0xcc00cc00cc00cc,w5,w0,w2,w1],[w100,w5,w4,w0,w2],[0xa0a0a0a0a0a0a0a0,w4,w0,w2,w1],[w5,w4,w0,w2,w1,w17],[w5,w4,w0,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 86 [0xe0553e0221e54334,0x4334e03e12e02553,0x1fe17e002fe11e,0x13e216e2de01e99e,0x3e00e33e708fe04e,0xe011de03e77e01e4,0xe102e2ae08e15e81,0x25e002fe11e89e03]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 7 = s33_d_6.length := rfl
def s33_d_7 : List (List Nat) := [[w5,w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 7) (nx := s33_x_6) (decHints s33_P 26 [0x5e62e30b5e3a33e6,0x3b002b021e04e61b,0x5b204b]) s33_cfg (s33_l_6) s33_n_6 rfl (by decide +kernel)
def s33_x_7 := toC16 s33_d_7
theorem s33_n_7 : 1 = s33_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 600113807357118548
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (14757395258967641292,4,[0,2,3],true) := mkSlice (w := 2) s34_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s34_B s31_B s31_L (by decide +kernel)
def s34_Z : List SliceD := [(14757395258967641292,4,[0,2,3],true),(1085102592571150095,4,[0,1,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s34_s_0
  · exact s34_s_1
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,4,6,11],[0,1,3,5,7,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := s34_t.mts.map (Nat.pow 2)
def s34_QM : List Nat := s34_t.xts.map (Nat.pow 2)
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 2 2 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,1,3,4,5,2,6]]
def s34_d_3 : List (List Nat) := [[0x88cc88cc88cc88cc,w5,w0,w2],[w6,w4,w0,w37],[w5,0xcc44cc44cc44cc44,w0,w2],[w5,w4,0xf0faf0faf0faf0fa,w2],[w5,w4,0xf5f0f5f0f5f0f5f0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 5 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w70,w5,w4,w0,w2],[0x5500550055005500,w5,w4,w0,w2],[w6,w5,w4,w0,w2],[w5,w4,w0,w2,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 5) (nx := s34_x_3) (decHints s34_P 10 [0x2206510431]) s34_cfg (s34_l_3) s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 4 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w5,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 4) (nx := s34_x_4) (decHints s34_P 14 [0x1e13e025431e01e1,0x1e0]) s34_cfg (s34_l_4) s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 1 = s34_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 1083396446877187924
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s35_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (14757395258967641292,6,[0,2,3,4],true) := mkSlice (w := 2) s35_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s35_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s35_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (9838263505978427528,3,[2,3,4],false) := mkSlice (w := 3) s35_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (868082074056920076,4,[0,3,4],true) := mkSlice (w := 2) s35_B s25_B s25_L (by decide +kernel)
def s35_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(12297829382473034410,4,[1,2,3,4],false),(14757395258967641292,6,[0,2,3,4],true),(1085102592571150095,5,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(1229782938247303441,3,[2,3,4],false),(9838263505978427528,3,[2,3,4],false),(868082074056920076,4,[0,3,4],true)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  simp only [s35_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s35_s_0
  · exact s35_s_1
  · exact s35_s_2
  · exact s35_s_3
  · exact s35_s_4
  · exact s35_s_5
  · exact s35_s_6
  · exact s35_s_7
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(5,[]),(3,[]),(0,[]),(1,[]),(6,[]),(2,[]),(4,[]),(4,[(2,1,2)]),(4,[(2,3,2)]),(4,[(2,0,3)]),(4,[(0,0,3)]),(4,[(1,0,2)]),(4,[(1,2,3)]),(4,[(2,3,0)]),(4,[(1,0,3)]),(4,[(2,0,2)]),(2,[(1,0,3)]),(4,[(2,0,3),(1,2,4)]),(4,[(2,0,3),(2,1,4)]),(2,[(2,3,1)]),(2,[(2,0,3),(1,1,4)]),(2,[(2,0,3)]),(2,[(0,0,3)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,4,6,8,9,10,11,12,13,14,15,19,24,25,26,27],[0,1,3,5,7,16,17,18,20,21,22,23,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := s35_t.mts.map (Nat.pow 2)
def s35_QM : List Nat := s35_t.xts.map (Nat.pow 2)
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 24 24 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[1,2,0,3,4,5,24,31,25,12,6,7,10,27,8,29],[28,9,30,14,11,15,13,19,21,18,16,34,26,32,35,36],[42,22,41,37,20,33,38,40,23,39,17]]
def s35_d_4 : List (List Nat) := [[0x5555aaaa5555aaaa,w4,w0,w2,w1],[w5,w0,0xfcfcf4f4fcfcf4f4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 2 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w12,w171,w4,w0,w2,w1],[w12,w4,w0,w172,w2,w1],[0xfafa0000fafa,w5,w4,w0,w2,w1],[0xa0a0a0a0a0a0a0a,w4,w0,w2,w1,w109],[w15,w171,w5,w0,w2,w1],[w15,w5,w0,w2,w1,w109],[w82,w5,w4,w172,w2,w1],[w82,w5,w4,w2,w1,w19],[0xf0f0a0a0f0f0a0a,w5,w4,w0,w2,w1],[0x8888cccc8888cccc,w5,w0,w2,w1],[0xaaaa0000aaaa0000,w4,w0,w2,w1,w109],[w5,0xcccc4444cccc4444,w0,w2,w1],[w5,w4,w0,0xf0f0fafaf0f0fafa,w2,w1],[w5,w4,w0,0xf5f50000f5f50000,w2,w1],[w5,w4,w0,0xf5f5f0f0f5f5f0f0,w2,w1],[w5,w4,w0,0xfafa0000fafa0000,w2,w1],[w5,w4,w0,0xfafaf0f0fafaf0f0,w2,w1],[w5,w4,w0,w2,w1,0xffff0a0affff0a0a],[w5,w4,0xf0f0fafaf0f0fafa,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 2) (nx := s35_x_4) (decHints s35_P 44 [0x4050551302002106,0xdbcbcb08cbcb6040,0xbebeb44020233020,0xebeb0d]) s35_cfg (s35_l_4) s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 19 = s35_d_5.length := rfl
def s35_d_6 : List (List Nat) := [[w12,w5,w4,w0,w2,w1],[0xa0a0a0a0a0a0a0a,w5,w4,w0,w2,w1],[w15,w5,w0,w2,w1],[w82,w5,w4,w0,w2,w1],[w171,w5,w4,w0,w2,w1],[0xaaaa0000aaaa0000,w5,w4,w0,w2,w1],[w5,w4,w0,w172,w2,w1],[w5,w4,w0,w2,w1,w109],[w5,w4,w0,w2,w1,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 19) (nx := s35_x_5) (decHints s35_P 199 [0x5c4c003c00222e0,0xb1b0800441e1b110,0x94e01b1b06c60e31,0xb10e38c37c30efb9,0xb3b8e200e232bfbf,0xe15b04b03e3b5e23,0xb270e2004431e3b5,0xe9c6b6b17b111e6,0x222e511710e6b0e2,0xb331e8b15bc5ac55,0x4e08b55b560e48b8,0xc39b9b441e9b10cc,0x92e4119b9b0dc330,0xec1e97b13394e284,0x30c3ab52b0e541c4,0xc4411efcab54b1e5,0x24343bbbb331eab2,0x111ebb7274e2bb0e]) s35_cfg (s35_l_5) s35_n_5 rfl (by decide +kernel)
def s35_x_6 := toC16 s35_d_6
theorem s35_n_6 : 9 = s35_d_6.length := rfl
def s35_d_7 : List (List Nat) := [[w5,w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 9) (nx := s35_x_6) (decHints s35_P 29 [0x674b3e0b187b11ea,0xea0b0b2ea1c1ea5b,0x1e0b2b12c11e0b1]) s35_cfg (s35_l_6) s35_n_6 rfl (by decide +kernel)
def s35_x_7 := toC16 s35_d_7
theorem s35_n_7 : 1 = s35_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 8 := lowSearch s35_B s35_l_7 (by decide +kernel)

def s36_T : Nat := 18374779925258327292
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s36_B s18_B s18_L (by decide +kernel)
def s36_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  simp only [s36_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s36_s_0
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[2,3,4,5,6,7,10,12,14,24,25,26,27,28,29,30,31],[0,1,8,9,11,13,15,16,17,18,19,20,21,22,23])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := s36_t.mts.map (Nat.pow 2)
def s36_QM : List Nat := s36_t.xts.map (Nat.pow 2)
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_5 : List (List Nat) := [[w5,w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0xae0]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 1 = s36_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def stop_T : Nat := 1080872710940153084
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,3,11),(4,2,18),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,6,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,9,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,2,3,4,5],true) := mkSlice (w := 2) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1085102592571150095,8,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4294967295,6,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (1229782938247303441,5,[2,3,4,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (2459565876494606882,6,[2,3,4,5],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (9838263505978427528,6,[2,3,4,5],true) := mkSlice (w := 3) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (723401728380766730,6,[1,3,4,5],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (187647121205930,6,[1,2,3,5],false) := mkSlice (w := 1) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (868082074056920076,6,[0,3,4,5],true) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (13889313184910721216,5,[0,3,4,5],true) := mkSlice (w := 6) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3674993371882992384,4,[0,2,4,5],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14699973487531969536,6,[0,2,4,5],true) := mkSlice (w := 10) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (280375465148160,6,[0,1,2,5],false) := mkSlice (w := 8) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (289360691352306692,3,[3,4,5],true) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,4,5],true) := mkSlice (w := 5) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (9259542123273814144,4,[3,4,5],true) := mkSlice (w := 7) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (9799982325021313024,3,[2,4,5],false) := mkSlice (w := 11) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (150117696964744,4,[2,3,5],true) := mkSlice (w := 3) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (286331153,3,[2,3,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (11038065953290,4,[1,3,5],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (84215045,3,[1,3,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (13245679143948,4,[0,3,5],true) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (808464432,4,[0,3,4],true) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (202116108,4,[0,3,4],true) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3233857728,4,[0,3,4],true) := mkSlice (w := 6) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (224300372118528,4,[0,2,5],true) := mkSlice (w := 10) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (16492674420480,4,[0,1,5],false) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4,5],false),(12297829382473034410,9,[1,2,3,4,5],false),(3689348814741910323,7,[0,2,3,4,5],false),(14757395258967641292,8,[0,2,3,4,5],true),(1085102592571150095,8,[0,1,3,4,5],false),(18374966859414961920,8,[0,1,2,4,5],false),(4294967295,6,[0,1,2,3,4],false),(1229782938247303441,5,[2,3,4,5],false),(2459565876494606882,6,[2,3,4,5],false),(9838263505978427528,6,[2,3,4,5],true),(723401728380766730,6,[1,3,4,5],false),(187647121205930,6,[1,2,3,5],false),(868082074056920076,6,[0,3,4,5],true),(13889313184910721216,5,[0,3,4,5],true),(3674993371882992384,4,[0,2,4,5],false),(14699973487531969536,6,[0,2,4,5],true),(252645135,5,[0,1,3,4],false),(280375465148160,6,[0,1,2,5],false),(289360691352306692,3,[3,4,5],true),(2314885530818453536,4,[3,4,5],true),(9259542123273814144,4,[3,4,5],true),(9799982325021313024,3,[2,4,5],false),(150117696964744,4,[2,3,5],true),(286331153,3,[2,3,4],false),(11038065953290,4,[1,3,5],false),(84215045,3,[1,3,4],false),(13245679143948,4,[0,3,5],true),(808464432,4,[0,3,4],true),(202116108,4,[0,3,4],true),(3233857728,4,[0,3,4],true),(224300372118528,4,[0,2,5],true),(16492674420480,4,[0,1,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
  · exact stop_s_28
  · exact stop_s_29
  · exact stop_s_30
  · exact stop_s_31
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(31,[]),(19,[]),(30,[]),(28,[]),(17,[]),(7,[]),(29,[]),(26,[]),(27,[]),(25,[]),(24,[]),(21,[]),(11,[]),(26,[(0,0,1)]),(27,[(0,0,1)]),(15,[]),(30,[(2,2,1)]),(22,[]),(2,[]),(7,[(0,1,2)]),(17,[(2,3,0)]),(23,[]),(29,[(0,0,1)]),(17,[(1,0,3)]),(4,[(1,3,4)]),(17,[(2,0,3)]),(12,[]),(17,[(0,0,3)]),(18,[]),(4,[]),(4,[(2,2,4)]),(3,[(1,3,4)]),(27,[(2,0,2)]),(4,[(0,0,2)]),(3,[(0,0,2)]),(3,[]),(12,[(0,0,1)]),(5,[(1,2,4)]),(3,[(2,0,3)]),(4,[(2,1,3)]),(5,[(2,4,2)]),(4,[(2,0,3)]),(5,[]),(5,[(1,1,2),(2,4,2)]),(17,[(2,0,3),(1,2,4)]),(17,[(2,0,3),(2,1,4)]),(1,[(2,0,3)]),(8,[(1,1,2)]),(1,[(1,3,4),(0,2,5)]),(3,[(2,4,1)]),(1,[(2,0,1)]),(2,[(2,2,3)]),(3,[(2,4,1),(2,0,3)]),(1,[(2,0,1),(1,3,4)]),(3,[(0,0,2),(2,4,1)]),(28,[(2,0,2)]),(1,[(2,2,4)]),(1,[(2,4,3),(2,2,5)]),(8,[(1,2,3)]),(1,[(2,0,1),(2,2,4)]),(5,[(2,1,4),(1,2,5)]),(1,[(2,4,3)]),(1,[(1,3,4)]),(5,[(2,1,2)]),(1,[(1,3,4),(2,2,4)]),(8,[(0,1,2)]),(2,[(0,2,3)]),(10,[]),(1,[(2,2,4),(2,4,3)]),(1,[(1,3,4),(0,2,4)]),(8,[(2,1,3)]),(1,[(1,3,4),(2,2,5)]),(1,[(2,2,4),(1,3,5)]),(8,[(2,1,2)]),(1,[(0,2,4)]),(1,[(0,2,4),(1,3,5)]),(3,[(2,4,1),(2,2,5)]),(1,[(1,0,3),(1,1,4)]),(1,[(2,0,3),(1,1,5)]),(1,[]),(1,[(0,0,4)]),(1,[(2,0,4)]),(4,[(2,4,3)]),(1,[(1,0,3)]),(1,[(1,0,1),(1,3,4)]),(1,[(2,2,3)]),(1,[(1,1,4)]),(1,[(1,1,3)]),(1,[(1,0,1),(2,2,4),(1,1,6)]),(1,[(1,0,1),(2,2,4)]),(1,[(2,4,1),(1,3,5)]),(11,[(2,3,2),(2,0,4)]),(1,[(2,4,1)]),(1,[(1,0,3),(2,2,4)]),(1,[(0,0,4),(1,3,5)]),(1,[(2,0,3),(2,2,4)]),(1,[(2,4,1),(2,2,5)]),(1,[(1,2,3)]),(1,[(0,2,3)]),(1,[(1,0,1)]),(1,[(1,1,3),(1,3,4)]),(1,[(2,2,3),(2,0,1)]),(1,[(1,0,3),(2,4,1)]),(1,[(2,4,1),(1,0,1),(2,6,3)]),(1,[(1,0,1),(0,2,4)]),(1,[(2,0,4),(1,3,5)]),(1,[(2,0,1),(1,3,5)]),(5,[(1,0,4)]),(1,[(0,0,2)]),(1,[(1,0,1),(2,4,3)]),(1,[(2,2,3),(1,3,4)]),(11,[(2,2,3)]),(1,[(1,0,1),(2,5,3)]),(1,[(1,0,1),(2,2,1),(2,2,4)]),(12,[(2,0,2),(2,1,4)]),(1,[(2,2,1)]),(1,[(2,4,3),(1,3,4)]),(1,[(1,0,3),(0,2,4)]),(1,[(1,0,1),(2,4,1)]),(1,[(1,0,3),(2,5,1)]),(1,[(1,0,1),(2,2,3)]),(1,[(2,2,1),(2,2,4)]),(28,[(0,0,1)]),(1,[(1,0,1),(2,4,1),(2,2,6)]),(1,[(0,2,4),(2,2,4)]),(1,[(2,2,4),(1,1,5)]),(1,[(2,4,2),(1,3,5),(2,0,1)]),(1,[(2,0,1),(2,4,3)]),(1,[(1,1,4),(1,3,4)]),(1,[(1,1,4),(2,5,3)]),(1,[(1,1,3),(2,0,5)]),(1,[(2,0,4),(1,1,5)]),(11,[(2,3,2)]),(5,[(2,0,4),(1,2,5)]),(11,[(0,2,3)]),(13,[(2,0,2)]),(15,[(2,0,3)]),(1,[(2,0,1),(1,2,3)]),(0,[(2,3,2)]),(1,[(1,3,4),(0,0,4)]),(1,[(0,2,4),(2,0,1)]),(1,[(1,1,2),(0,2,4)]),(14,[]),(1,[(2,2,4),(1,3,4),(0,2,6)]),(17,[(2,3,0),(2,1,4)]),(17,[(0,0,3),(1,0,3)]),(1,[(1,3,4),(2,4,1)]),(1,[(1,1,4),(0,2,5)]),(1,[(1,0,3),(2,2,1)]),(1,[(1,0,1),(2,2,1)]),(1,[(2,0,4),(2,2,5)]),(1,[(0,0,4),(2,2,5)]),(5,[(2,4,0)]),(1,[(1,0,1),(2,4,3),(2,2,6)]),(1,[(1,0,1),(1,3,4),(0,2,6)]),(5,[(2,1,2),(1,0,4)]),(1,[(1,2,3),(2,5,4)]),(1,[(1,2,3),(0,4,5)]),(5,[(2,0,2),(1,4,5)]),(6,[(1,0,4),(0,3,5)]),(1,[(1,3,4),(2,5,1)]),(1,[(2,0,4),(1,3,4)]),(1,[(1,0,1),(0,2,3)]),(5,[(1,2,4),(2,4,2)]),(1,[(2,4,2),(1,1,5)]),(5,[(2,0,4)]),(1,[(1,2,4),(0,1,2)]),(5,[(1,0,2)]),(1,[(1,0,1),(1,3,4),(2,6,1)]),(1,[(1,0,1),(2,4,1),(1,3,4)]),(1,[(2,0,4),(1,1,5),(1,3,4)]),(1,[(1,0,1),(1,2,3)]),(17,[(2,3,0),(1,2,4)]),(1,[(2,2,4),(1,1,4)]),(5,[(0,0,4)]),(5,[(2,0,2)]),(1,[(1,0,1),(2,5,3),(2,2,4)]),(1,[(1,0,1),(2,5,3),(0,2,4)]),(5,[(2,4,0),(2,1,5)]),(5,[(2,0,4),(2,1,5)]),(5,[(0,0,4),(1,0,4)]),(5,[(2,0,2),(1,0,4)]),(5,[(2,1,0),(1,4,5)]),(1,[(2,2,1),(1,3,4)]),(1,[(1,1,3),(2,2,4)]),(1,[(2,2,3),(2,4,1)]),(1,[(2,2,3),(1,1,4)]),(1,[(1,1,2),(2,4,3),(2,2,6)]),(20,[(1,1,2)]),(1,[(1,0,1),(2,2,1),(1,3,4)]),(9,[(2,1,3)]),(1,[(2,2,3),(1,0,1),(2,6,3)]),(1,[(2,2,1),(1,0,1),(2,6,3)]),(1,[(1,3,4),(2,4,3),(2,2,6)]),(1,[(2,2,3),(1,2,3),(2,6,4)]),(7,[(2,2,1)]),(1,[(2,2,4),(0,0,4)]),(1,[(2,2,1),(2,4,5)]),(1,[(2,4,2)]),(1,[(2,2,3),(1,2,3)]),(1,[(2,4,1),(1,2,3)]),(1,[(1,1,4),(1,2,3)]),(5,[(2,4,0),(2,1,2)]),(1,[(2,0,1),(1,2,4)]),(5,[(2,4,0),(2,0,4)]),(1,[(1,2,3),(2,2,4)]),(1,[(0,2,4),(1,2,3)]),(1,[(1,2,3),(2,5,1)]),(1,[(2,2,1),(1,2,3)]),(5,[(2,0,2),(2,4,5)]),(1,[(1,3,4),(0,2,5),(2,2,4),(1,3,7)]),(11,[(0,2,3),(1,2,3)]),(1,[(1,0,1),(2,4,1),(1,2,3)]),(1,[(2,2,4),(1,1,5),(1,2,3)]),(13,[(1,0,2),(0,1,4)]),(1,[(1,0,3),(1,3,4)]),(1,[(2,2,4),(2,4,1)]),(1,[(2,2,1),(1,3,5)]),(5,[(0,1,4),(1,2,5)]),(1,[(2,2,0)]),(1,[(1,3,4),(1,1,4),(2,6,3)]),(1,[(1,0,3),(0,2,5)]),(5,[(1,0,2),(2,4,2)]),(1,[(1,2,3),(2,4,5)]),(1,[(1,2,3),(1,4,5)]),(11,[(2,3,2),(1,1,4)]),(1,[(1,3,4),(1,0,3),(0,2,6)]),(16,[(1,0,3),(0,2,4)]),(1,[(1,2,4),(1,3,4),(0,2,6)]),(1,[(1,2,4),(2,1,3),(2,2,6)]),(1,[(2,0,1),(1,2,3),(1,4,6)]),(8,[(2,3,1),(1,2,4)]),(1,[(2,2,4),(2,0,4)]),(1,[(1,3,4),(0,2,5),(2,0,1)]),(1,[(1,0,3),(2,5,1),(1,3,4)]),(1,[(2,0,1),(1,3,5),(1,3,4)]),(1,[(1,0,1),(2,4,1),(2,2,4)]),(1,[(2,0,4),(1,1,5),(2,2,4)]),(1,[(2,2,4),(0,0,4),(1,3,6)]),(1,[(2,2,4),(2,1,3)]),(1,[(2,2,4),(1,1,4),(0,2,6)]),(1,[(2,4,1),(1,3,5),(1,0,3)]),(1,[(1,1,3),(0,2,4)]),(1,[(2,2,1),(2,4,3)]),(3,[(1,0,3)]),(5,[(1,1,2),(0,0,4)]),(1,[(2,4,2),(0,2,4)]),(5,[(2,4,0),(1,2,5)]),(5,[(1,0,2),(2,0,4)]),(5,[(1,0,4),(2,5,2)]),(1,[(1,2,4),(2,2,4)]),(5,[(0,0,4),(1,2,5)]),(5,[(1,0,2),(2,5,4)]),(5,[(1,0,2),(0,4,5)]),(5,[(2,1,0),(2,4,5)]),(1,[(1,0,1),(2,2,1),(2,4,3)]),(1,[(2,0,1),(1,2,3),(2,4,6)]),(1,[(2,0,1),(1,2,3),(2,6,4)]),(1,[(1,2,3),(0,4,5),(2,0,1)]),(3,[(1,3,4),(1,0,3)]),(5,[(1,1,2),(2,0,4),(1,2,6)]),(1,[(1,0,1),(1,2,3),(2,6,4)]),(1,[(1,2,3),(0,4,5),(1,0,1)]),(15,[(2,0,3),(1,1,4)]),(3,[(2,4,1),(1,3,4),(1,0,3)]),(3,[(1,3,4),(2,5,1),(1,0,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,5,6,7,10,12,14,24,25,26,27,28,29,30,31,43,56,57,58,59],[0,1,8,9,11,13,15,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,40,41,42,44,45,46,47,48,49,50,51,52,53,54,55,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 266 266 (Nat.pow 2 42 - 1) 22 42 (Nat.pow 2 42) (mkRep 42 22) (Nat.pow 2 924 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,5,3,4,11,9,6,7,14,10,8,19,13,12],[18,16,15,22,25,20,27,23,17,34,33,28,26,24,21,31],[35,29,30,32,51,38,44,36,45,42,41,67,39,47,66,40],[43,60,282,277,294,91,271,272,284,278,279,88,337,48,37,266],[273,276,280,283,287,270,289,419,331,418,420,352,49,281,288,269],[285,395,313,397,308,339,306,336,334,351,362,365,111,52,54,267],[275,286,355,293,318,388,338,344,421,364,410,433,417,56,63,268],[292,291,393,320,353,369,407,442,398,340,368,295,300,341,307,310],[387,315,327,330,335,342,450,346,359,431,363,366,367,432,443,449],[55,76,58,46,126,392,394,356,396,416,409,400,297,302,298,401],[305,309,324,325,326,328,385,384,376,343,373,349,345,348,403,360],[361,426,380,381,377,437,445,59,70,462,274,138,290,354,372,389],[436,435,446,296,448,441,399,316,402,378,374,375,404,379,350,357],[358,411,429,408,391,383,64,414,434,312,314,114,333,332,460,534],[553,630,97,53,159,386,370,406,304,303,311,317,425,347,440,141],[390,405,104,382,428,427,412,329,415,444,323,447,424,301,68,57],[618,73,451,452,459,454,461,473,477,476,478]]
def stop_d_3 : List (List Nat) := [[w136,w123,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w20,w61,w0,w8,w3],[w20,w4,w0,w92,w8],[w20,w0,w74,w134,w3],[w20,w136,w9,w2,w1],[w133,w0,w8,w3,w43],[0xa8000000fcfc,w6,w0,w8,w3],[0xf8f00000fcfc,w6,w0,w8,w3],[0xfcfc000054fc,w6,w0,w8,w3],[0xfcfc0000f4fc,w6,w0,w8,w3],[w21,w104,w6,w8,w3],[w21,w6,w48,w8,w3],[0xfcfc0000fefc,w6,w48,w8,w3],[0xffddff00ffcccc,w6,w0,w36,w3],[0xffffff00ffaa00,w4,w0,w36,w3],[w69,w123,w2,w1,w3],[0x55ff55ff55ffaa00,w4,w0,w8,w3],[0x55ff55ffffffaa00,w4,w0,w8,w3],[w6,w89,w99,w8,w3],[w6,w98,w9,w8,w3],[w6,w0,w123,w8,w3],[w6,w0,0xff008800ff00cccc,w3,w7],[w89,w99,w74,w1,w3],[w4,w0,w8,0xffff55ffffffaa00,w3],[w98,w9,w74,w1,w3],[w0,w123,w74,w1,w3],[w51,w2,0xffff0c0cffff040c,w10,w3],[w51,w2,w10,w134,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 3 [0x140f40f]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 27 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[0xaa00,w81,w4,w0,w8,w3],[0xfcfc,w120,w13,w2,w1,w3],[0xfcfc,w120,w68,w2,w1,w3],[w40,w21,w6,w0,w8,w3],[w40,w81,w4,w0,w8,w3],[w40,w4,w0,w8,w36,w3],[0xfaf0faf0,w6,w4,w0,w8,w7],[w11,w31,w5,w9,w23,w7],[w11,w162,w4,w0,w2,w1],[0xffff0a00,w6,w4,w0,w8,w3],[0xffff8800,w6,w4,w0,w8,w3],[w20,w65,w4,w0,w8,w3],[w20,w15,w6,w0,w8,w3],[w20,w69,w9,w2,w1,w3],[w20,w79,w4,w0,w8,w3],[w20,w30,w4,w0,w8,w3],[w20,w80,w4,w0,w8,w3],[w20,w61,w0,w2,w1,w3],[w20,w49,w4,w0,w8,w3],[w20,w6,w89,w0,w8,w3],[w20,w6,w4,w99,w8,w3],[w20,w6,w4,w51,w8,w3],[w20,w6,w135,w0,w8,w3],[w20,w6,w0,w9,w8,w3],[w20,0xcccc8800cccccccc,w0,w2,w1,w3],[w20,w89,w0,w74,w1,w3],[w20,w4,w99,w74,w1,w3],[w20,w4,w0,w136,w2,w1],[w20,w4,w0,w92,w2,w1],[w20,w4,w0,w39,w8,w3],[w20,w4,w51,w74,w1,w3],[w20,w4,w190,w2,w1,w3],[w20,w4,w122,w2,w1,w3],[w20,w135,w0,w74,w1,w3],[w20,w0,w2,w10,w134,w3],[0x55ffffffaa00,w4,w0,w2,w1,w73],[0x55ffffffaa00,w4,w0,w2,w1,w3],[w133,w6,w0,w8,w36,w3],[w133,w0,w2,w1,w3,w43],[w133,w0,w2,w36,w10,w3],[0xa8000000fcfc,w6,w0,w2,w1,w3],[w120,w72,w13,w2,w1,w3],[w47,w4,w51,w2,w10,w3],[w12,w4,w0,w2,w161,w3],[w12,w4,w26,w2,w161,w3],[w72,w6,w4,w26,w8,w3],[0xf8f00000fcfc,w6,w0,w2,w1,w3],[0xfcfc000054fc,w6,w0,w2,w1,w3],[0xfcfc0000f4fc,w6,w0,w2,w1,w3],[w21,w13,w6,w8,w3],[w21,w104,w6,w2,w1,w3],[w21,w30,w6,w0,w8,w3],[w21,w49,w6,w0,w8,w3],[w21,w6,w0,w8,w3,w27],[w21,w6,w48,w2,w1,w3],[0xfcfc0000fefc,w6,w48,w2,w1,w3],[w100,w162,w4,w0,w1,w3],[w100,w6,w0,w163,w1,w3],[0xff0f0f00ff0000,w6,w4,w0,w29,w3],[0xff0fff00ff0000,w6,w4,w0,w3,w7],[0xffaa0000ffaa00,w69,w6,w4,w0,w3],[w118,w15,w6,w0,w3,w7],[w118,w6,w0,w9,w3,w7],[0xffffff00ffaa00,w6,w4,w0,w3,w7],[0xffffff00fff0f0,w6,w4,w0,w3,w7],[w65,w4,w0,w8,w3,w43],[0xc0c08000c0c0c0c,w122,w2,w1,w10,w3],[0xc0c0c0c0000040c,w51,w2,w1,w10,w3],[w15,w30,w0,w8,w10,w3],[w15,w81,w6,w0,w8,w3],[w15,w6,w0,w8,w36,w3],[w15,w6,w0,w8,w3,w43],[w15,w0,w2,w1,w73,w43],[w15,w0,w2,w36,w10,w3],[w15,w51,w2,w1,w10,w3],[w15,w122,w2,w1,w10,w3],[w145,w6,w9,w14,w1,w3],[0xf0f0a0000000000,w9,w2,w1,w10,w3],[w13,w6,w9,w8,w29,w3],[w13,w6,w9,w8,w10,w3],[w13,w6,w9,w8,w3,w7],[w13,w6,w9,w66,w1,w3],[w13,w6,w9,w14,w1,w3],[w13,w4,w39,w8,w10,w3],[w104,w6,w9,w8,w1,w3],[w34,w6,w9,w8,w3,w7],[w34,w6,w9,w14,w1,w3],[w30,w4,w0,w8,w58,w3],[0x55ff55ff55ffaa00,w4,w0,w2,w1,w3],[w162,w4,w0,w8,w1,w3],[0x55ff55ffffffaa00,w4,w0,w2,w1,w3],[w186,w6,w0,w8,w3,w7],[w186,w6,w0,w14,w1,w3],[w61,w6,w0,w8,w36,w3],[w61,w6,w0,w8,w3,w7],[w61,w6,w0,w14,w1,w3],[w61,w0,w8,w1,w3,w27],[w61,w0,w8,w10,w3],[0xa800a800fcfcfcfc,w6,w0,w8,w1,w3],[w49,w4,w0,w8,w3,w43],[w49,w0,w9,w8,w10,w3],[w146,w4,w0,w8,w3,w43],[w6,w89,w99,w2,w1,w3],[w6,w103,w0,w8,w3,w7],[w6,w103,w0,w14,w1,w3],[w6,w159,w0,w8,w3,w7],[w6,w159,w0,w14,w1,w3],[w6,w4,w98,w0,w8,w3],[w6,w4,w0,w92,w8,w7],[w6,w4,w0,w92,w14,w1],[w6,w4,w0,0xf5fff5fff5ff0000,w8,w3],[w6,w4,w0,w97,w8,w7],[w6,w4,w0,w8,0xffff050fffff0000,w3],[w6,w4,w0,w8,0xffff0f0fffff0a00,w3],[w6,w4,w0,w8,0xffff77ffffff0000,w3],[w6,w4,w0,w8,0xffffbb33ffff0000,w3],[w6,w4,w0,w8,w191,w3],[w6,w4,w0,w8,0xfffffaf0ffff0000,w3],[w6,w4,w0,w8,w3,0xffffffffffff0a00],[w6,w4,w0,w8,w121,w7],[w6,w4,w0,0xff000000ff00cccc,w3,w7],[w6,w4,w0,w160,w1,w3],[w6,w4,w0,w14,w1,w121],[w6,w4,w0,w14,w58,w3],[w6,w4,w0,w14,w157,w3],[w6,w4,w0,0xfff0faf0ff000000,w1,w3],[w6,w4,w158,w8,w3,w7],[w6,w4,w158,w14,w1,w3],[w6,w4,w68,w8,w3,w7],[w6,w4,w68,w14,w1,w3],[w6,w4,w48,w8,w3,w7],[w6,w4,w48,w14,w1,w3],[w6,w4,w26,w8,w3,w7],[w6,w4,w26,w160,w1,w3],[w6,w4,w26,w14,w1,w3],[w6,w4,w51,w8,w10,w3],[w6,w4,0xf0fcf0fcf0fcfcfc,w14,w1,w3],[w6,w153,w0,w8,w36,w3],[w6,w98,w9,w2,w1,w3],[w6,w0,0xf8f0f8f0fcfcfcfc,w8,w1,w3],[w6,w0,w123,w2,w1,w3],[w6,w0,w187,w8,w1,w3],[w6,w0,w163,w8,w1,w3],[w6,w0,w9,w8,w58,w3],[w6,w0,w9,w8,w36,w3],[w6,w0,w9,w8,w96,w3],[w6,w0,w8,w58,w188,w3],[w6,w0,w8,w36,0xffffddffffffcccc,w3],[w6,w0,0xff000000ff00aa00,w1,w188,w3],[w6,w0,0xff00aa00ff000000,w96,w32,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 27) (nx := stop_x_4) (decHints stop_P 148 [0x9901df9801df921f,0x31f9af7d060f50f2,0x7d41f70f0042f1e0,0xf080fdc040f240f,0x43f90f1251f02bc8,0xd0df42f41f190f3b,0x53f3b6d0df13b016,0xfa0f7e0df643f0c,0xd3b91bd7e0dfad1a,0xd252f5e3bf7f50fc,0xf100668d60f52f0b,0x101195f95f02b163,0xf31f2b052f100dd0,0x10e61662f7d31f21,0x6bd40f660ead2b66,0xaf16dd080f21f7d6,0xb0df51fcd61dd609,0xdfbd650ff7f150fe,0xbbbbdc2ed63c0]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w6,w48,w9,w8,w1,w3],[w6,w48,w189,w8,w1,w3],[w5,w119,w9,w14,w1,w3],[w5,w35,w9,w66,w1,w3],[w5,w35,w9,w14,w1,w3],[w156,w4,w0,w8,w10,w3],[w89,w99,w2,w1,w10,w3],[w89,w51,w2,w1,w10,w3],[w4,w98,w0,w74,w1,w3],[w4,w0,w92,w8,w10,w3],[w4,w0,w152,w8,w10,w3],[w4,w0,w97,w8,w1,w27],[w4,w0,w97,w8,w10,w3],[w4,w0,w154,w8,w10,w3],[w4,w0,w39,w8,w58,w3],[w4,w0,w8,w36,w3,w27],[w4,w0,w8,w36,w3,w43],[w4,w0,w91,w10,w64,w3],[w4,w0,w91,w10,w3],[w4,w0,w2,w1,0xffff55ffffffaa00,w3],[w4,w0,w2,w58,w36,w3],[w4,w0,w2,w10,w191,w3],[w4,w51,w74,w1,w10,w3],[w135,w51,w2,w1,w10,w3],[w98,w9,w2,w1,w10,w3],[w0,w123,w2,w1,w10,w3],[w0,w187,w2,w1,w10,w3],[w0,0xfcfcfcfcf0f0f4fc,w2,w1,w10,w3],[w0,w163,w2,w1,w10,w3],[w0,w2,w10,w134,w3],[w48,w9,w2,w1,w10,w3],[w48,w189,w2,w1,w10,w3],[w51,w9,w2,w1,w10,w3],[w51,0xfcfcfcfcfffffefc,w2,w1,w10,w3],[w136,w9,w2,w1,w10,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 27) (nx := stop_x_4) (decHints stop_P 55 [0x153f90f0c8d160f1,0x662b42f02b1b0f12,0xb22b22b22b2fda0f,0xf9af31f08f2b2b22,0xf0c70fb0f6d0df9a,0xdc2d11eb0df0ca18,0x41f10b0b1e10c0c]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 185 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[0xaa00,w81,w4,w0,w2,w1,w3],[0xaa00,w6,w4,w0,w8,w3,w7],[0xaa00,w6,w4,w0,w14,w1,w3],[0xaa00,w5,w4,w0,w14,w1,w3],[0xaaaa,w12,w31,w9,w2,w1,w3],[0xcccc,w6,w4,w0,w8,w3,w7],[0xcccc,w6,w4,w0,w14,w1,w3],[0xfcfc,w120,w0,w2,w1,w3],[0xfcfc,w21,w13,w5,w2,w1,w3],[0xfcfc,w21,w5,w68,w2,w1,w3],[w18,w11,w31,w5,w9,w1,w3],[w18,w15,w5,w0,w14,w1,w3],[w18,w15,w5,w0,w2,w23,w3],[w18,w13,w5,w9,w2,w1,w3],[w18,w34,w5,w9,w2,w1,w3],[w18,w5,w103,w0,w2,w1,w3],[w18,w5,w4,w0,w14,w23,w3],[w18,w5,w4,w0,w130,w1,w3],[w18,w5,w4,w0,w102,w1,w3],[w18,w5,w4,w0,w2,w147,w3],[w18,w5,w4,w0,w2,w58,w3],[w18,w5,w4,w0,w2,w148,w3],[w18,w5,w4,0xf0f0f0f0f0f0fcf0,w2,w1,w3],[w18,w5,w4,w68,w2,w1,w3],[w18,w5,w4,w48,w2,w1,w3],[w18,w5,w4,w131,w2,w1,w3],[w18,w5,w4,w26,w2,w1,w3],[w18,w5,w0,w9,w14,w1,w3],[w18,w5,w0,w9,w2,w23,w3],[w18,w5,0xf0f0f0f0f0f0fff0,w9,w2,w1,w3],[w18,w5,w57,w9,w2,w1,w3],[w77,w11,w4,w0,w74,w1,w3],[0xf0f0a00,w4,w0,w2,w1,w10,w3],[w40,w21,w6,w0,w2,w1,w3],[w40,w30,w4,w0,w8,w1,w3],[w40,w81,w4,w0,w2,w1,w3],[w40,w6,w4,w0,w8,w3,w7],[w40,w6,w4,w0,w114,w1,w3],[w40,w6,w4,w0,w14,w1,w3],[w40,w6,w0,w9,w8,w1,w3],[w40,w4,w0,w39,w8,w1,w3],[w40,w4,w0,w2,w1,w36,w3],[w40,w0,w9,w2,w1,w10,w3],[w41,w6,w4,w0,w8,w3,w7],[w41,w6,w4,w0,w14,w1,w3],[0xf0f0fcfc,w151,w0,w2,w1],[0xfaf0faf0,w6,w4,w0,w8,w1,w3],[0xfaf0faf0,w6,w4,w0,w2,w1,w7],[0xfaf0faf0,w4,w0,w2,w1,w10,w3],[w11,w12,w31,w9,w1,w3],[w11,w12,w13,w9,w2,w1,w3],[w11,w12,w159,w0,w2,w1,w3],[w11,w12,w4,w0,w183,w1,w3],[w11,w12,w4,w0,w2,w58,w3],[w11,w12,w4,w0,w2,w148,w3],[w11,w12,w4,w0,w2,0xffffaaaaffff00aa,w3],[w11,w12,w4,w158,w2,w1,w3],[w11,w12,w4,w131,w2,w1,w3],[w11,w12,w4,w26,w2,w1,w3],[w11,w12,w57,w9,w2,w1,w3],[w11,w21,w31,w5,w1,w3],[w11,w21,w13,w5,w2,w1,w3],[w11,w21,w5,w57,w2,w1,w3],[w11,w141,w5,w4,w0,w14,w7],[w11,w33,w5,w4,w0,w14,w7],[w11,w15,w5,w0,w14,w1,w3],[w11,w15,w5,w0,w14,w1,w7],[w11,w15,w5,w0,w2,w23,w7],[w11,w31,w5,w4,w0,w23,w7],[w11,w31,w5,w9,w1,w23,w3],[w11,w31,w5,w9,w1,w7],[w11,w13,w5,w9,w2,w1,w7],[w11,w34,w5,w9,w2,w1,w7],[w11,w5,w4,w0,w66,w1,w3],[w11,w5,w4,w0,w91,w1,w3],[w11,w5,w4,w0,w46,w23,w7],[w11,w5,w4,w0,w14,w23,w3],[w11,w5,w4,w0,w14,w23,w7],[w11,w5,w4,w0,w14,w19,w7],[w11,w5,w4,w0,w130,w1,w7],[w11,w5,w4,w0,w102,w1,w7],[w11,w5,w4,w0,w2,w147,w7],[w11,w5,w4,w0,w2,w148,w7],[w11,w5,w4,w68,w2,w1,w7],[w11,w5,w4,w131,w2,w1,w7],[w11,w5,w4,w26,w2,w1,w7],[w11,w5,w0,w9,w14,w1,w3],[w11,w5,w0,w9,w14,w1,w7],[w11,w5,w0,w9,w2,w23,w7],[w11,w5,w57,w9,w2,w1,w7],[0xffff0a00,w6,w4,w0,w2,w1,w3],[0xffff44cc,w6,w4,w0,w2,w1,w3],[0xffff8800,w6,w4,w0,w2,w1,w3],[w20,0x44cc000044cc,w4,w0,w2,w1,w3],[w20,w144,w4,w0,w2,w1,w3],[w20,w47,w4,w0,w2,w10,w3],[w20,w65,w4,w0,w2,w1,w3],[w20,w15,w6,w0,w2,w1,w3],[w20,w15,w0,w2,w1,w10,w3],[w20,w69,w4,w0,w2,w1,w3],[w20,w79,w4,w0,w2,w1,w3],[w20,w30,w4,w0,w2,w1,w3],[w20,w80,w4,w0,w2,w1,w3],[w20,w49,w4,w0,w2,w1,w3],[w20,w6,w89,w0,w2,w1,w3],[w20,w6,w4,w99,w2,w1,w3],[w20,w6,w4,w0,w8,w10,w3],[w20,w6,w4,w0,w8,w3],[w20,w6,w4,w51,w2,w1,w3],[w20,w6,w135,w0,w2,w1,w3],[w20,w6,w0,w9,w2,w1,w3],[w20,0xcccc8800cccc8800,w4,w0,w2,w1,w3],[w20,w89,w0,w2,w1,w10,w3],[w20,w4,w99,w2,w1,w10,w3],[w20,w4,w0,w39,w2,w1,w3],[w20,w4,w0,w2,w1,w73,w3],[w20,w4,w0,w2,w1,w150,w3],[w20,w4,w51,w2,w1,w10,w3],[w20,w135,w0,w2,w1,w10,w3],[w20,w0,w9,w2,w1,w10,w3],[0xfffffaf0,w4,w0,w2,w1,w10,w3],[w149,w5,w4,w0,w91,w1,w3],[w144,w15,w0,w2,w1,w10,w3],[w133,w6,w0,w2,w1,w36,w3],[w120,w21,w13,w2,w1,w3],[w47,w69,w4,w0,w2,w10,w3],[w47,w13,w9,w2,w1,w3],[w47,w0,w9,w2,w10,w3],[w12,w72,w4,w26,w2,w1,w3],[w12,w21,w13,w2,w1,w3],[w12,w15,w110,w2,w1,w3],[w12,w127,w9,w2,w1,w3],[w12,w78,w2,w1,w3,w22],[w12,w13,w35,w9,w2,w1,w3],[w12,w13,w56,w2,w1,w3],[w12,w13,w9,w2,w1,w29,w3],[w12,w13,w9,w2,w1,w3,w7],[w12,w34,w9,w2,w1,w3],[w12,w34,w9,w2,w1,w3,w7],[w12,w4,w132,w0,w2,w1,w3],[w12,w4,w132,w26,w2,w1,w3],[w12,w4,w35,w2,w1,w3,w22],[w12,w4,w68,w2,w1,w3,w7],[w12,w4,w26,w2,w1,w3,w7],[w12,w35,w9,w2,w1,w3],[w12,w0,w9,0xff005500ff00ff00,w2,w1,w3],[w12,w0,w9,w183,w2,w1,w3],[w12,0xf0f0f0f0f0f0fafa,w9,w2,w1,w3],[w12,w57,w9,w2,w1,w3],[w28,w181,w6,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 185) (nx := stop_x_5) (decHints stop_P 574 [0xa5f371df240f328f,0x8f240fcbcb1c0df0,0xd0df1cb48f1073f3,0xaf0b5fff0df10cb2,0xe343f0b0b2061f2a,0x1dfdbdb1e28c8c90,0x2942f3e922dbdb30,0x943f0e49442f492e,0x2d0df2d0df7e0a0,0xbc3213e014141418,0x1f1b0df083f71f21,0x5fbd2b93f9af72f4,0xdf0d5fa3f2a0f3c,0x2a010112a0f0601c,0xe5f048f01081fbaf,0xf0f5f0990dfb3f20,0xea1dfbb0df041f00,0x3f2078fbd368f58f,0xfe8006f0d3f00fac,0xd0cd12b2b09fe204,0x22000e8c1e01332c,0x202e8c170df170df,0xe0701916b120701e,0x4042e01e806e241,0xe83e050f0a50f0e,0x46e200e82e050f,0x8a096b90a5208004,0x52f0112040050f0,0x6f3b260f0110e010,0xf36f18f26f2c0df1,0x2c0df091f322c0d,0xf33bed01013b8d9d,0xb2fd82f0101df0e3,0x3b221f80fc5f70f3,0x51ff3f12dcdd07d,0xf2b2bb062f1f3f3b,0x1f31fdd1e9b66046,0xf7d669b9b62f90f5,0xf66dd9b9b8d04f70,0x18bbc1e9bedb0f21,0x1031f3b8b1290f0,0x7a1df23b2b0fcaf2,0x1df3b63f14f6a1df,0xdf06004f053fbc6a,0x8f07a1df7b1df2c0,0x8fb21df3b7b1df38,0xc32501dffda8f209,0xa1f0b0024f33b01b,0xaf3daf56f66001df,0xe16b6b11090dfade,0x96b6b42f0e934f90,0x70b0b6b6b066b0e,0xb1e6b1e00e6b0e7,0xb9190e67702e601e,0xe1001e15e01e11e6,0x112e02e10011771,0x113310e04e1007,0x100111e0114e02e1,0x6f6b6b0e0114e02e,0x916b6b44f6b196b6,0xe0116b6b111e6b91,0xe10308c30776b6b1,0x10b10017110e0b30,0x12113e01e1001e]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[0xf0000000fc00,w5,w4,w0,w2,w1,w3],[0xf0000000fc00,w5,w4,w26,w2,w1,w3],[w94,w13,w5,w9,w2,w1,w3],[w94,w5,w4,w0,w66,w1,w3],[w94,w5,w4,w0,w2,w95,w3],[w94,w5,w35,w9,w2,w1,w3],[w72,w21,w13,w5,w2,w1,w3],[w72,w25,w5,w4,w0,w2,w3],[w72,w25,w5,w4,w26,w2,w3],[w72,w6,w4,w0,w2,w1,w3],[w72,w6,w4,w26,w2,w1,w3],[w72,w5,w4,w132,w2,w1,w3],[w72,w5,w4,w26,w8,w2,w3],[0xf0f00000fff0,w5,w4,w0,w2,w23,w3],[0xf4fc0000f4fc,w6,w4,w0,w2,w1,w3],[0xfaf00000faf0,w4,w0,w2,w10,w3],[w21,w25,w13,w5,w2,w3],[w21,w127,w5,w2,w1,w3],[w21,w13,w6,w2,w1,w3],[w21,w13,w5,w35,w2,w1,w3],[w21,w13,w5,w8,w2,w3],[w21,w13,w5,w2,w1,w29,w3],[w21,w13,w5,w2,w1,w3,w7],[w21,w34,w5,w2,w1,w3],[w21,w34,w5,w2,w1,w3,w7],[w21,w30,w6,w0,w2,w1,w3],[w21,w49,w6,w0,w2,w1,w3],[w21,w6,w0,w8,w3],[w21,w6,w0,w2,w1,w3,w27],[w21,w5,w35,w2,w1,w3],[w21,w5,w68,w2,w1,w3],[w21,w5,w57,w2,w1,w3],[w141,w6,w4,w0,w14,w3,w7],[w25,w15,w5,w0,w14,w3,w7],[w25,w13,w5,w9,w2,w29,w3],[w25,w13,w5,w9,w2,w3,w7],[w25,w34,w5,w9,w2,w3,w7],[w25,w5,w4,w0,w66,w29,w3],[w25,w5,w4,w0,w91,w64,w3],[w25,w5,w4,w0,w130,w3,w7],[w25,w5,w4,w0,w102,w3,w7],[w25,w5,w4,w68,w2,w3,w7],[w25,w5,w4,w26,w2,w3,w7],[w25,w5,w0,w9,w14,w3,w7],[w33,w6,w4,w0,w14,w3,w7],[0xffff0000aa00,w4,w0,w2,w10,w3],[w113,w13,w9,w2,w1,w3],[0xcc00cc00cccccc,w6,w4,w0,w14,w1,w3],[0xf0f0f000fcfcfc,w5,w4,w26,w2,w1,w3],[0xfcfcfc00fcfcfc,w13,w5,w2,w1,w3],[0xff0f0f00ff0000,w5,w4,w0,w2,w29,w3],[0xff0fff00ff0000,w5,w4,w0,w2,w3,w7],[0xffaa0000ffaa00,w6,w4,w0,w10,w3],[w118,w15,w5,w0,w2,w3,w7],[w118,w6,w4,w0,w3,w7],[w118,w5,w0,w9,w2,w3,w7],[0xffffff00fff0f0,w5,w4,w0,w2,w3,w7],[0x50f050f00000000,w6,w4,w0,w8,w1,w3],[w65,w6,w4,w0,w8,w3,w7],[w65,w6,w4,w0,w14,w1,w3],[w65,w4,w0,w8,w1,w3,w27],[w65,w4,w0,w8,w10,w3],[w65,w4,w0,w2,w1,w3,w43],[0xa0aaaaa0000aaaa,w13,w9,w2,w1,w3],[w15,w30,w6,w0,w8,w1,w3],[w15,w30,w0,w2,w1,w10,w3],[w15,w81,w6,w0,w2,w1,w3],[w15,w6,w4,w0,w14,w1,w3],[w15,w6,w0,w8,w1,w3,w27],[w15,w6,w0,w8,w10,w3],[w15,w6,w0,w8,w3,w7],[w15,w6,w0,w76,w1,w3],[w15,w6,w0,w14,w1,w3],[w15,w6,w0,w14,w1,w3,w7],[w15,w6,w0,w2,w1,w36,w3],[w15,w6,w0,w2,w1,w3,w43],[w15,w6,w110,w2,w1,w3],[w15,w5,w0,w2,w23,w3,w7],[w15,w0,w2,w1,w73,w10,w3],[w15,w0,w2,w1,w10,w3,w27],[w15,w0,w2,w1,w10,w3,w43],[0xc0cfcfc0000fcfc,w13,w5,w2,w1,w3],[w145,w6,w4,w0,w14,w1,w3],[w145,w5,w9,w14,w2,w1,w3],[0xf0f0a0000000000,w4,w0,w2,w1,w10,w3],[w69,w6,w4,w0,w8,w10,w3],[w69,w6,w9,w2,w1,w3],[w69,w4,w0,w2,w1,w3,w43],[w69,w4,w2,w1,w10,w3,w22],[w69,w9,w2,w1,w10,w3],[w78,w6,w0,w2,w1,w3,w27],[w78,w6,w39,w2,w1,w3],[w78,w6,w2,w1,w3,w22],[w13,w6,w4,w0,w8,w29,w3],[w13,w6,w4,w0,w8,w10,w3],[w13,w6,w4,w0,w8,w3,w7],[w13,w6,w4,w0,w66,w1,w3],[w13,w6,w4,w0,w14,w1,w3],[w13,w6,w4,w39,w8,w1,w3],[w13,w6,w4,w8,w1,w3,w22],[w13,w6,w56,w2,w1,w3],[w13,w6,w9,w8,w1,w3],[w13,w6,w9,w2,w1,w29,w3],[w13,w6,w9,w2,w1,w10,w3],[w13,w6,w9,w2,w1,w3,w7],[w13,w112,w9,w2,w1,w3],[w13,w5,0xfcfcfcfc0000fcfc,w2,w1,w3],[w13,w5,w9,w8,w2,w29,w3],[w13,w5,w9,w8,w2,w3,w7],[w13,w5,w9,w66,w2,w1,w3],[w13,w5,w9,w14,w2,w1,w3],[w13,w5,w9,w2,w180,w1,w3],[w13,w5,w9,w2,w1,w23,w3],[w13,w5,w9,w2,w1,w95,w3],[w13,w5,w9,w2,w1,w3,w60],[w13,w4,w39,w2,w1,w10,w3],[w13,w4,w67,w2,w1,w3,w22],[w13,w4,w2,w1,w10,w150,w3],[w13,w4,w2,w1,w10,w3,w22],[w13,w9,w67,w2,w1,w3],[w13,w9,w2,w1,w10,w3],[w104,w6,w4,w0,w8,w1,w3],[w104,w6,w9,w2,w1,w3],[w104,w4,w0,w2,w1,w10,w3],[0xf0f0f0f0f000000,w5,w9,w2,w1,w3,w60],[w34,w6,w4,w0,w8,w3,w7],[w34,w6,w4,w0,w14,w1,w3],[w34,w6,w9,w2,w1,w3],[w34,w6,w9,w2,w1,w3,w7],[w34,w5,w9,w8,w2,w3,w7],[w34,w5,w9,w14,w2,w1,w3],[0xf0f0f0f0f0f0a00,w4,w0,w2,w1,w10,w3],[0x330033003300ff00,w5,w4,w0,w14,w1,w3],[w129,w5,w4,w0,w14,w1,w3],[0x33332200ffffaa00,w4,w0,w2,w1,w10,w3],[w79,w6,w4,w0,w8,w3,w7],[w79,w6,w4,w0,w14,w1,w3],[w79,w4,w0,w8,w1,w3,w27],[w79,w4,w0,w8,w10,w3],[0x550055005500ff00,w6,w4,w0,w1,w3,w7],[w30,w61,w6,w0,w8,w1,w3],[w30,w6,w4,w0,w8,w36,w3],[w30,w6,w4,w0,w8,w3,w7],[w30,w6,w4,w0,w14,w1,w3],[w30,w6,w153,w0,w8,w1,w3],[w30,w6,w0,w9,w8,w1,w3],[w30,w4,w0,w8,w1,w3,w27],[w30,w4,w0,w8,w10,w3],[w30,w4,w0,w2,w1,w58,w3],[w181,w6,w4,w0,w8,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 185) (nx := stop_x_5) (decHints stop_P 648 [0x934f11c0f001410,0x3b3b54f01096b190,0xf94faf3bb8f6b16b,0xb0b003b3b1e609fa,0x1e09e6b667064e00,0x1005e6b47e011e6b,0xe05e6b10064f1e01,0xe05e6b6e064f00b1,0x92f0b0df0bfb1f27,0x1ff31df92f09fe3b,0x1e3b64f6e3b0bf4,0x1e45e6bf31dfc8f,0xb441e6b1e1339440,0x44be08e6b93e83e6,0xe6b3e671e60e70e0,0xe6b9140d8f991e07,0xe61e586f76f3e03,0xc0df6608f008f08f,0xfa6f1e574fa96f63,0x2b2084f0a6f1e074,0xfc6ff8fb6f610e8f,0xb09fa2f0b0bd0fd6,0x663b3bd0f5e0df0,0xd0f08f2e01bf2b1e,0xb111e07e6b1d0f8d,0x33bd1f95f0c1f2b3,0xf0113b95fd1f0a1f,0x9e3b010fbc0df294,0xed10f3c0df0d1f2b,0x4f2e3b94f10f5e3b,0xaa1e01100223b3b7,0xa1f13b3e0110022,0x100220110f00bc1f,0xb2f201df0aa3e01e,0xdf6e0df0e7bc0df,0x4f7e03e6bb2f706e,0x6001e6fa4f0e0f0a,0x111ea00e10096f6,0x1e61616001100ea0,0x1e02e600b4fe6f00,0x3e3b0e6fd6600116,0x3e100a100ea0011,0xf6f662bc2f5e0610,0x7f2bfc4f0017f07f,0x13e01e31007f12b2,0xc2f3b3b00111e01e,0xb4e017f001012e3b,0x3bc4f1e3b64f3b3,0x117f719f102bfc2f,0x1e6b027fc4f0e0,0xc2f0be6b00be6b,0xff0f002bfc0f0c4f,0x71bc0107f731e027,0xe0775e6b001e6b10,0x6b1e03bfe6f1e6b1,0x29f7000e4d0df6e,0x761e10e0d0e139f1,0xf1e016639f11c8f1,0x1e1003e6b01f00e1,0x1fe1f1e0111e0,0x3001601fe0f00e1f,0xf63e3b0e62162d0e,0xf66222b660e3b6d2,0x66add4ff1f20b170,0x47f2660d4f37fe4f,0x66237f2b657f26bb,0xf1f0bf662f2fe2f2,0xab667ff4f2e60e4f,0xab6d1f6bb600e60e,0xf68f58f321f1e6ab,0x612b29af93]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w81,w6,w4,w0,w8,w3],[w81,w6,w4,w0,w8,w3,w7],[w81,w6,w4,w0,w14,w1,w3],[w162,w4,w0,w2,w1,w3],[0x77ff77ff00000000,w6,w4,w0,w8,w1,w3],[w80,w6,w4,w0,w8,w3,w7],[w80,w6,w4,w0,w14,w1,w3],[w80,w4,w0,w8,w1,w3,w27],[w80,w4,w0,w8,w10,w3],[w186,w6,w0,w2,w1,w3,w7],[w61,w6,w0,w8,w1,w3],[w61,w6,w0,w2,w1,w36,w3],[w61,w6,w0,w2,w1,w3,w7],[w61,w0,w2,w1,w10,w3],[w61,w0,w2,w1,w3,w27],[0xa800a800fcfcfcfc,w6,w0,w2,w1,w3],[0xaa008800ffffcccc,w6,w0,w2,w1,w3],[w49,w6,w4,w0,w8,w3,w7],[w49,w6,w4,w0,w14,w1,w3],[w49,w6,w0,w9,w8,w1,w3],[w49,w4,w0,w8,w1,w3,w27],[w49,w4,w0,w8,w10,w3],[w49,w4,w0,w2,w1,w3,w43],[w49,w0,w9,w2,w1,w10,w3],[w146,w6,w4,w0,w8,w3,w7],[w146,w4,w0,w2,w1,w3,w43],[w6,w5,w4,w0,w66,w1,w3],[w6,0xaf0faf0faa00aa00,w4,w0,w8,w1,w3],[w6,w156,w4,w0,w8,w1,w3],[w6,0xcc00cc00cc000000,w4,w0,w14,w1,w3],[w6,w42,w4,w0,w8,w3,w7],[w6,w42,w4,w0,w14,w1,w3],[w6,w103,w0,w8,w1,w3],[w6,w103,w0,w2,w1,w3,w7],[w6,w88,w4,w0,w8,w3,w7],[w6,w88,w4,w0,w14,w1,w3],[w6,w159,w0,w2,w1,w3,w7],[w6,w4,w98,w0,w2,w1,w3],[w6,w4,w0,w48,w8,w1,w3],[w6,w4,w0,w92,w8,w1,w3],[w6,w4,w0,w92,w2,w1,w7],[w6,w4,w0,w152,w8,w1,w3],[w6,w4,w0,0xf5fff5fff5ff0000,w2,w1,w3],[w6,w4,w0,w97,w8,w1,w3],[w6,w4,w0,w97,w2,w1,w7],[w6,w4,w0,w154,w8,w1,w3],[w6,w4,w0,w39,w8,w3,w7],[w6,w4,w0,w39,w14,w1,w3],[w6,w4,w0,w8,w1,w3,w121],[w6,w4,w0,w8,w1,w3,w184],[w6,w4,w0,w8,w1,w3,0xffffffff88008800],[w6,w4,w0,w8,w1,w3,0xfffffffffaf0faf0],[w6,w4,w0,w8,w58,w3],[w6,w4,w0,w8,w155,w3],[w6,w4,w0,w8,w29,w3],[w6,w4,w0,w8,w36,w3],[w6,w4,w0,w8,w157,w3],[w6,w4,w0,w8,w73,w10,w3],[w6,w4,w0,w8,w96,w3],[w6,w4,w0,w8,w10,w3,w22],[w6,w4,w0,w8,w64,w3],[w6,w4,w0,w8,w3,w27,w7],[w6,w4,w0,w8,w3,w22,w7],[w6,w4,w0,w8,w3,w7,w43],[w6,w4,w0,w8,w3,w7,w55],[w6,w4,w0,w8,w3,w43],[w6,w4,w0,0xff000000ff000f00,w1,w3],[w6,w4,w0,0xff000000ff00aa00,w1,w58,w3],[w6,w4,w0,0xff000000ff00cc00,w1,w3],[w6,w4,w0,w76,w3,w7],[w6,w4,w0,0xff000a00ff000a00,w1,w155,w3],[w6,w4,w0,w66,w1,w29,w3],[w6,w4,w0,w66,w1,w3],[w6,w4,w0,0xff00aa00ff000000,w1,w96,w3],[w6,w4,w0,w91,w1,w64,w3],[w6,w4,w0,w91,w1,w3],[w6,w4,w0,w114,w1,w3,w27],[w6,w4,w0,w114,w3,w7],[w6,w4,w0,0xff00f000ff00ff00,w1,w3],[w6,w4,w0,w14,0xfff0fff0fff0f0f0,w1,w3],[w6,w4,w0,w14,w1,w3,w27],[w6,w4,w0,w14,w1,w3,w22],[w6,w4,w0,w14,w1,w3,w43],[w6,w4,w0,w14,w1,w3,w55],[w6,w4,w0,w14,w19,w3,w7],[w6,w4,w0,w130,w1,w3,w7],[w6,w4,w0,w102,w1,w3],[w6,w4,w0,w102,w1,w3,w7],[w6,w4,w0,w2,w1,0xffff050fffff0000,w3],[w6,w4,w0,w2,w1,0xffff0f0fffff0a00,w3],[w6,w4,w0,w2,w1,0xffff55ffffff50f0,w3],[w6,w4,w0,w2,w1,0xffff77ffffff0000,w3],[w6,w4,w0,w2,w1,0xffffbb33ffff0000,w3],[w6,w4,w0,w2,w1,w191,w3],[w6,w4,w0,w2,w1,0xfffffaf0ffff0000,w3],[w6,w4,w0,w2,w1,w3,0xffffffffffff0a00],[w6,w4,w0,w2,w1,w121,w7],[w6,w4,w0,w2,w58,w3,w7],[w6,w4,w0,w2,w157,w3,w7],[w6,w4,w158,w2,w1,w3,w7],[w6,w4,w68,w2,w1,w3,w7],[w6,w4,w48,w8,w1,w3],[w6,w4,w48,w2,w1,w3,w7],[w6,w4,w26,w8,w1,w3],[w6,w4,w26,w2,w1,w3,w7],[w6,w4,w51,w2,w1,w10,w3],[w6,w4,w51,w2,w1,w3],[w6,w4,w122,w2,w1,w3],[w6,w153,w0,w2,w1,w36,w3],[w6,w0,w56,w2,w1,w3,w27],[w6,w0,0xf8f0f8f0fcfcfcfc,w2,w1,w3],[w6,w0,w187,w2,w1,w3],[w6,w0,w163,w2,w1,w3],[w6,w0,w9,w8,w1,w3,w27],[w6,w0,w9,w8,w10,w3],[w6,w0,w9,w8,w3,w7],[w6,w0,w9,w76,w1,w3],[w6,w0,w9,w14,w1,w3],[w6,w0,w9,w14,w1,w3,w7],[w6,w0,w9,w2,w1,w58,w3],[w6,w0,w9,w2,w1,w36,w3],[w6,w0,w9,w2,w1,w96,w3],[w6,w0,w2,w1,w58,w188,w3],[w6,w0,w2,w1,w117,w3,w27],[w6,w0,w2,w1,w36,0xffffddffffffcccc,w3],[w6,w0,w2,w1,0xffff8800ffffcccc,w3],[w6,w0,w2,w1,0xffffcccc55ff44cc,w3],[w6,w0,w2,w1,w134,w3],[w6,w0,w2,w96,w32,w3],[w6,w48,w9,w2,w1,w3],[w6,w48,w189,w2,w1,w3],[w6,w48,w2,w1,w32,w3],[0xaaaaaaaaaaaa00aa,w5,w4,w0,w14,w1,w3],[w5,w4,w119,w0,w14,w1,w3],[w5,w4,w35,w0,w66,w1,w3],[w5,w4,w35,w0,w14,w1,w3],[w5,w4,0xf0f0f0f00000fcfc,w2,w1,w3],[w5,w4,w0,0xff000000ff00cccc,w2,w3,w7],[w5,w4,w0,w76,w14,w3,w7],[w5,w4,w0,w160,w2,w1,w3],[w5,w4,w0,w14,w23,w3,w7],[w5,w4,w0,w2,w1,w161,w3],[w5,w4,w0,w2,w23,w29,w3],[w5,w4,w0,w2,w23,w64,w3],[w5,w4,w0,w2,w23,0xffffccccffff00cc,w3],[w5,w4,w0,w2,w29,w95,w3],[w5,w4,w0,w2,w95,w3,w7],[w5,w4,w68,w8,w2,w3,w7],[w5,w4,w68,w14,w2,w1,w3],[w5,w4,0xf0f0f0f0f0fcfcfc,w2,w1,w3,w60]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 185) (nx := stop_x_5) (decHints stop_P 893 [0x694f6a0f63eab1e6,0xe659f240f649f2ab,0xa8b0e768f4bf0e71,0xb2f7fa241df72f0e,0x2e602e0df61077f2,0x662b2e3b2e6105bf,0x68b7d6622b661e3b,0xead2b6bf659f49f3,0xadf4fad0e2b1ad11,0x66ad47f662bf1fad,0x7f368b6add4f3661,0x6f4fad63636657f4,0x30e8b80f6336111e,0xab1f2ea0e73e6f1f,0xe6e2f0ea3e70e6a,0xd8b6090df0e63311,0xdf4bf0b02fabada,0x92f05f7bf069f0a9,0x2f3d0df72f4e0df,0xb2bbbbb2b79f2b2b,0xf08f0ebb2b05f669,0x5f4bf02fc5fdd02,0x20f15f28f15f67bf,0x12087fd2f120e611,0x2b89f0edc0e2b1dc,0xcbafa3fdca3f3edc,0x9f120dc38f371dfd,0x102b22be5f1f6f11,0x3f8f08bf2b22b1bf,0x1202b267f109ff8f,0x9fabf9bf10d6f00b,0x97fb9f697f0a9f09,0xb6f11cd97f0679f1,0xf2b2b10e62b10c6f,0x3f0e2b1e9b2bea1d,0xb2bbbf9b9b2bf5f9,0xc6f08f6e09b608f9,0x60076f4e0660052f,0xbab25f6abab95fab,0xababc1ff2fbde4fa,0xe6006abeafd91df,0xbb60f6622b665e3b,0xb2b69f1ebb69b6bb,0x2b2b262b0008f0eb,0xb2b22b2e3b662212,0xf000e6003c0df0e3,0xe6084f09bcbf615,0x610f1e602fcb6d0f,0xb775e01169b6cbcb,0x102b2bc9f2b9b2b9,0xb8b1e22b8b8b0e21,0x113e02b02e52ea8,0x2bdbf2bbb2bbb5e,0x22e2b02b2b22b03f,0x2b0e22b22b0e2d9f,0xe0110086f6e0602b,0x68e0114e09b6aa5,0x600b29f00be8f12,0x8b20db77f3300b12,0x8bf120a7f020f87f,0x6f020fa9f8b0700b,0x1c0df0a2fb6f00bc,0xf2e0df331c0df48f,0x5f6b1bc73fa5f15b,0xbc0e2b1bc16b61fb,0xbcd5f3ebc2b13f0e,0xb13b0e2bbc81fd5f,0xb1e3b2b1e3b2b3b3,0xbd3f1e3bfaf3b3b2,0xf91f6b06fd3f6b13,0xebc11bcbc11bc146,0xdf1e0df162e76111,0x32db37f12a261e0,0xe9f0ea0e61e74e61,0xfeb0df2e0c66bfaa,0xc77880df735e7c3,0x1880dfb3f0c0c71f,0xaf9f1ea70e3ebf1e,0x31df39f06fbf89fa,0xe60605f3e20066f,0xe2b0f662e20017f0,0xe1f3bc4f2e3b0661,0x11223b3ba6f6e3b,0x1122aa1e201ea0e,0x1e20027f0a4f020e,0xf5f71f2030001f00,0xbf2fb1f2060990df,0xa90df69fa100300,0x1df26332c9fbbf23,0xd1e8b3611aa2dbd9,0xedc38b8b1166ada,0x30e10e0cdcdc1133,0xcdcdc11dcdcb7fdc,0xf1e8b3bbbb3110c0,0xe378f1e11e8bbbdb,0x1dfe5faa83f1ea72,0xf1ea70e30cf1e140,0x11701df13faa141d,0x118b8bbcbc11bcbc,0x6b1b0f0f0c0f0e0f,0x2e6b2e40e91b1b3e,0xb5f3e066f54f5aaf,0x914161f]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w5,w4,w131,w2,w1,w23,w3],[w5,w4,w26,w8,w2,w3,w7],[w5,w4,w26,w160,w2,w1,w3],[w5,w4,w26,w14,w2,w1,w3],[w5,w4,w26,w2,w1,w23,w3],[w5,w4,w26,w2,w1,w161,w3],[w5,w4,w26,w2,w1,w3,w60],[w5,w4,0xf0fcf0fcf0fcfcfc,w14,w2,w1,w3],[w5,w119,w9,w2,w1,w3],[w5,w119,w9,w2,w1,w3,w7],[w5,w35,w56,w2,w1,w3],[w5,w35,w9,w2,w1,w29,w3],[w5,w35,w9,w2,w1,w95,w3],[w5,w35,w9,w2,w1,w3,w7],[w5,w0,w9,w2,w23,w3,w7],[w5,w57,w9,w2,w1,w23,w3],[w5,w56,w2,w1,w29,w3],[w156,w4,w0,w2,w1,w10,w3],[0xcccc8800cccccccc,w0,w2,w1,w10,w3],[w89,w0,w2,w1,w10,w3],[w103,w0,w2,w1,w10,w3],[w4,w98,w0,w2,w1,w10,w3],[w4,w0,w48,w2,w1,w10,w3],[w4,w0,w26,w67,w2,w1,w3],[w4,w0,w26,w2,w1,w10,w3],[w4,w0,w51,w2,w1,w10,w3],[w4,w0,w190,w2,w1,w10,w3],[w4,w0,w136,w2,w1,w10,w3],[w4,w0,w122,w2,w1,w10,w3],[w4,w0,0xf4fcf4fcf4fcf4fc,w2,w1,w10,w3],[w4,w0,w92,w2,w1,w10,w3],[w4,w0,w152,w2,w1,w10,w3],[w4,w0,w97,w2,w1,w10,w3],[w4,w0,w97,w2,w1,w27],[w4,w0,w154,w2,w1,w10,w3],[w4,w0,w39,w8,w1,w3,w27],[w4,w0,w39,w8,w10,w3],[w4,w0,w39,w2,w1,w58,w3],[w4,w0,w116,w67,w2,w1,w3],[w4,w0,w116,w2,w1,w10,w3],[w4,w0,w74,w1,w3,w7,w55],[w4,w0,w2,w1,w155,w3,w27],[w4,w0,w2,w1,w185,w3,w27],[w4,w0,w2,w1,w36,w3,w27],[w4,w0,w2,w1,w36,w3,w43],[w4,w0,w2,w1,w73,w3,w43],[w4,w0,w2,w1,w73,w27],[w4,w0,w2,w1,w73,w43],[w4,w0,w2,w1,0xffffaa0033332200,w10,w3],[w4,w0,w2,w1,0xffffaa00f0f0a000,w10,w3],[w4,w0,w2,w1,w96,w3,w27],[w4,w0,w2,w1,w10,0xffffbb3300000000,w3],[w4,w0,w2,w1,w10,0xfffffaf000000000,w3],[w4,w0,w2,w1,w10,0xfffffaf0f0f0f0f0,w3],[w4,w0,w2,w1,w10,w3,0xffffffff000044cc],[w4,w0,w2,w1,w10,w3,w121],[w4,w0,w2,w1,w10,w3,0xffffffff0f0f0a00],[w4,w0,w2,w1,w10,w3,w184],[w4,w0,w2,w185,w10,w3],[w4,w0,w2,w36,w10,w3],[w4,w0,w2,w10,w64,w3],[w4,w48,w2,w1,w10,w3],[w4,w26,w67,w2,w1,w3],[w4,w26,w2,w1,w10,w3],[w4,w51,w2,w1,w10,w3],[w4,w190,w2,w1,w10,w3],[w4,w122,w2,w1,w10,w3],[w0,w9,w2,w1,w73,w10,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 185) (nx := stop_x_5) (decHints stop_P 408 [0x44106f41b8fd3f14,0xe6b81d8f411444f1,0xe10e0f0e01102e85,0xf044113e01e11e01,0x3e6b0e0f0f40e0c0,0x361d2f22e42e03e1,0x8f6336111e6ad636,0xd4edcb7fdc3335f1,0xfdc33ebf3dcdc0e2,0x23dcdc0e2d4edcb7,0x132378f1cfbc3bf3,0x3b036b0af0af036b,0x3b036132e3f98f0e,0xba7f0b6632b4f0e,0xb0313624f682f10b,0x29d11bf0a7f321e3,0xe8b619bf00167f3,0x179f766abf7761ea,0xf00e62e3b0060abf,0x704f66069bf1e007,0x203203bb0dfea1df,0x3e0df100cb0df1,0xf77e4f323775e0df,0x26f9af7795f25fda,0x63d0df3d0dfa0e8b,0xe190df6b2f60e70e,0x3e0df2d62cf77664,0x6016210e74e0df8b,0x323322332130e131,0x56f6a1f2e60e0c22,0x695f95f1e6480df6,0xd23b3b323232324e,0xf3322d9f03f220e2,0xbc0e5d0df4ebc30c,0xb30e6b336b36b3bc,0x330e6b11336b0af6,0x3e6b3b6b36b30e6b,0xc1af45f36b6b0e2d,0x1fbcbc116b1df4eb,0xb663b63633663369,0xaf616f6336111e63,0x67761163eca0df62,0x6601dfe6f036f]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ stop_d_6_3)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 stop_l_6_3)))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 518 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[0xf00,w18,w5,w4,w0,w2,w1,w3],[0xaa00,w11,w12,w4,w0,w2,w1,w3],[0xaa00,w11,w5,w4,w0,w2,w1,w3],[0xaa00,w6,w4,w0,w2,w1,w3,w7],[0xaaaa,w11,w12,w4,w0,w2,w1,w3],[0xaaaa,w12,w31,w4,w0,w2,w1,w3],[0xaaaa,w12,w0,w9,w2,w1,w3],[0xaaaa,w5,w4,w0,w2,w1,w3,w55],[0xcc00,w18,w5,w4,w0,w2,w1,w3],[0xcccc,w18,w5,w4,w0,w2,w1,w3],[0xcccc,w11,w5,w4,w0,w2,w1,w7],[0xcccc,w12,w4,w0,w2,w1,w3,w7],[0xcccc,w25,w5,w4,w0,w2,w3,w7],[0xcccc,w6,w4,w0,w2,w1,w3,w7],[0xcccc,w5,w4,w0,w8,w2,w3,w7],[0xcccc,w5,w4,w0,w14,w2,w1,w3],[0xfcfc,w21,w5,w0,w2,w1,w3],[w18,w77,w5,w4,w0,w2,w1,w3],[w18,w40,w5,w4,w0,w2,w1,w3],[w18,0xcc00cc00,w5,w4,w0,w2,w1,w3],[w18,w41,w5,w4,w0,w2,w1,w3],[w18,w11,w15,w5,w0,w2,w1,w3],[w18,w11,w31,w5,w4,w0,w1,w3],[w18,w11,w5,w4,w0,w46,w1,w3],[w18,w11,w5,w4,w0,w14,w1,w3],[w18,w11,w5,w4,w0,w2,w23,w3],[w18,w11,w5,w0,w9,w2,w1,w3],[w18,w33,w5,w4,w0,w2,w3,w7],[w18,w15,w5,w4,w0,w2,w1,w3],[w18,w15,w5,w0,w2,w1,w3],[w18,w15,w5,w0,w2,w1,w3,w7],[w18,w13,w5,w4,w0,w2,w1,w3],[w18,w34,w5,w4,w0,w2,w1,w3],[w18,0xaaaaaaaa00aa00aa,w5,w4,w0,w2,w1,w3],[w18,w5,w42,w4,w0,w2,w1,w3],[w18,w5,w126,w4,w0,w2,w1,w3],[w18,w5,w88,w4,w0,w2,w1,w3],[w18,w5,0xcccccccccccc00cc,w4,w0,w2,w1,w3],[w18,w5,w4,w0,0xf0f0f0f0f0f0fff0,w2,w1,w3],[w18,w5,w4,w0,w57,w2,w1,w3],[w18,w5,w4,w0,w14,w1,w3],[w18,w5,w4,w0,w14,w1,w3,w7],[w18,w5,w4,w0,w2,w1,w3,w22],[w18,w5,w4,w0,w2,w1,w3,w55],[w18,w5,w4,w0,w2,w23,w3],[w18,w5,w4,w0,w2,w23,w3,w7],[w18,w5,w4,w0,w2,w19,w3,w7],[w18,w5,w0,w9,w2,w1,w3],[w18,w5,w0,w9,w2,w1,w3,w7],[0xcccccc,w5,w4,w0,w2,w1,w3,w60],[w77,w40,w5,w4,w0,w2,w1,w3],[w77,w11,w12,w4,w0,w2,w1,w3],[w77,w11,w5,w4,w0,w2,w1,w7],[w77,w11,w4,w0,w2,w1,w109,w3],[w77,w12,w4,w0,w2,w1,w3],[w77,0xaaaaaaaa00aa00aa,w5,w4,w0,w2,w1,w3],[w77,w5,w4,w0,w2,w1,w23,w3],[w40,w30,w4,w0,w2,w1,w3],[w40,w6,w4,w0,w8,w1,w3],[w40,w6,w4,w0,w2,w1,w19,w3],[w40,w6,w4,w0,w2,w1,w3,w7],[w40,w6,w0,w9,w2,w1,w3],[w40,w6,w0,w2,w1,w32,w3],[w40,w4,w0,w39,w2,w1,w3],[w40,w4,w0,w2,w1,w10,w3],[0xcc00cc00,w11,w12,w4,w0,w2,w1,w3],[0xcc00cc00,w11,w5,w4,w0,w2,w1,w7],[0xcc00cc00,w5,w4,w0,w2,w1,w23,w3],[w41,w11,w12,w4,w0,w2,w1,w3],[w41,w11,w5,w4,w0,w2,w1,w7],[w41,w12,w4,w0,w2,w1,w3,w7],[w41,w25,w5,w4,w0,w2,w3,w7],[w41,w6,w4,w0,w8,w1,w3],[w41,w6,w4,w0,w2,w1,w3,w7],[w41,w5,w4,w0,w8,w2,w3,w7],[w41,w5,w4,w0,w14,w2,w1,w3],[w41,w5,w4,w0,w2,w1,w23,w3],[w41,w5,w4,w0,w2,w1,w3,w60],[w41,w4,w0,w67,w2,w1,w3],[w41,w4,w0,w2,w1,w10,w3],[0xf0f0fcfc,w28,w5,w0,w2,w1],[0xf0f0fcfc,w5,w4,w0,w2,w1],[0xf0f0fcfc,w5,w0,w56,w2,w1],[0xfaf0faf0,w6,w4,w0,w2,w1,w3],[w11,0xa0a00000a0a,w12,w4,w0,w2,w1,w3],[w11,w115,w5,w0,w2,w1,w3],[w11,0x888800008888,w12,w4,w0,w2,w1,w3],[w11,0xaaaa00000000,w12,w4,w0,w2,w1,w3],[w11,0xaaaa000000aa,w12,w4,w0,w2,w1,w3],[w11,w12,w15,w4,w0,w2,w1,w3],[w11,w12,w15,w0,w2,w1,w3],[w11,w12,w31,w4,w0,w1,w3],[w11,w12,w13,w4,w0,w2,w1,w3],[w11,w12,w42,w4,w0,w2,w1,w3],[w11,w12,w126,w4,w0,w2,w1,w3],[w11,w12,w4,w0,w57,w2,w1,w3],[w11,w12,w4,w0,w46,w1,w3],[w11,w12,w4,w0,w2,w1,w3,w22],[w11,w12,w0,w9,w2,w1,w3],[w11,0xf0f00000fff0,w5,w4,w0,w2,w1,w3],[w11,w21,w5,w0,w2,w1,w3],[w11,w33,w15,w5,w0,w2,w1],[w11,w33,w5,w4,w0,w2,w7],[w11,w33,w5,w0,w9,w2,w1],[w11,w15,w5,w4,w0,w2,w1,w7],[w11,w15,w5,w0,w2,w1,w23,w3],[w11,w15,w5,w0,w2,w1,w3,w7],[w11,w15,w5,w0,w2,w1,w7],[w11,w31,w5,w4,w0,w1,w23,w3],[w11,w31,w5,w4,w0,w1,w7],[w11,w31,w5,w9,w1,w3],[w11,w78,w5,w0,w2,w1,w3],[w11,w13,w5,w4,w0,w2,w1,w7],[w11,w13,w5,w9,w2,w1,w3],[w11,w34,w5,w4,w0,w2,w1,w7],[w11,0xaaaaaaaaa0aaa0aa,w5,w4,w0,w2,w1,w3],[w11,0xaaaaaaaaaaaa00aa,w5,w4,w0,w2,w1,w3],[w11,w5,w42,w4,w0,w2,w1,w7],[w11,w5,w126,w4,w0,w2,w1,w7],[w11,w5,w88,w4,w0,w2,w1,w7],[w11,w5,w4,w0,w57,w2,w1,w7],[w11,w5,w4,w0,w46,w1,w23,w3],[w11,w5,w4,w0,w46,w1,w7],[w11,w5,w4,w0,w14,w1,w3],[w11,w5,w4,w0,w14,w1,w3,w7],[w11,w5,w4,w0,w14,w1,w7],[w11,w5,w4,w0,w2,w1,w147,w3],[w11,w5,w4,w0,w2,w1,w148,w3],[w11,w5,w4,w0,w2,w1,w29,w3],[w11,w5,w4,w0,w2,w1,w64,w3],[w11,w5,w4,w0,w2,w1,0xffffccccffff00cc,w3],[w11,w5,w4,w0,w2,w1,w22,w7],[w11,w5,w4,w0,w2,w1,w7,w55],[w11,w5,w4,w0,w2,w23,w3,w7],[w11,w5,w4,w0,w2,w23,w7],[w11,w5,w4,w0,w2,w19,w7],[w11,w5,w4,w131,w2,w1,w3],[w11,w5,w4,w26,w2,w1,w3],[w11,w5,w0,w56,w2,w1,w3],[w11,w5,w0,w9,w2,w1,w23,w3],[w11,w5,w0,w9,w2,w1,w3,w7],[w11,w5,w0,w9,w2,w1,w7],[w11,w5,w0,w2,w1,w117,w3],[w11,w5,w57,w9,w2,w1,w3],[w75,w13,w5,w9,w2,w1,w3],[w75,w5,w4,w26,w2,w1,w3],[0xffff0f00,w5,w4,w0,w2,w1,w3],[w20,w6,w4,w0,w2,w1,w10,w3],[w20,w6,w4,w0,w2,w1,w3],[w20,w4,w0,w2,w1,w10,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 518) (nx := stop_x_6) (decHints stop_P 1834 [0xf0bf20b01051fdd0,0xfcbf31df92f0241d,0xf80df01b1b20b312,0x92dfa52df2312fcb,0xf3cbcb792df20f09,0xbcb0039b43f42f40,0xdf100130b3cf92fc,0x1df11e3a0f0b33f0,0xbbf002e0c0e0b1d9,0xb0c0c2e7d60df0b3,0xb70ba0f0b32e70e0,0x31f20b30110011ed,0xb0f1e212290f80f0,0x7f0007f201280f00,0x40212255f089f241,0xdf227c1df009c1df,0x21228bb82df00a92,0xfb2df09c2df2cdbd,0x4421cd20ac2dfbd2,0xe9178f152f01edb,0xdb50fdb0e20e41e2,0xf7f3e96e241e290e,0x30051f011e02e29,0xf21f2f80df300f01,0xf063f12e2062f018,0xd0f0053f12e2090,0xf1e060f1e0aa00ed,0x81e0a4f057d00a4,0xe060f09d088f001f,0x1334412122114410,0x220e0ed08d1e031,0xfd008d00de1df3e,0x2f80df00f30b70f0,0x1004f010210e212,0x7d0e0ab2df41f88f,0x2c2df0558d82f2e5,0x7d0dd2e012e010e0,0x7d002c2dfed9d5e5,0x4f031132e0a0a55,0x29d282f1e20e0110,0xf082200fd00e206e,0xdf082f70f1e0ad2d,0x300f010121220bc2,0xe02bf40010700114,0xb0b116f0100f0df3,0xb001e16e03e1330,0xf0df2e3932dfa300,0x3f0ea34e3c432df6,0xdf14f0ea3e8b34f2,0xf2b2b222e2b0ecc0,0x2dfc52df2b2b652d,0x4cf9b2b0e02b2bb9,0xb1e9b5cf9b2b2e9b,0x9b2b2bb1f2b2bcb2,0xf0e2b0e9b0e2b23f,0x9b26f3e9b2b56f14,0xcaa01102f0df0112,0x2df752df29beaf30,0x600792df540df0c9,0xe39bdaf26f2cf303,0xe23300317b2df11,0x7bf7bf0c5a2df0c3,0xf0c0c2e703da2df0,0x7880df733e791f00,0xf56f0c0cb21df0c7,0x8b9b2df8b1e3880d,0xe9b0570df9b3003,0xc4b2df0c32e880df,0x8b2e0c0e9b0e0c60,0x4e30c0c9b9b0c0c,0x33e71f2df4bf0e70,0xf0e7aa70ea70e38b,0xdf33220e38f0dfb1,0x3903df2e2df330e2,0x91f66bb32e9b3003,0xc0df2e9b1ea9b9b3,0xf0fbf20e79b9b0ed,0x7f4039f122083f55,0xe21220cc2df0e202,0x1f0155f55f0076f1,0x55f55f0f5f21e40e,0xb20ac1df40210e20,0x2bbe3bd92df3b5e2,0xe2b6e3b2b22120e,0xb0e92df3b66f2e3b,0x244f66f210e208b8,0xfc2df66f440dc2df,0xd2df2144f0e200,0x210e2002d2df12e2,0x33a03df3e2df1e3,0x30e233238e21edb0,0xe31e2330af0af20e,0x20033b03df4e2df1,0x233266cf2df6635e,0xd2e23b3b20e3230e,0x99e10bfe1b3220e2,0x4e10afe1b08fe25e,0x4fe803fe24e1ce2,0x24e99e23e1faf5e1,0xaa03aa224e0c05fe,0xf1e107a0a000e733,0xe9f2ea70ea3e0cf9,0x330b0b1a71fcf0df,0xe031131e8fe0df0b,0xe043e044223e0441,0xbeb0df0b33dbdb12,0x1df12f30bb9f0b3a,0xb0b321221199114,0xc7f5e0771e019933,0xe8c6e071e022c7f,0xc00170df170df1e0,0xc8c1e08c8c64f3e8,0x102122c8f770e08,0x5577572e00e8c86f,0xb3778c2e01551e7,0xe21e0c9f086f030b,0xf00f1e23e0771,0x2200c8f064f000e2,0x1e28a1f0079f6e07,0xcf0a6f01e0b0df,0x7e200e23e0441e,0x44e040074f0e096f,0x8e00e4040044003e,0x84f1e42e50e45044,0x1e2001e40e080e05,0x20e908801e404e24,0xe0de1df001af0ed0,0xe01af04e400d0f42,0x4f041e02af9e0224,0x1f008443e0d1f0a9,0xc1f020e00e84e0d,0xf444e7c40080083e,0x60f94f03e81e170d,0xe170df008fe81e0,0x6f88202e170df64f,0x10c1e40e8c1f6e89,0x2e43e0440e00c0c1,0x810f0e44e00e46e0,0x12df03e471170e0,0x5d440e7c3e40e0fd,0xe474f4c8fce0df5d,0x2f1e80e0410f4000,0x12f330101331108b,0x24f03e872f000e2,0x5e1b0e42e524f005,0x5a4f552ef80df450,0x2e50ea55d0f01f4e,0xf5084f1e502c2df0,0xf88552af93f2e5e6,0x184f0e5cbf55c2,0xf212002bf1e051f,0xf2227f01b83f1e29,0x2df040a1f2e04c2d,0xe3f01bee0df2e25c,0x1b2e26c2df21040,0x4f81e01e482e0e3f,0xe5a4f24f50040c,0x1f51af28f4e524f0,0xe0800e5e6f5588d,0xc2f00800e8be01e8,0xb6e1b1e82ed7f400,0xd6d0e6b63fcc2df6,0x6d1e1b0e8fbfd7f6,0x1b1e433113839f0e,0x6b6b953f0d2df96e,0x476fde0df6d6d41b,0xe1f0e6d5e1b441b4,0x41e20e01e8031134,0x8000e22e00e84e04,0xd2df2e0422088008,0x80028f94f09d00b,0x88010f082e0ad2df,0x4220e072f040001f,0xe203e24e028f04,0xf1e200b2f0e0c1f0,0x441e0311341e293,0x41e00e49e01e41e,0x2df03e80e01e00f0,0xf5d5d880e088fbd,0x6f82e47c7c8886f0,0x2c40872f4000e8a,0xb0b902df0b00e10,0x1e44e0a02df400e1,0x19944e6b3e02e400,0xf495e1b1e40e390e,0x43e6b1b44e6beb2d,0x311342e6b3e41e6b,0xf32300309fe04e83,0xdf38f6657fa0f92d,0x33a3f2e9b669bc90,0x1f8f033baf0e209f,0xe9b00371df10a2df,0xff1f77f05ff3f665,0x15f66a3f9b0ec90d,0xe9bf6f1e9bf4fd6f,0xd2df3e8f0e2c6f31,0xfc03df5e2dfa9f0f,0xbb87f5e9b0029f36,0xf97f9b9be2fb6f66,0x90df2e9b02f8bfd4,0x7f9b9b57f9b9b0ec,0x47f668]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[0xa0aaaaaaaaa,w4,w0,w2,w1,w3],[w115,w12,w0,w2,w1,w3],[w115,w6,w0,w2,w1,w3],[w115,w5,w0,w2,w1,w3,w7],[0xf0f00000000,w12,w4,w0,w2,w1,w3],[0xf0f00000000,w6,w4,w0,w2,w1,w3],[w149,w129,w5,w4,w0,w2,w1,w3],[w149,w5,w4,w0,w2,w1,w64,w3],[w149,w5,w4,w0,w2,w1,w3],[0x44cc000044cc,w4,w0,w2,w1,w10,w3],[w144,w6,w4,w0,w2,w1,w3],[w144,w4,w0,w2,w1,w10,w3],[0x8888aaaaaaaa,w28,w0,w2,w1,w3],[0x8888aaaaaaaa,w4,w0,w2,w1,w3],[w120,w21,w0,w2,w1,w3],[w47,w12,w0,w9,w2,w1,w3],[w47,w15,w0,w2,w1,w3],[w47,w13,w4,w0,w2,w1,w3],[w47,w30,w4,w0,w2,w1,w3],[w47,w6,w0,w9,w2,w1,w3],[w47,w4,w0,w179,w2,w1,w3],[w47,w4,w0,w39,w2,w1,w3],[w47,w4,w0,w2,w1,w177,w3],[w47,w4,w0,w2,w1,w3,w178],[w47,w4,w0,w2,w1,w3,w27],[w47,w4,w0,w2,w1,w3,w22],[w47,w4,w0,w2,w10,w3],[w47,w0,w9,w2,w1,w3],[0xaaaa00000000,w12,w0,w9,w2,w1,w3],[w12,w28,w13,w0,w2,w1,w3],[w12,w28,w0,w2,w1,w3,w22],[w12,w21,w0,w2,w1,w3],[w12,w33,w15,w0,w2,w1,w3],[w12,w33,w4,w0,w2,w3,w7],[w12,w33,w0,w9,w2,w1,w3],[w12,w128,w4,w0,w2,w1,w3],[w12,w15,w0,w46,w2,w1,w3],[w12,w15,w0,w2,w1,w3,w7],[w12,w127,w4,w0,w2,w1,w3],[w12,w31,w4,w2,w1,w3,w22],[w12,w31,w9,w2,w1,w3],[w12,w78,w0,w2,w1,w3],[w12,w13,w4,w35,w0,w2,w1,w3],[w12,w13,w4,w0,w2,w1,w29,w3],[w12,w13,w4,w0,w2,w1,w3,w7],[w12,w13,w4,w2,w1,w19,w3],[w12,w13,w4,w2,w1,w3,w22],[w12,w13,w0,w2,w1,w32,w3],[w12,w13,w9,w2,w1,w3],[w12,w34,w4,w0,w2,w1,w3],[w12,w34,w4,w0,w2,w1,w3,w7],[w12,w129,w4,w0,w2,w1,w3],[w12,w42,w4,w0,w2,w1,w3,w7],[w12,w88,w4,w0,w2,w1,w3,w7],[w12,w4,w35,w0,w2,w1,w3],[w12,w4,w0,0xf0f0f0f0f0f0fafa,w2,w1,w3],[w12,w4,w0,w26,w2,w1,w3],[w12,w4,w0,w57,w2,w1,w3],[w12,w4,w0,w179,w2,w1,w3],[w12,w4,w0,0xf0f0fafaf0f0f0f0,w2,w1,w3],[w12,w4,w0,w110,w2,w1,w3],[w12,w4,w0,w116,w2,w1,w3],[w12,w4,w0,0xff005500ff00ff00,w2,w1,w3],[w12,w4,w0,0xff00ff0033003300,w2,w1,w3],[w12,w4,w0,w174,w2,w1,w3],[w12,w4,w0,w183,w2,w1,w3],[w12,w4,w0,w2,0xfff0fff0f0f0f0f0,w1,w3],[w12,w4,w0,w2,w1,w176,w3],[w12,w4,w0,w2,w1,w29,w3],[w12,w4,w0,w2,w1,w177,w3],[w12,w4,w0,w2,w1,w64,w3],[w12,w4,w0,w2,w1,w3,w178],[w12,w4,w0,w2,w1,w3,w22,w7],[w12,w4,w0,w2,w1,w3,w7,w55],[w12,w4,w0,w2,w1,w3,w55],[w12,w4,w0,w2,w19,w3,w7],[w12,w4,w26,w2,w1,w3],[w12,w0,w56,w2,w1,w3],[w12,w0,w9,w46,w2,w1,w3],[w12,w0,w9,w2,w1,w3,w7],[w12,w0,w2,w1,w117,w3],[w12,w0,w2,w1,w32,w3,w22],[0xaaaaaaaaaaaa,w15,w0,w2,w1,w3],[0xaaaaaaaaaaaa,w0,w9,w2,w1,w3],[0xcccc000000cc,w5,w4,w0,w2,w1,w23,w3],[w28,w128,w5,w0,w2,w1,w3],[w28,w13,w6,w0,w2,w1,w3],[w28,w30,w6,w0,w2,w1,w3],[w28,w151,w0,w2,w1,w3],[w28,w6,w0,w39,w2,w1,w3],[w28,w6,w0,w143,w1,w3],[w28,w6,w0,w2,w1,w3,w27],[w28,w6,w0,w2,w1,w3,w22],[w28,w5,w35,w0,w2,w1,w3],[w28,w5,w0,w182,w2,w1],[w28,w5,w0,w174,w2,w1,w3],[w28,w5,w0,w2,w1,w29,w3],[w28,w5,w0,w2,w1,w3,0xffffffffff003300],[w94,w13,w5,w4,w0,w2,w1,w3],[w94,w5,w4,w35,w0,w2,w1,w3],[w94,w5,w4,w0,w2,w1,w29,w3],[w94,w5,w4,w0,w2,w1,w3],[w72,w5,w4,w0,w2,w1,w3],[w72,w5,w4,w26,w2,w1,w3],[0xf0f00000fff0,w5,w4,w0,w2,w1,w3],[0xfaf00000faf0,w6,w4,w0,w2,w1,w3],[0xfcfc00000000,w21,w5,w0,w2,w1,w3],[w21,w25,w5,w0,w2,w3],[w21,w33,w5,w0,w2,w1,w3],[w21,w31,w5,w2,w1,w3],[w21,w13,w5,w2,w1,w3],[w21,w6,w0,w2,w1,w3],[w21,w5,w0,w8,w2,w3],[w21,w5,w0,w46,w2,w1,w3],[w21,w5,w0,w2,w1,w3,w7],[0xfcfcfcfcfcfc,w5,w0,w2,w1,w3],[w141,w5,w4,w0,w14,w2,w3,w7],[w25,w15,w5,w4,w0,w2,w3,w7],[w25,w15,w5,w0,w2,w3,w7],[w25,w13,w5,w4,w0,w2,w29,w3],[w25,w13,w5,w4,w0,w2,w3,w7],[w25,w13,w5,w4,w2,w1,w3,w22],[w25,w13,w5,w9,w2,w1,w3],[w25,w34,w5,w4,w0,w2,w3,w7],[w25,w5,w42,w4,w0,w2,w3,w7],[w25,w5,w88,w4,w0,w2,w3,w7],[w25,w5,w4,w0,w26,w2,w1,w3],[w25,w5,w4,w0,w116,w2,w1,w3],[w25,w5,w4,w0,w14,w3,w7],[w25,w5,w4,w0,w2,w29,w3],[w25,w5,w4,w0,w2,w64,w3],[w25,w5,w4,w0,w2,w3,w22,w7],[w25,w5,w4,w0,w2,w3,w7,w55],[w25,w5,w4,w26,w2,w1,w3],[w25,w5,w0,w9,w2,w3,w7],[w33,w15,w6,w0,w2,w1,w3],[w33,w6,w4,w0,w76,w1,w3],[w33,w6,w4,w0,w2,w3,w7],[w33,w6,w0,w9,w2,w1,w3],[w33,w5,w4,w0,w14,w2,w3,w7],[0xffff0000aa00,w6,w4,w0,w2,w1,w3],[w128,w31,w5,w4,w2,w1,w3],[w128,w6,w4,w0,w2,w1,w3],[0xffffffff0000,w5,w4,w0,w2,w3],[0xffffffff0000,w5,w4,w0,w2,w3,w7],[w113,w15,w0,w2,w1,w3],[w113,w13,w4,w0,w2,w1,w3],[w113,w4,w0,w2,w1,w3,w22],[w113,w0,w9,w2,w1,w3],[0xcc00cc00cccccc,w5,w4,w0,w14,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 518) (nx := stop_x_6) (decHints stop_P 2534 [0x95e00cfe9ee0bae3,0x5e004fe0b4e004fe,0x4e07e300e33e03e3,0xb1e07e908fe01e3,0xe06e3c000e47e0ae,0x6e3c775e0b2e012,0x110e01482df013e,0x80dfe80df3d0aa7e,0x4f9c26cf6cf2d2de,0x4f01102003311325,0xc6e2e80dfe80df25,0xdf6e2df1e39c0e29,0x234b662e20033d03,0xdf3203df322603df,0x3b231e60e2332ff2,0xd4f66220e2d2e23b,0x1a2dfaa0366222e6,0x7ab64b662eab00ea,0x220e63eab2e7660e,0xdf8e2df66ed2df66,0x64b662eab0066e03,0xa2f6bb0e6703dfab,0xfd0dffd0df63eab6,0xdbae347f0e6770e6,0xbae39e2be1bae9ce,0x5edb9e2be4de9ced,0x5edb4f0dfdbdb3e2,0xf6e90e23e950fae9,0x31e23e07e21e95b,0xe0b4e26e7ba0df03,0xe31e200700e22e72,0xe01e38e03e303009,0x8e04e3c0704e708f,0xe7000e74e0a5f06b,0x700e3222e3c66ab0,0x3eab1e72eab001e,0xe26e7660e0b1e23e,0x22e70073f030e0b0,0x302e7001e200700e,0x772e030e04e31e70,0x2e766033e01e74e0,0x74e0770e030e00e3,0xbab5e7ab3ab3001e,0xbeab2e703e32733a,0xe71e3cb3cb0e71e3,0x3becb3e73e3cbcb2,0xcbcb3e766cb31ea3,0xb0b339ecb0e701e3,0x72e02323005e7070,0x3f3e31e57e39e00e,0xe7099f662e0ce37,0x57f673e50e7c0df5,0x73f00b0b4e21e06,0xe0a5f2e08e2001e7,0x369f008e0c02fe27,0x2e0b31edb450df0b,0xe3c0edb1e8c0b1e3,0xe100e106f5e102,0xe04e95e0b0e0119e,0xe0b4e07e97e00e11,0x7be061f6e001fe29,0x8cd5f4e8c1e0b02e,0x70070e08e972e00e,0x52e73e50e72e4b0e,0x75e25e0b003edb0e,0x3e28c8c1e00e21e0,0x1e04e90e102e7007,0x3e8c0705e7ce011,0x95e0b1e0776e073e,0x2e7000e77e001fe,0x1e01181f114e06e1,0xe05e8c00e1001e7,0xb8c11ae27e03e8c,0xe081f4e04e20ba0f,0x6e0b2e264f07fe22,0x9d3f0afe94e0b3e0,0x10b8f11b3f6e04e,0x8cd8f007001146f0,0x11000e1000b0b08c,0x3e022f112e00e100,0xb3f117412df73e8c,0xb0e71e1780df1e01,0xe00e780df11001e0,0x80df0022f22f7e94,0xe22f2e7100780df7,0xb712df0b00a5f72,0x81f12e22f2e711,0x2f1e0146f0f2fb8f,0x71e04e22f61f5e2,0x1e0b70d8f00c8f,0x2e01137f11be06e1,0x108c19f0e070011,0x1101102000e122e3,0x22771130e20e36e2,0x20e1000b30b31221,0x9e0115e0f2f06b21,0xf110e0b4e3770b3f,0xe0b110e0b3e1d91d,0xf8e34e0b01007710,0xe322f22f1e133e2d,0x1919910e90e10e92,0x91016bf19114e919,0x9f1e1000b113018e,0x1ce011e010e03e1c,0xe02e33e8c116e01,0xb4e31e75e012e01,0xb10e0b2e32e0c1e,0xe704e0b01001e711,0x10e01e1d5f3e103,0x2f2df2e377ce014e,0x10e9110e90e32e13,0xe38e91001e71190e,0x12fbb3bb1e3bbbb2,0x8c010bbbb4e369f3,0x70ebb0eab0ebb02e,0x10224e321122e37,0x1102e755f6e20e1,0x376e0114e02e55f0,0xe680df3e3680df3,0x680df30e680df0e3,0x3310109b9b2e3bbf,0x92f0e9bcbcb2e9b0,0xe72e01e10e02e700,0x5edb0e34e0771e01,0x7e55f0e20e32e233,0x97e0b003e55f14e2,0xdfab30e01e73e0ae,0x3abab2e71e33e480,0x338eab3e703e3273,0xe20e33e9332e122,0x2001e73e26e93233,0xe71e3cb3cb0e733,0xcb4e73e3cbcb3e70,0xe0714e070100338e,0xe00e12e01e17e0b1,0xe08e0b000b0b0012,0x8c8c6e08c008c8c4,0xa03dfce308c8c0e0,0xf4e322f22f3e3133,0x6b1caf22f4e32e22,0xb0e22f0e91b5f191,0x5f6b6b76f6b3c1e6,0x5e0b3e0aedb3c6bf,0x2fe27e006f2e0ae2,0x81f73e0200702e70,0x776e072203e8c007,0xf3e00e26e0b1e200,0xee20037f19f3e0d8,0x97e010fe0bae00e7,0x9d3f91e04e0b006e,0x38e92e00e780df0e,0x5e004fe9ce44e0ae,0xe201fe89e49e07e4,0xb4e12126c2df02f,0x40018e03e1b1e06e,0xe3c02e1402df3e14,0xe0112e011018e02,0x10e3c62ea1e32a33,0xe3c0eab0e35eab01,0x8e32e200fe11eab1,0xe06e15e2de98edb,0x10e01ea00110011,0xe3be3b5e3001ea5e,0xf3308fe3b1e31e5b,0xcb3aa1e361e33a2d,0x339ecb1014e3c0e,0xdbf113003e10110e,0xd2df3e19e00e12e0,0x9e0115e01e100e16,0xbe98e27edb08fe1b,0x1e102e1001e27e1b,0xcd2df1146e0117e0,0x4e09e11e01e100e1,0x1b1edb1e27e94e1b,0xfcb2df0e0f08e24e,0xc0f07c2df0f0fd2,0xf0c0f1e012233113,0x444e11e42e1ae0f0,0xf113e41c2df00e5f,0x910e40e910e9111b,0x11e42e17a1df915e,0xec2df6b6b13f990e,0xe1b5f1167f113e4,0x1192e494abf41144,0x3e81e09e11cf9bf,0x10e0b0e07e0c01fe,0x1e700e4f0604e71,0x1e402edb40074e,0x3e93e2447e94c242,0xfb0df01fe018fe24,0xb9e91e025f8e01e,0x42e04ce041e05e,0xdfde003fbe003fe2,0x912e096f7e01e0c0,0xdf5bf760df96a1df,0xf7f90e42e6b1e760,0xb7f68f0003f2e19,0xfd9f760df1e01a7f,0x2e760df61f5e760d,0x74f04025f0058f0,0xe24e07e2406b1df0,0xbfc3f2e00e0b2e05,0xd9fee0a8fb21dfe,0xf011fedbae035f0e,0x58f3e0ce0b2e035,0x1e1b0df5e200e28e,0x8e0441e0403f47e0,0xe02e0b1e09e90044,0xb1df3bf3e06b1df4,0xe00efe9000e48e07,0xc2dfce047e06e49,0x3e02990cbf5598f0,0xf3e099221e040e04,0xe4b4f000e12e045,0x700e0f010177cf00,0xfd046e6b1100a5f,0xf7e6b006bb4f1e6b,0xe46b7cf3e6b25,0x411441130e2008cf,0x1df9909c6b044e5f,0x5e5209c01041397a,0x13e03e50045f9cf,0x22e05c1df3e0441e,0xe21e4001223e10e,0x200acf999c29c29c,0xc1df00440e00e40e,0x6b6b6e6cf336b008,0x3f6b42e6b1113f14,0xc9c2e6b6cf6cf6b5,0xb91cf6b6b9c0e6b9,0xe043e06bac1df2e6,0xf1e00e201e21e040,0xc2e29cf3e28cf07c,0xdf0a6e0ce1df07e3,0xb3b3b00220e0a7e1,0x1ea6e3c00a6e00b0,0xb557755b72df5a00,0x52ea50a552e050e8,0x52ea4b4b2e5b72df,0xdf0a5e26e70e53af,0xe00b0b220e0aaa2,0x5500a5e2aa1e00e2,0xcb84f553af50c2df,0xb0b70e02e75e3c1e,0xcb6cb0e72e3c0660,0x773ecb1e7cbcbbcf,0x45e00e102e81e200,0x2df076e01222e70e,0x7007ae0111e01187,0xe55e45e55e41e4b7,0x8e41e4b7e50efe43,0xdfe93e34e0ae34e5,0xe71e90e02e75e00,0xe00e74e9e7f996e0,0xe01e71e02e95e0b1,0x2e08e23e0b00fe2a,0x3d2df00fe27e0e7f,0x21fc1df20]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[0xfcfcfc00fcfcfc,w5,w0,w2,w1,w3],[w118,w5,w4,w0,w2,w3,w7],[0x50f050f00000000,w6,w4,w0,w2,w1,w3],[w65,w6,w4,w0,w8,w1,w3],[w65,w6,w4,w0,w2,w1,w3,w7],[w65,w6,w0,w2,w1,w32,w3],[w65,w4,w0,w2,w1,w10,w3],[w65,w4,w0,w2,w1,w3,w27],[0xa000a00aaaaaaaa,w4,w0,w2,w1,w3],[0xa0aaaaa0000aaaa,w13,w4,w0,w2,w1,w3],[0xc0c0c0c00000c0c,w5,w111,w2,w1,w3],[w15,w30,w6,w0,w2,w1,w3],[w15,w6,w4,w0,w2,w1,w3,w7],[w15,w6,w0,w8,w1,w3],[w15,w6,w0,w2,w1,w10,w3],[w15,w6,w0,w2,w1,w3,w27],[w15,w6,w0,w2,w1,w3,w7],[w15,w112,w0,w2,w1,w3],[w15,w5,w4,w0,w14,w2,w1,w3],[w15,w5,w4,w0,w2,w1,w23,w3],[w15,w5,w0,w8,w2,w3,w7],[w15,w5,w0,w76,w2,w1,w3],[w15,w5,w0,w46,w2,w1,w7],[w15,w5,w0,w14,w2,w1,w3],[w15,w5,w0,w14,w2,w1,w3,w7],[w15,w5,w0,w2,w1,w23,w3],[w15,w5,w0,w2,w1,w142,w3],[w15,w5,w0,w2,w1,w3,w60],[w15,w5,w111,w2,w1,w3],[w15,w5,w110,w2,w1,w3],[w15,w4,w0,w67,w2,w1,w3],[w15,w4,w0,w2,w1,w10,w3],[w15,w0,w67,w2,w1,w3],[w15,w0,w2,w1,w10,w3],[w127,w5,w9,w2,w1,w3],[w145,w5,w4,w0,w14,w2,w1,w3],[w31,w5,w56,w2,w1,w3],[w31,w5,w9,w2,w1,w3,w7],[0xf0f00000f0f0f00,w5,w4,w0,w2,w1,w23,w3],[w69,w6,w4,w0,w2,w1,w10,w3],[w69,w6,w4,w0,w2,w1,w3],[w69,w4,w0,w2,w1,w10,w3],[w78,w6,w0,w2,w1,w3],[w78,w5,w0,w2,w1,w3,w7],[w78,w5,w2,w1,w19,w3],[w78,w5,w2,w1,w3,w22],[w13,w6,w4,w0,w8,w1,w3],[w13,w6,w4,w0,w2,w1,w29,w3],[w13,w6,w4,w0,w2,w1,w10,w3],[w13,w6,w4,w0,w2,w1,w3,w7],[w13,w6,w4,w39,w2,w1,w3],[w13,w6,w4,w2,w1,w19,w3],[w13,w6,w4,w2,w1,w3,w22],[w13,w6,w0,w2,w1,w32,w3],[w13,w6,w9,w2,w1,w3],[w13,w112,w4,w0,w2,w1,w3],[w13,w5,w4,w0,w8,w2,w29,w3],[w13,w5,w4,w0,w8,w2,w3,w7],[w13,w5,w4,w0,w66,w2,w1,w3],[w13,w5,w4,w0,w14,w2,w1,w3],[w13,w5,w4,w0,w2,w180,w1,w3],[w13,w5,w4,w0,w2,w1,w23,w3],[w13,w5,w4,w0,w2,w1,w95,w3],[w13,w5,w4,w0,w2,w1,w3,w60],[w13,w5,w4,w8,w2,w1,w3,w22],[w13,w5,w35,w9,w2,w1,w3],[w13,w5,0xf0f00000ffff0000,w9,w2,w1,w3],[w13,w5,w56,w2,w1,w3],[w13,w5,w9,w8,w2,w1,w3],[w13,w5,w9,w2,w1,w29,w3],[w13,w5,w9,w2,w1,w3,w7],[w13,w4,w0,w67,w2,w1,w3],[w13,w4,w0,w2,w1,w10,w3],[w104,w6,w4,w0,w2,w1,w3],[0xf0f0f0f0f000000,w5,w4,w0,w2,w1,w3,w60],[w34,w6,w4,w0,w2,w1,w3],[w34,w6,w4,w0,w2,w1,w3,w7],[w34,w5,w4,w0,w8,w2,w3,w7],[w34,w5,w4,w0,w14,w2,w1,w3],[w34,w5,w9,w2,w1,w3],[w34,w5,w9,w2,w1,w3,w7],[0x330033003300ff00,w5,w4,w0,w2,w1,w3,w7],[w129,w5,w4,w0,w2,w1,w3,w7],[w79,w6,w4,w0,w8,w1,w3],[w79,w6,w4,w0,w2,w1,w3,w7],[w79,w4,w0,w2,w1,w10,w3],[w79,w4,w0,w2,w1,w3,w27],[0x5500550055005500,w4,w0,w2,w1,w3,w7,w55],[w30,w61,w6,w0,w2,w1,w3],[w30,w6,w4,w0,w8,w1,w3],[w30,w6,w4,w0,w2,w1,w36,w3],[w30,w6,w4,w0,w2,w1,w3,w7],[w30,w6,w153,w0,w2,w1,w3],[w30,w6,w0,w9,w2,w1,w3],[w30,w6,w0,w2,w1,w32,w3],[w30,w4,w0,w2,w1,w10,w3],[w30,w4,w0,w2,w1,w3,w27],[w181,w6,w4,w0,w2,w1,w3],[w81,w6,w4,w0,w2,w1,w3],[w81,w6,w4,w0,w2,w1,w3,w7],[0x77ff77ff00000000,w6,w4,w0,w2,w1,w3],[w80,w6,w4,w0,w8,w1,w3],[w80,w6,w4,w0,w2,w1,w3,w7],[w80,w4,w0,w2,w1,w10,w3],[w80,w4,w0,w2,w1,w3,w27],[w61,w6,w0,w2,w1,w3],[0xa0a0a0a0a0a0aaaa,w5,w4,w0,w2,w1,w3,w7],[w151,w4,w0,w2,w1,w3],[w151,w0,w56,w2,w1,w3],[w49,w6,w4,w0,w8,w1,w3],[w49,w6,w4,w0,w2,w1,w3,w7],[w49,w6,w0,w9,w2,w1,w3],[w49,w6,w0,w2,w1,w32,w3],[w49,w4,w0,w2,w1,w10,w3],[w49,w4,w0,w2,w1,w3,w27],[w146,w6,w4,w0,w2,w1,w3,w7],[w6,0xaa00ffffaa00aa00,w4,w0,w2,w1,w3],[w6,0xaf0faf0faa00aa00,w4,w0,w2,w1,w3],[w6,w156,w4,w0,w2,w1,w3],[w6,w42,w4,w0,w8,w1,w3],[w6,w42,w4,w0,w2,w1,w3,w7],[w6,w103,w0,w2,w1,w3],[w6,w88,w4,w0,w2,w1,w3,w7],[w6,w4,w0,w48,w2,w1,w3],[w6,w4,w0,w26,w2,w1,w3],[w6,w4,w0,w179,w2,w1,w3],[w6,w4,w0,w110,w2,w1,w3],[w6,w4,w0,0xf4fcf4fcf4fcf4fc,w2,w1,w3],[w6,w4,w0,w92,w2,w1,w3],[w6,w4,w0,w152,w2,w1,w3],[w6,w4,w0,0xf8f0f8f0f8f0f8f0,w2,w1,w3],[w6,w4,w0,w97,w2,w1,w3],[w6,w4,w0,w154,w2,w1,w3],[w6,w4,w0,w39,w8,w1,w3],[w6,w4,w0,w39,w2,w1,w3,w7],[w6,w4,w0,w116,w2,w1,w3],[w6,w4,w0,w8,w1,w3,w27],[w6,w4,w0,w8,w1,w3,w22],[w6,w4,w0,w8,w10,w3],[w6,w4,w0,w8,w3,w7],[w6,w4,w0,w76,w1,w3],[w6,w4,w0,w143,w1,w3],[w6,w4,w0,w114,w1,w3],[w6,w4,w0,w14,w1,w3],[w6,w4,w0,w14,w1,w3,w7],[w6,w4,w0,w2,w1,w58,w3],[w6,w4,w0,w2,w1,w176,w3],[w6,w4,w0,w2,w1,w155,w3],[w6,w4,w0,w2,w1,w29,w3],[w6,w4,w0,w2,w1,w185,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 518) (nx := stop_x_6) (decHints stop_P 3249 [0xf7e06e0b9e00cfe9,0x54b2e52e89e01d1d,0xd1df7d1df556d1df,0xe1311222e63e5005,0x177106e82df66000,0x1e3b006ccf162e76,0xf02b2e00d02b002b,0x2b662df2b1e0b62d,0xb0010100e2bd52df,0xf5e02becf00dcf02,0x52df692df0b0ad1d,0xfcf062df1592df1e,0x660e0bd1dfad1df3,0x11007e8b0e01e0b,0x2e3108b8b001e8b0,0xf3303df32e00e0b0,0xdf0e0dcf5e0ae2d,0x2eaf1ffcf3000e0d,0xa8b4e75f2df6a0df,0x7fcf2e5b0dfecf0e,0xe1b00fe44e0ae30e,0x4e10e02e79e000f,0x112e011fd1df116e,0x2fe0b9e007fe90,0xa70df62e3cca335e,0x1df00d0010111e3c,0x71e1df95f0e30aae,0x3b0eac0df0e1df2e,0xf3b212123b13b13b,0xd00d0bfe3b03e1d,0x1df2b2e05e1df3e0,0xdf03fe00e1df2b4e,0x2e30e02e30e06e1,0x1df30e00e30e030e,0x5e1df3e01e1df3fe,0xfa31e01e980df0e0,0xb2df60e3af4fbe1d,0xe1dfbc0df0e72e31,0x4eb90df4e1df8e7f,0x3b00220e70be1df0,0xf3000b0b3b13b13b,0x1df7e02e1df3be1d,0x8e1df9e1df2e06e,0xb9e007fe9000ea5e,0xe1df41415e002fe0,0x9212124141212123,0xf048e06e1df00b5e,0x7131306e43e05d1d,0xe47e0447e07e1df0,0x12245e040e046e06,0xf09e0df131300414,0xfd0f9e08d5e08e1d,0x2af45f004409e1d,0x3131e0414100228d,0xe42e0de1dfed8e01,0x4ae013131e01e400,0x9be07e0b1e07e94e,0x5e002fe0b9e00cfe,0x5e1ce1dfae100fe4,0x7e41e001fe1d5f,0xe0af30af35e03edb,0xe03323235e04edb1,0xe3b33b33b6637e23,0x3b3e232323238e21,0x7e01e0b22030e03b,0x33de00af0af30af3,0x33b37e0226e0de0b,0xf07fe03b3b33b33b,0x1df1e035e02e980d,0x9e1a2fe2f0f1dfee,0x81f0e103e5dae47c,0x7e41e04e103fae1,0xf1df2f1df00bb2df,0x19e08e85e0be1013,0x1e81e0223e8de2be,0xedb0df3e2002e800,0xe00e44e0c1f8ce21,0x1df0e699f663e012,0x3ea4e04e15e015f,0xaa6f1df1ea00110,0xf7e06632230e011e,0xe2df36f403df4f1d,0xdf0064e09f1df067,0xf000efc0df3e08f1,0xcecc02f7f1df99,0x1100eccbf1df3ecc,0xf9e0a0caf1dfa3e0,0xb0b009e9ee0cf1d,0x40e083e0b00ae0df,0x101e4be00e80e00e,0xe86e09e0bce007fe,0x3f5e1cf1df07fe17,0xf2b1e4ee81e06e1d,0xf3b222b2bccf152d,0xf3bdf1df3e3b302d,0x13b202df3e3bc62d,0x3b3b0e0ef1df0010,0x3b302df8e3b502df,0x2df00103bff1df1e,0x2dfdf1df01160,0x12dfb52df6613663,0x1ef1df01702df703,0x1df0aa802df00a00,0xdf135e70102dfff,0x2e3c312df111e0ed,0xd0df202df2e7118b,0x110e00e100110e0e,0xea5e032f110e0100,0x74af112e03a0df13,0xa0df302df0e18b0e,0x4e00e8b36630e713,0xf32f6b2e01104e8b,0x108b8b000e8b0032,0xf03e5d32f0e132e7,0xe13e32f1e01602d,0xa5f7812df702df0,0x4e32fd9f5e32f1e7,0xdf02e5d0e0502df0,0xdf99ce06e3ca0802,0x1df00100e74e9902,0xf1df00401b02dfdf,0xfcb2df2e0ac02dff,0x2df3e01d02df002d,0xe01e02df102dfdb,0xf2e04c2df01f02df,0x12df2e07c2df012d,0x2df71001212df001,0xe104e102e1411430,0xd5d3e10e017d2df0,0xf112df03e1b8f15,0xe11e468f0e40e0e,0x1df01e101e43e6b0,0x1f1df10116e6b0fd,0xfee142e6b01e44e0,0x102e1cd2df116d2d,0xae106f5e1402df4e,0xe95e81e03e11d1d,0xe0b02df0e01f02df,0xbe7f0b0b1010e90,0x991012e0502df00b,0xe00e958f4e91d1df,0xc02df1e040212df1,0x13e00e17d2df0e10,0x7f2e146f11602df1,0x2dfb4fb02df3e1a,0xe49d2df8e40e0f0d,0x9a0df802df441e01,0x41e9a0dfd8f9a0df,0x7cfc02df3e46b1df,0x400fd0e02df10f4,0xb0412df322301e4,0x4e0712df06b7e01e,0x32231e07700412df,0x2df664f1df6e04af,0xf3e0812df06b001e,0xc0df4e04af00512d,0xb00115e3c07000e8,0xf13e7001f82df0b0,0x11a12df13c3cb12d,0xf0df912df0e7118b,0x3661010c12df0e09,0xf11001101be03e13,0xa1e0112e011f12d,0xd12df010a022df0e,0xfd12df00a00e12df,0xdf0bb2df3e0a122d,0x2dfce101222dfe12,0xe1f12df4e108e14d,0x4e17b1dfae137f5,0x1e03e85d2df8e81e,0xa0df8a0df022df88,0x83bf81e8a0df19f8,0xdfb2f88cf122df3e,0xe4040070f0222,0xdf414e2422df12e2,0x2b8e3b0e2b0e2522,0x2e2b252df2b762df,0x22a22df26221213b,0xdf0e22b3e3b2b5af,0xdf23360c10c12722,0xe2df0e32822df722,0x7e2603df232e2039,0x2332dd2df3503df3,0x2df223b3b231e60e,0x5f66220e2d0e2a2,0x2e3c1e66f2df62ea,0xe65af65e3c660ea2,0x600cd0df1000e3c3,0xe6aa116442df6626,0x2e8b090df6142df1,0xf0e6c22df2e76633,0xe2032df2bcb232d,0x2df0042df2bc22df,0xd22df1eab00ccff5,0x62b2b1eabd62dfab,0xdfab6abab4a0dfab,0x2b232df2babab332,0xeab0e1df132df14f,0x2df7f2dfabe22df3,0xf36366066142df2a,0x242df26480dfd22d,0xe6f22dfe22df36bb,0x3262a2df1e62ea32,0xe6032dfa64e70e63,0xe6542df660e25e70,0xe70e61ea06ea2df2,0x32dfaaa8f0ea0e63,0xe62eab001e8b3e61,0xb0e636642df66220,0x31e6abab0e8b0e6a,0xdf6342df66222e63,0xb703dfab3e606be2,0x61e1df63302e61ea,0xdf60eab332df0eab,0xe6330e64a0df4a0,0xf60ea442df1e615f,0xdfa0e8b1e3667f2d,0x66222e60e73e6232,0x706092df2e601133,0x766dbf62e762e12e,0x10366223e6532df7,0x6ab0e639eab16601,0xdf0eab62e1df62cf,0xbf32df21eab632,0x6832df732df40f63,0xf2e6011032e6334e,0xa64e7612e306192d,0xe2b220e6a32df2e,0x262e2dd0df261e3b,0xb862df2b1e2e62df,0x21213b2e2ba32df2,0xbd32df22e32df262,0xb2b32df222b4e3b2,0xf123661610892dfd,0x360e32c32dfb32d,0x1e23663632e20edb,0x2e32df223b3b30e6,0x2eaf3f66220e2d0e,0xd32df65e3c64e766,0xe34a2df3e30e73e6,0x42df331ae33b2df6,0x16170e3442df2e33,0x42df090df2ea717,0xfa2e2b0df0e090df,0xfcb0dfa090df242d,0xedbce3130310cb0d,0x8e27e19e2be1de9c,0xfaf85e2be88e25e1,0x2b362df4e2b9e28,0xbb2b2ebb20fbb2b0,0xb2bab2b1ebb072df,0xbb42dfbb0e2b4bfb,0xdf2b2ba42df2bbbb,0xbb742df3ebb2b942,0x742df3c42dfabb9f,0x950df8e0cbb842df,0x1ea03fa2df0950df,0xea733e7d42df7bf3,0x5f0df942dfaac3f1,0xfbb30d50dfbb4e0c,0xebb33e8b1ebb6b2d,0xe38b8bbbbb2e8b30,0x9b32ebb303ee2df4,0x42df1ebb3d42df66,0xbbbb0eec0df0ebbb,0xf0df2eaa3fc42df3,0x77932df2e7ef2dfa,0xe4b0dfa42df0ea8b,0xf0e7c42df190dfa2,0xe42df3f42df6b22d,0x75e3c0e63eabb20f,0x1e72ecb01660e02e,0x60115e3c65e13ecb,0x2df3c62e7007601e,0xdd2df11e32a33615,0xdf023f00a0117e3c,0xdf0e30e8b110a292,0x22124e2bef0df252,0x22b5e3b0e2b0e22b,0x2b2b4e3b4e2272df,0xdf1223b452df1e3b,0xf3317e32552df452,0xf6e36a2df6e30e2d,0xea71717174e35b2d,0xb0df0edc652dfdc2,0xf122adc752dfa2e3,0xdf16e32952df852d,0xe3117b2df10e32e2,0x717170e18b1e3211,0xa10071010072ea71,0xf18e3580dfc52dfa,0xe332f32f10e34e2d,0x1cc2ea8b8b1e1012,0xa11cca11cc16b16b,0x2110111bf101e6da,0x114e011003b3b02,0x12e010e02e33ea0,0x112e03e70e01ea5e,0x14e010e01e1ce1df,0xe2df1129e0caaee0,0xb8b1e1010e33ea39,0xbaa10c10c2ea8,0x3b3b1ea1ea1df101,0x32e7ae2df13304e7,0xd007ea8b1e322ea,0xfd52df110a392df0,0x14e7ae52df0e1d0d,0xb23112113e7be2df,0x101000e717170e18,0x77f0dff52df1ea07,0x12e32e760e11e35e,0x1000e7662ea60e10,0x700e73b3b1ea0710,0xde2df0e7ce2df11e,0xfa0e08ea8b2122e7,0xf110a492df023f23,0x3a262dfdf0df162d,0x8b0e13e7ee2df14e,0xa07101000e7170e1,0x2b00bf0df362df1e,0xf2df06001010e0,0xb6e3b00b1ffe2df0,0xf162df5e0202df02,0x62df00ccfe9f962d,0x771f262df1003604,0xe30562df462df171,0x10e30e1333f2df14,0x72ea72ea8b0e10,0x2df3b3b4ecc07101,0xcb6ecffe2df5afd3,0x2b0ecb6cbcb6a0df,0xdfab232df2ba42df,0xecb4e1df7a2df232,0xdf0962df022b22b1,0xecb372df3ecb912,0x12b2b0ecb0772df6,0xdf2b0e0172df0010,0xdfae3b532df2b962,0xdf3e3b302df3b302,0xe6e32df64e3b472,0xcf2b0f2df60a22df,0x2b6b42df2b5e500d,0xf3b8a2df20332df6,0x2b1e61e50e3b5e1d,0xf05f1df663e3b2b2,0xd1df55ef1df0172d,0xf772df6f62df1e54,0x2df22b32df6f6f38,0x500ad1df462df072,0xf26f372df742df2e,0xdf572dfe42dfe22d,0x632df732df42f772,0x3b6e1df3b9a2df20,0xf266f2452df1e50e,0x72df2e022bd2852d,0x2df06af0ff1df004,0xc0e56d1df3e500d1,0xdfa4cf4cf1e72e3,0xdf22e73e5bb0dfbb,0xe2a2aa7e1dfaaa2,0xea2e0a0a01ea1e5,0xfe30e5b72df9e5,0x3b3302fe3b3e31e5,0xf282dfa6e04b12fe,0x382df1afe3b0eaea,0x822df22c32df0e3b,0xe20f0bd1df562df0,0x2df3e520f20f43f0,0xf22dfdaf682df84,0x8e1df3e1dfba2df2,0x50e2fc1df2352df2,0x2df0244f2552df1e,0x782df2e02f1df058,0x54b4b9e500102df0,0x32df43f882df20f5,0x2df559e1dfca2df8,0xf0e05a82df2cd295,0x98f0e5e12df0982d,0xdf33553af53af6e5,0x9b9b2e30e9b331f2,0x9b3da2df432df1e3,0x101e320b2df339b,0x72df0e9b5cf9b9b1,0xb792df32e9b04cf9,0xe30e20e39b9b69b9,0xe8b0e20e32e23321,0x8b8ba72df8b0e27,0x2e30011004e8b0e2,0x1e31e035f2df2e0,0xdc72df0e0b62df5e,0x1ac5f592dfa13e00,0xe021211e06363001,0xdfd72df0e0c62df7,0xb2e30e01ea3e0e72,0x2df6e2603df23113,0x30e20e32e233236f,0xca12e23edb2e0c0e,0xc49f0]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w6,w4,w0,w2,w1,w177,w3],[w6,w4,w0,w2,w1,w36,w3],[w6,w4,w0,w2,w1,w157,w3],[w6,w4,w0,w2,w1,w73,w10,w3],[w6,w4,w0,w2,w1,w73,w3],[w6,w4,w0,w2,w1,w96,w3],[w6,w4,w0,w2,w1,w10,w3,w22],[w6,w4,w0,w2,w1,w64,w3],[w6,w4,w0,w2,w1,w19,w3,w27],[w6,w4,w0,w2,w1,w150,w3],[w6,w4,w0,w2,w1,w3,w178],[w6,w4,w0,w2,w1,w3,w121],[w6,w4,w0,w2,w1,w3,w184],[w6,w4,w0,w2,w1,w3,0xffffffff88008800],[w6,w4,w0,w2,w1,w3,w27,w7],[w6,w4,w0,w2,w1,w3,w22,w7],[w6,w4,w0,w2,w1,w3,0xfffffffffaf0faf0],[w6,w4,w0,w2,w1,w3,w7,w43],[w6,w4,w0,w2,w1,w3,w7,w55],[w6,w4,w0,w2,w1,w3,w43],[w6,w4,w0,w2,w1,w3,w55],[w6,w4,w0,w2,w19,w3,w7],[w6,w4,w48,w2,w1,w3],[w6,w4,w26,w2,w1,w3],[w6,w0,w56,w2,w1,w3],[w6,w0,w39,w2,w1,w32,w3],[w6,w0,w9,w8,w1,w3],[w6,w0,w9,w2,w1,w10,w3],[w6,w0,w9,w2,w1,w3,w27],[w6,w0,w9,w2,w1,w3,w7],[w6,w0,w2,w1,w117,w3],[w6,w0,w2,w1,w32,w3,w27],[w6,w0,w2,w1,w32,w3,w22],[w112,w4,w0,w2,w1,w3,w22],[w112,w0,w9,w2,w1,w3],[0xaaaaaaaaaaaa0000,w5,w4,w0,w2,w1,w3,w55],[0xaaaaaaaaaaaaa0a0,w5,w4,w0,w2,w1,w3,w7],[w5,0xcc00cc00cc000000,w4,w0,w14,w2,w1,w3],[w5,0xcccc0000cccccc00,w4,w0,w2,w1,w23,w3],[w5,w42,w4,w0,w8,w2,w3,w7],[w5,w42,w4,w0,w14,w2,w1,w3],[w5,w42,w4,w0,w2,w1,w23,w3],[w5,w42,w4,w0,w2,w1,w3,w60],[w5,w126,w4,w0,w2,w1,w23,w3],[w5,0xcccccccccc000000,w4,w0,w2,w1,w3,w60],[w5,w88,w4,w0,w8,w2,w3,w7],[w5,w88,w4,w0,w14,w2,w1,w3],[w5,w4,w119,w0,w2,w1,w3],[w5,w4,w119,w0,w2,w1,w3,w7],[w5,w4,w132,w0,w2,w1,w3],[w5,w4,w132,w26,w2,w1,w3],[w5,w4,w35,w0,w2,w1,w29,w3],[w5,w4,w35,w0,w2,w1,w95,w3],[w5,w4,w35,w0,w2,w1,w3,w7],[w5,w4,w35,w2,w1,w19,w3],[w5,w4,w35,w2,w1,w3,w22],[w5,w4,0xf0f00000fcfc0000,w26,w2,w1,w3],[w5,w4,w0,w57,w2,w1,w23,w3],[w5,w4,w0,w182,w2,w1],[w5,w4,w0,w175,w2,w7],[w5,w4,w0,w8,w2,w29,w3],[w5,w4,w0,w8,w2,w64,w3],[w5,w4,w0,w8,w2,w3,w22,w7],[w5,w4,w0,w8,w2,w3,w7,w55],[w5,w4,w0,0xff000000ff000f00,w2,w1,w3],[w5,w4,w0,0xff000000ff00cc00,w2,w1,w3],[w5,w4,w0,w76,w2,w3,w7],[w5,w4,w0,w66,w2,w1,w29,w3],[w5,w4,w0,w66,w2,w1,w3],[w5,w4,w0,w91,w2,w1,w64,w3],[w5,w4,w0,w91,w2,w1,w3],[w5,w4,w0,w114,w2,w3,w7],[w5,w4,w0,0xff00f000ff00ff00,w2,w1,w3],[w5,w4,w0,w14,w2,0xfff0fff0fff0f0f0,w1,w3],[w5,w4,w0,w14,w2,w1,w3,w22],[w5,w4,w0,w14,w2,w1,w3,w55],[w5,w4,w0,w14,w2,w19,w3,w7],[w5,w4,w0,w130,w2,w1,w3,w7],[w5,w4,w0,w102,w2,w1,w3],[w5,w4,w0,w102,w2,w1,w3,w7],[w5,w4,w0,w2,w180,w1,w3],[w5,w4,w0,w2,0xffccccccff000000,w1,w3],[w5,w4,w0,w2,w1,w147,w3],[w5,w4,w0,w2,w1,w23,0xfffff0f0fffffff0,w3],[w5,w4,w0,w2,w1,w23,w3,w22],[w5,w4,w0,w2,w1,0xffff0f00ffff0000,w3],[w5,w4,w0,w2,w1,0xffff3300ffffff00,w3],[w5,w4,w0,w2,w1,w95,w3],[w5,w4,w0,w2,w1,0xffffff00ffff3300,w3],[w5,w4,w0,w2,w1,0xffffff00fffff000,w3],[w5,w4,w0,w2,w1,w3,w22,w60],[w5,w4,w0,w2,w1,w3,w60,0xfffffffffff0f0f0],[w5,w4,w0,w2,w1,w3,0xffffffffff003300],[w5,w4,w0,w2,w1,w3,0xffffffffff00f000],[w5,w4,w0,w2,w23,w3,w7],[w5,w4,w0,w2,0xfffff0ffffff0000,w3],[w5,w4,w68,w2,w1,w3,w7],[w5,w4,w26,w8,w2,w1,w3],[w5,w4,w26,w2,w1,w3,w7],[w5,w35,w0,w2,w1,w32,w3],[w5,w35,w9,w2,w1,w3],[w5,w0,w182,w56,w2,w1],[w5,w0,w56,w2,w1,w3,w7],[w5,w0,0xf0f0fcfcfcfcfcfc,w2,w1,w3],[w5,w0,0xf0fcfcfcf0fcfcfc,w2,w1,w3],[w5,w0,0xfcfcfcfc0000fcfc,w2,w1,w3],[w5,w0,0xfcfcfcfcf0f0fcfc,w2,w1,w3],[w5,w0,w9,w8,w2,w3,w7],[w5,w0,w9,w76,w2,w1,w3],[w5,w0,w9,w46,w2,w1,w7],[w5,w0,w9,w14,w2,w1,w3],[w5,w0,w9,w14,w2,w1,w3,w7],[w5,w0,w9,w2,w1,w23,w3],[w5,w0,w9,w2,w1,w142,w3],[w5,w0,w9,w2,w1,w3,w60],[w5,w0,w2,w1,w117,w3,w7],[w5,w0,w2,w1,w29,w32,w3],[w5,w57,w9,w2,w1,w3],[w5,w111,w9,w2,w1,w3],[w5,w111,0xfcfcfcfcfffffcfc,w2,w1,w3],[w5,w56,w2,w1,w19,w3],[w5,0xf0fff0ff00000000,w9,w2,w1,w3],[0xcccc8800cccc8800,w4,w0,w2,w1,w10,w3],[w42,w4,w0,w67,w2,w1,w3],[w42,w4,w0,w2,w1,w10,w3],[w4,w0,w39,w2,w1,w10,w3],[w4,w0,w39,w2,w1,w3,w27],[w4,w0,w67,w2,w1,w3,w22],[w4,w0,w2,w1,w73,w10,w3],[w4,w0,w2,w1,w10,w150,w3],[w4,w0,w2,w1,w10,w3,w27],[w4,w0,w2,w1,w10,w3,w22],[w4,w0,w2,w1,w10,w3,w43],[w4,w0,w2,w1,w109,w3,w7,w55],[w0,w9,w67,w2,w1,w3],[w0,w9,w2,w1,w10,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 518) (nx := stop_x_6) (decHints stop_P 2366 [0xabab4e701e71eab3,0x3beab2ea03e32a33,0xb703dfab695f95f3,0xdf0eab08f2df60ea,0xae1dfea2df34f7f2,0x48f122b2df21abab,0x62dfabab1010aa23,0x480df480df0eabd,0x33e63e3001ea4eab,0xe30e2332362e21e,0x2df22101030e60e2,0xf13e2dd0df60e2e6,0x3037659f6a2892d,0x9bbbd90dff62df66,0x2e72ebb0ed90df66,0xb5eabbbb1e7af2df,0xbbb2e30ebb3669eb,0x3fa2df3ef2df0e3b,0xa1e3bbbb6b2dfbb3,0xbb072dfbbbb1010a,0xa2ebb020ff72df0e,0x72df10636376001e,0x3df2320e36117011,0xe30e23321e32280,0xb3b10101132330e2,0x82df0e2272df223,0xaa2001ea3e2182df,0x10106282df1036,0x103e602e8b1e011,0x7332ea3e04b10e01,0x3e700e71e30ecb0e,0x33becb3e73e3cbcb,0xfaea8b6e7303df11,0x692df4ee90df662d,0xf10e30ea0592dfaa,0xea0c0c0ea4e3503d,0xb0df762df2ea1e34,0xe76110ea0c0c02e6,0x6604e6862df8ea66,0x6682df372df630ea,0xdf472df10e036770,0x62e76112e0700782,0x2e6962df1ea662e1,0x72df6f42df0e7110,0x9b9b704b6882df5,0xd82df0982df6af10,0xfcb0e6fcf0e60070,0x6cb6be1df1e6c42d,0xcb772dfcb610101e,0x1169b62ecb04b62e,0x12e01e11e0611300,0x1e011c82df10e00e,0xa00aa9e00b0b001,0xe0a82df1e0382df0,0xf3317e30aa0e0aa1,0xf6e38b2df6e3903d,0x171e580df4e39b2d,0xf0ebcb92dfbc2ea7,0x3abcc92dfa2e580d,0x32f6e3b03df3319e,0x2f4e32e32f4e332f,0xecc167f16b1e6d3,0xe6bd92df6b0e32f,0x1e0a6be92dfa2e6d,0x3a2df33e0114e203,0x402df2e0ae20aa3,0xe8b04e60002fe27e,0x5e08b0bf1df62e01,0xdf9e3b1066005e8b,0x2e08a2df3e00e2a0,0x2df56f7a2df942df,0xe3b502dfbe3b0013,0xe3b9a2dfde3b35fa,0xe073f0304e61e00,0xe00e20691f6d42df,0x200702df06f1df63,0x3e00d60e28a2df5e,0x5e71e60e76d6f6a3,0x6a12df1e701e70e6,0x604e67a2df3e6ebf,0x6363000b0b220e76,0xf3e0802df3e00e20,0xdf5e200f12df022d,0xba2dfca2df2e29a2,0x2e00e0b4e00ea5e2,0xa70df0c1b2df2e0c,0xe02ecc08fe0a70df,0xb0e68b61ecc1e033,0x60af1df2e68b0e6c,0xb660335e6cbcb8b6,0xe063630011333e6c,0xdf003e8bcf1df8b2,0x3e8b1e011e00ea70,0x1e71e02e95e0b1e0,0x8e23e0b00fe2ae0,0xb00fe27e0902df2e,0x2422df2352df33e0,0x2552df2452df1221,0x5c2df12522df2e,0x210e2006c2df12e2,0x2e2952df852df10e,0xf3e11e02e12422df,0x19e0113e0114d2d,0x1084e08c2df5d2df,0xf16d6d1e10bb2df0,0xe465f1e10e4116b,0xe5f3c2df01e43e1,0x6d3e10e414411e40,0x5f2e10e411caf16d,0x9116b6b411440e16,0x16b2e49913f1d2df,0x7d2df65f40e1abf1,0xcb2df0112e07c2df,0x9d2df0f0f08d2df0,0xb2df40884e08c2df,0x3e0110065f114e0d,0x3a0df3a0df1e81e4,0x94e10e4be1b4b3f1,0x9440e93e1445e6b3,0x2df6b2e92e44e6b1,0xe2ae11e079f010bd,0x9e41e27e4de9de4c,0x5e511fe41e4b3e5,0xd1dfae0c62df00b0,0xdf2db221211e0402,0x3d23d212e90e2272,0xf1e044e80df222e9,0xd1df06af0400472d,0x3e0872df07131308,0x313447e0442e02e4,0xd3e42e2a72df22b1,0x57447e22e40223d3,0x5442e5be455b72df,0x10d72df0e50c2df5,0xdf1313c0f05c1df0,0x21213e0e72df0052,0x82dfa1f9e0c0f3e0,0xe3d23d12140df0,0xdf22b131354f2acf,0xd3d0e20e3d2e2182,0x9e254f10103d0e23,0xe83e0382df00be3f,0x2e11e03d1df0409,0x114e04e43e0482df,0xdf010582df1e47e0,0x10982df1e010782,0xc2f04400a0a82df,0x7c1df2e2440b82df,0xc82df02e180f217f,0xf88e0115e03e13e0,0xf8c1df2e0440d82d,0xe09e95e0b00dd0c4,0xe23d3d3e94edb229,0x3e11e09e22e903d0,0x79f104e84e07e100,0xe44e07e1003e16e0,0x2d4e22d21e2d1e24,0x1e2e80df4e21010,0xe0221211e013131e,0xd1e22e08c2dff0f7,0x4e20e402e20e41e2,0x5e41e013131e02e4,0x20014e01002e44e0,0xb1e09e2ae92edb1e,0xad2df558e0ae85e0,0xc2df2e500aade1df,0xb00fe49e05e4ae52,0xdf75f75fbe000fe1,0xe75f89f75f75fa92,0xdf7e86e1b880e1b1,0xc2df07f89c1df9c2,0x90e4946b6bb0f6ba,0xf6b2b1394e140df9,0x91490e3d2e6bd92d,0x10d1df1993d2e6b1,0x2d2df1e6b0e99bf9,0x1b6bdc2df1e6b46b,0xaa0dfaa0dfe92df4,0x441b441eaa0dff5f,0xc1dfdc2df7e46e1b,0xb53f6bfc2dfe1f4a,0x5e0131391e4946b6,0xf65f40e07e41e011,0x5f2eb70df104e465,0xdfb70df103e5d2e6,0x65f2eb70dff2fb70,0xe0d2f8d2df00e13e,0xb7f65f65f104e5d1,0xe5d0441e04e65f,0x7e88e2ee1409d2df,0xe803e202fe89e2,0x83e08000e22e0b1e,0xe401fe21e82e08,0x6e19e09e48e0ae10,0xe05e18e0ae102fe2,0xfe21e002fe26e1d,0xa02df6e06e28e0b0,0xe18e08e104fe27e0,0xf00b06fe26e1be05,0x2df2e01e90e09a2d,0xf048e200122df0c0,0x2e990df223e07d1d,0x8e85e42e0aa2df0,0xe403e21e47e01e4,0xe00e401e81e04400,0x2ea90df2245e040,0xf1df3e022e0ba2df,0x82f7e2e02df0e013,0xf0080ca2df01f9e2,0x93f9cf00440222d,0xe00e2013133e282f,0x2df9dae200012df2,0x5e00e2013138e2ad,0x2e0b3e24e4be22e8,0xdf3e0212df1e00e2,0xf0b0b0004fe21c12,0xe41e95e0ee0bbe0d,0xee0b1f0df010e07,0x2e5d8e17e40e13e,0xfe82e5d9e1c9f0e1,0xe15e81e04e80cf00,0xfe26e1be0ae18e08,0xe1be05e18e08e102,0x8ce012fedb14fe26,0xfb001fe49e09e47e,0xe01e47e03e400ee4,0x3663637e20360e31,0x2d2e23b3b30e61e2,0xf2df0e397f66220e,0x331e238e21edb032,0xdf0e31e2330af0af,0x2803df232e2033f2,0xe23266622df6631e,0xe2d2e23b3b332330,0xe00e6002e6003220,0xe4f064e0312df060,0xf066f9f6ce2df5e0,0x7f66001160e00f2d,0x7664e7660ea2e8b7,0x2df6001e7de2df0e,0x23231e00e73e6fe,0x77412df0412df2e,0x1dff03df7e03e0b0,0x103df02323bbbbee,0xed90df6ebb4f1df0,0x69b87fbbbb73ebb0,0x687fbf2df9f2df0e,0x2df06060e03e61e0,0x3e04b6001162e051,0x3df8bf0e6e4f606,0x6cb6fe1df66aaf60,0x1ecb6b12df660a4e,0x334e66a0df6a0df6,0xf2dfa6bcf6cb0e60,0x3231e0331e601e6a,0x4af0e08f1df0e02,0x3e00e9c0df2e04af,0x636f6df2df1e07,0xf1df4e6cb60f1df6,0xf61ecb6322df6607,0xb04b2e60e0df0e0d,0x9f2df6bcf6cb62ec,0xcb0df69b1e6bf2df,0x1e0cd0df4f2df100,0x7fe2712dfce02edb,0x8e27e07e0b4e00b0,0x812df2e09f1df2e0,0x2eba0df04fe27e0,0x6f6f03df1e073f5e,0x6b]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ stop_d_7_3)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 stop_l_7_3)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 586 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[0xaaaa,w12,w4,w0,w2,w1,w3],[0xcccc,w5,w4,w0,w2,w1,w3,w7],[w18,w11,w5,w4,w0,w2,w1,w3],[w18,w5,w4,w0,w2,w1,w3],[w18,w5,w4,w0,w2,w1,w3,w7],[w77,w11,w5,w4,w0,w2,w1,w3],[w77,w5,w4,w0,w2,w1,w3],[w40,w6,w4,w0,w2,w1,w3],[0xcc00cc00,w11,w5,w4,w0,w2,w1,w3],[w41,w11,w5,w4,w0,w2,w1,w3],[w41,w75,w5,w4,w0,w2,w1,w3],[w41,w12,w4,w0,w2,w1,w3],[w41,w25,w5,w4,w0,w2,w1,w3],[w41,w6,w4,w0,w2,w1,w3],[w41,w5,w4,w0,w8,w2,w1,w3],[w41,w5,w4,w0,w2,w1,w3,w7],[w11,w12,w4,w0,w2,w1,w3],[w11,w28,w5,w4,w0,w2,w1,w3],[w11,w28,w5,w0,w2,w1,w3],[w11,w33,w5,w4,w0,w2,w1],[w11,w33,w5,w4,w0,w2,w1,w3],[w11,w15,w5,w4,w0,w2,w1,w3],[w11,w15,w5,w0,w2,w1,w3],[w11,w31,w5,w4,w0,w1,w3],[w11,w13,w5,w4,w0,w2,w1,w3],[w11,w5,w42,w4,w0,w2,w1,w3],[w11,w5,w126,w4,w0,w2,w1,w3],[w11,w5,w4,w0,w57,w2,w1,w3],[w11,w5,w4,w0,w46,w1,w3],[w11,w5,w4,w0,w2,w1,w23,w3],[w11,w5,w4,w0,w2,w1,w19,w3],[w11,w5,w4,w0,w2,w1,w3,w22],[w11,w5,w4,w0,w2,w1,w3,w7],[w11,w5,w4,w0,w2,w1,w7],[w11,w5,w0,w9,w2,w1,w3],[w11,w5,w0,w2,w1,w32,w3],[w75,w33,w5,w4,w0,w2,w3],[w75,w15,w5,w0,w2,w1,w3],[w75,w13,w5,w4,w0,w2,w1,w3],[w75,w5,w42,w4,w0,w2,w1,w3],[w75,w5,w4,w0,w2,w1,w3,w22],[w75,w5,w4,w0,w2,w19,w3],[w75,w5,w0,w9,w2,w1,w3],[0xfffff0f0,w5,w4,w0,w2,w1,w3],[0xa0a00000a0a,w12,w4,w0,w2,w1,w3],[w115,w5,w0,w2,w1,w19,w3],[w115,w5,w0,w2,w1,w3],[0xf0000000f00,w5,w4,w0,w2,w1,w3],[0xf0f00000000,w5,w4,w0,w2,w1,w3],[0x888800008888,w12,w4,w0,w2,w1,w3],[w47,w12,w4,w0,w2,w1,w3],[w47,w6,w4,w0,w2,w1,w3],[w47,w4,w0,w2,w1,w3],[0xaaaa00000000,w12,w4,w0,w2,w1,w3],[w12,w28,w4,w0,w2,w1,w3],[w12,w28,w0,w2,w1,w3],[w12,w33,w4,w0,w2,w1,w3],[w12,w15,w4,w0,w2,w1,w3],[w12,w15,w0,w2,w1,w3],[w12,w31,w4,w0,w2,w1,w3],[w12,w13,w4,w0,w2,w1,w3],[w12,w173,w4,w0,w2,w1,w3],[w12,w42,w4,w0,w2,w1,w3],[w12,w4,w0,w46,w2,w1,w3],[w12,w4,w0,w2,w1,w19,w3],[w12,w4,w0,w2,w1,w3,w22],[w12,w4,w0,w2,w1,w3,w7],[w12,w0,w9,w2,w1,w3],[w12,w0,w2,w1,w32,w3],[0xaaaaaaaaaaaa,w4,w0,w2,w1,w3],[w28,w33,w5,w0,w2,w1,w3],[w28,w31,w5,w0,w2,w1,w3],[w28,w13,w5,w0,w2,w1,w3],[w28,w6,w4,w0,w2,w1,w3],[w28,w6,w0,w2,w1,w3],[w28,w5,w4,w0,w2,w1,w3,w7],[w28,w5,w0,w56,w2,w1,w3],[w28,w5,w0,w143,w2,w1,w3],[w28,w5,w0,w46,w2,w1,w3],[w28,w5,w0,w2,w1,0xffff333300000000,w3],[w28,w5,w0,w2,w1,w19,w3],[w28,w5,w0,w2,w1,w3,0xffffffff0000cccc],[w28,w5,w0,w2,w1,w3,w22],[w28,w5,w0,w2,w1,w3,w7],[0xcccccccccccc,w5,w0,w2,w1,w3],[w21,w5,w0,w2,w1,w3],[w141,w5,w4,w0,w2,w1,w3],[w25,w15,w5,w4,w0,w2,w1,w3],[w25,w15,w5,w0,w2,w1,w3],[w25,w13,w5,w4,w0,w2,w1,w3],[w25,w5,w42,w4,w0,w2,w1,w3],[w25,w5,w4,w0,w2,w1,w3,w22],[w25,w5,w4,w0,w2,w3,w7],[w25,w5,w0,w9,w2,w1,w3],[w33,w15,w5,w0,w2,w1,w3],[w33,w6,w4,w0,w2,w1,w3],[w33,w5,w4,w0,w76,w2,w1,w3],[w33,w5,w4,w0,w46,w2,w1],[w33,w5,w4,w0,w2,w1,w3,w7],[w33,w5,w4,w0,w2,w3,w7],[w33,w5,w0,w9,w2,w1,w3],[w33,w5,w0,w2,w1,w32,w3],[w128,w5,w4,w0,w2,w1,w3],[w113,w4,w0,w2,w1,w3],[0xcccccc00cccccc,w5,w0,w2,w1,w3],[0xffffff00000000,w5,w4,w0,w2,w1,w3],[w65,w6,w4,w0,w2,w1,w3],[w15,w6,w4,w0,w2,w1,w3],[w15,w6,w0,w2,w1,w3],[w15,w5,w4,w0,w2,w1,w3,w7],[w15,w5,w0,w8,w2,w1,w3],[w15,w5,w0,w46,w2,w1,w3],[w15,w5,w0,w2,w140,w1,w3],[w15,w5,w0,w2,w1,w3,w7],[w127,w5,w4,w0,w2,w1,w3],[w31,w5,w4,w0,w2,w1,w3,w7],[w31,w5,w4,w2,w1,w19,w3],[w31,w5,w4,w2,w1,w3,w22],[w31,w5,w0,w2,w1,w32,w3],[w31,w5,w9,w2,w1,w3],[w82,w5,w4,w0,w2,w3,w7],[w78,w5,w0,w2,w1,w3],[w13,w6,w4,w0,w2,w1,w3],[w13,w5,w4,w35,w0,w2,w1,w3],[w13,w5,w4,0xf0f00000ffff0000,w0,w2,w1,w3],[w13,w5,w4,w0,w8,w2,w1,w3],[w13,w5,w4,w0,w2,w1,w29,w3],[w13,w5,w4,w0,w2,w1,w3,w7],[w13,w5,w4,w2,w1,w19,w3],[w13,w5,w4,w2,w1,w3,w22],[w13,w5,w0,w2,w1,w32,w3],[w13,w5,w9,w2,w1,w3],[w34,w5,w4,w0,w2,w1,w3],[w34,w5,w4,w0,w2,w1,w3,w7],[0x2222aaaa2222aaaa,w4,w0,w2,w1,w3],[w129,w5,w4,w0,w2,w1,w3],[0x3333ffff00000000,w5,w4,w0,w2,w1,w3],[w79,w6,w4,w0,w2,w1,w3],[w30,w6,w4,w0,w2,w1,w3],[w80,w6,w4,w0,w2,w1,w3],[0xa0a0aaaaa0a0aaaa,w4,w0,w2,w1,w3],[w49,w6,w4,w0,w2,w1,w3],[w6,w42,w4,w0,w2,w1,w3],[w6,w4,w0,w39,w2,w1,w3],[w6,w4,w0,w8,w1,w3],[w6,w4,w0,w2,w1,w10,w3],[w6,w4,w0,w2,w1,w19,w3],[w6,w4,w0,w2,w1,w3,w27],[w6,w4,w0,w2,w1,w3,w22],[w6,w4,w0,w2,w1,w3,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 586) (nx := stop_x_7) (decHints stop_P 6590 [0xe300e37d1dfbe3,0x30df4b331e1df0e3,0xb4e34b4b4e31e4bd,0xb6e3cd334b2e32e4,0x9bbd9b9b0b1e31e4,0xf9b71e4b0e71e0b,0xf85e75f0e4b9b9ba,0xf001b2c1b1b8c23d,0x75f75f3e20e4913d,0xb1e75f8d75f75ffd,0xb4c4c5e1b4c4c0e1,0x21f60f1bed70f5e1,0xe0220e4242252f2,0x221b8bf00f00f43f,0x63f48f518f08801b,0xb21df12f12fdd1e5,0x80f56f02cf2251f,0xf6e544f563f55b0f,0xe5b0f31f0e590f53,0xf1e21f7f5e740df2,0x500140f1daf001ea,0x740df1e544f55b1f,0x1f201e740df8e56e,0x214f1e54e204f9d7,0xe016f091f6e0262f,0xb221b1e740df5e51,0x3df5faf534f08801,0xff9f1e740df7e5a2,0x5e9f252f226f5588,0x34f2e536f066f0e0,0x5582f582f4e5b1f,0x44e887f00f00f80e,0xdf11c8f1e08a5f04,0xdf0440e7c4e81141,0xf30f30f0e080f241,0x1e1b0e80bff31d,0xdf100403fe1892f4,0xe30f6e11e00e1e13,0xfe188ee183f0e102,0x2e3eb5e35e81e000,0x2df1b2df1e3fa2df,0xfa40df33fb01e32e,0xe37c2df0e3a40d,0x2e3cbf5e3b60df33,0x33fbf6e384f3323f,0xb9b74e3a6f6e374f,0x1e79b786f75a0df9,0x2e5a0df0e9b76f9b,0xf00f1b0e279b96f7,0x1b1b8d8f82ed7f00,0xf0e201b73f00e47c,0x1af26e1b1e7b1ed7,0xd0fd7f7b7b0e251f,0x2af4221e1b7b1b1b,0x7f3e41b41b9e7b1b,0xb400e42e7b7c0e43,0x6e1b1e4331132201,0xb7b41b0e262fa4f2,0xb0e7b44d1f8e0df7,0x1e40e2494f4227e1,0xe469f2e44edb12,0xe320e15e20e42e2,0xdb44e20e45e1b1e4,0x42e25e41e242e2db,0x1e3ce1df8d1dfce3,0x3fd1df0e300e3fc0,0xe30e200e33e1df0e,0xe3acac3e3133c2fc,0xe91229ac5e32eac4,0x22d1f23c1e219913,0xf4243e21213c2c1f,0xcf522dfe12df5e6c,0x21122338e2006cf6,0x242e2114240e210e,0xc9c2e26cf6cf262f,0xf0e20e920e9c0e29,0x3e2df2b2dfce3210,0x2df0e35e7bfb01e3,0xf3319e30e200e38c,0x2eeb4e3ebeb6e317,0x1cca2cc122e7b5e3,0x22e7b0e2b2f21cca,0x3df95e140dfa2a1f,0xdfae21214244e9d2,0xe2b2f2db2324e140,0x90e3d2e212241e92,0xe3f1e242e6f1e25e,0xe4e23df3e40b41b2,0x1b1b0e404001b2c0,0xa1f41b6e4c001e40,0xdfc1f1a0df1a0df,0xe48e1b441b441e1a,0xf224f94f410fe3f7,0x2f342f21e4242262,0x7f1e23d0f328f1e1,0x83f0bfccf57f0034,0x2f2201f9e5f1f500,0x3f4e512f39f12f01,0x12fa0f12f93f23f2,0xe54e2c5f72fe2f20,0x9f0e5002d1f2d4f1,0x51e059f0f4f01e54,0xe1b3e20e1b8e5f1f,0x6e1b3e20e1b31130,0x1e1b00e21b21b3e5,0x1e51b222e1b0e200,0x1b0e7b1e2001e1b0,0x1b1e21b1b0e5004e,0x1e1b005ef50df1b,0x1ef50df8e51b1b50,0x1b1be1f1b19f20,0xf50df01e1b7b7b55,0xe5001ef50df8e51e,0x1b51e00e1b2e01b0,0xb221b1e3cf0e08e5,0xf1e5000e40088001,0x5f3f551e06e41e3c,0x5f4a3f208e56e3cf,0xe41e3cf8e08ce541,0x45006e41e3cf3e57,0xbe1b0e41e3cf4e5,0x3e40e850f3f40e50,0xb3e40e1b1ec7f0e8,0x7f0e09d942df06e1,0x1e408403e7b001ec,0x72fc7f7b7b1b441b,0xf4005e41b406e7b0,0x5ec7f881e4884ba,0xf371df000e43e7c0,0xc7f2e004f90ff42d,0x9f401e33f7b7b41e,0x3f1ec7f2e40e1f88,0xec7fc5f0ec7f02e3,0xf441e0441e0be7c2,0x444e7c15f40f6f38,0xf07c7c7e81e970df,0xdf00dfe81e031ff8,0x2e970df49f0e970,0xe7c7e1b5e8d6f0e8,0x1170e00e809f3e81,0x16f372df06e43c3c,0x48d0df00f00f40e0,0xe04b5f07c0e406e,0x9f4459f8d0df4d4d,0x8f4003e41e1b0e42,0xdf23e44e7b31134e,0xdf00f40e214f5f2,0x4c0df7b7b4c0df4c,0x461f07b004e4d4f,0x7f4a9f4227e1b2e4,0x1b0e7b1e1b0e21ed,0x7f0e22cf7f2df23e,0xd7f47fd7f7b7b3ed,0x1bd5f07b001e1b0e,0x4223e1b7b7b4e1b0,0xc1e81ed70df1bc6f,0x3df0440e01e80e7,0x4d3ed70df0e056f5,0x8f5f8857fd70df4d,0x87c0e80e7c0e1b4e,0x3e802f800e42e7c8,0x40ec70df78aaf400,0xe41e5b0f54f1e56e,0x70dff1f0ec70df59,0xba2f0bfe1bbe42ec,0xf221af1e840df0e1,0x241df503df07f2d,0x7e544f563f1e554f,0x5371df6bf1e840df,0x58080f8f521b21b5,0xfb8f563f1e554f3e,0x6e81e8b0df7e506,0x887e03e84e0440e,0x81e08e1f887b023e,0x46f83e041e083e08,0xdf02e46e871173e8,0xdf5e30f6e091f023,0xe41eda0dff4fda0,0x1e4006e80e42e1b,0xf0e4884481f1e30f,0x4408801b221b1eb9,0xf04fe5a23df5b8f0,0x2a9f5538fcaf5eb9,0x81f02e81b21b294f,0xa2f40e58080e8f0,0xf3f47e548f5bf550,0x6f222af1eb9f0044,0x5a2f50092faaf00c,0x8e56eb9fae506f1e,0xf6fbafb3f201eb9f,0x260f2b6f1e54e2,0xf00e546f5509f0e5,0x5e599f3e5077f0d3,0xf5f8005e950dff3f,0xe7b0e7c088143df8,0x53fc33df6bf00446,0xe7b1e950df3e071f,0x50dfe2f0e950df08,0xd6f7b84e7b7c42e9,0xb7b3e229f1e7c2e0,0xaf441e049e7b05f7,0x5ed50dfa3f40b3fc,0xe7b5e50e4001e800,0x50df8e51ed50df08,0xe7b22e080e5005ed,0x44e7b1e00e4097f0,0x551e43e57b0e51e0,0x2fe406fe5f22df4,0xe00cfe43e55e41e5,0xd11e05b11e01c41,0x52df2e0742df31e0,0x7fe92cae0fb2e02,0xc4049e004fe0b9e0,0xbd62df0b00e1002,0x4e04004e1b00e40b,0xe44e04e40e0b44,0xe080e00e4f2f444e,0x3320e12242e00e40,0xe20e45e1b2e44c42,0x7e24e41e20edb444,0xe10042e23e42e9,0xb00e40b0bde2df0b,0x2e801e44e04004e1,0x3e02e45e0b1e0440,0x1e40e01e46e00e4,0x87e06e86e0fb02fe,0x1e04be088ae007fe,0xe0bee2df0b1e00d1,0x21e0fb2e0b243df2,0x2cae2533df21e0eb,0x6e23e0b00fe21e0,0xb404fe27e0f2f6e,0x52e05b11e0eb29e,0x900fe89e06e105fe,0xb0bae3be089e0ae,0xb0e30d2e0b0e033,0x35e0b1e3ae0b330b,0x1e31e0b3e31e0b1e,0xb0039f074e0b6e0,0x1c03e1443df4e10e,0x1de0be0bbe06e12e,0xb1d5b2e19e803fe0,0xe0f30e101e81c3e5,0xdf13f2e280df100,0xf081e01016e02e28,0xe003fe180c0f00e1,0xde11e0de19e0ce82,0xf10e004fe11e87e0,0x1d2f18e42c11413d,0x2fe144ee1f0f5e,0x3033dbdb6e37e41e,0x3350df1edb0e300e,0xb1e36edb33dbdb0e,0xbdb1e35e4b1e34b4,0xe91229335edb5e3d,0x4b2201f271e27712,0x4b00e3ad1dfbe30e,0x37e1df0e37af531e,0x334b4b8e35e1df0e,0x34b4b334e4b3e500,0xe31e56e3e4f204b3,0x2dfbe3be50e76e01,0xe35351e4b00e33b,0x8e3cc2df0e36d2df,0x3f5352e4b00e3a7f,0xd9f0e33bf0e30e5c,0xe01e31e56e368f33,0x50358f2e3be50e76,0x37b1df35c3f54b4b,0xe225f335f236b1df,0xf0a8f6e023231e54,0xe3bd1dfbe3ae5003,0x4b33fcf0e300e300,0x5e4b1e39e4be30df,0x1e31e4b6e3ebf2e3,0xb0e72e0b8cbbbb0b,0xe4bbbbb93fbb71e4,0x8e25e99edb07fe30,0x2eac9e27e9332233,0x6e4b5e5ee9332233,0xf3de1df203e4b3e5,0x6e02323acac3e213,0xe4b5e51e0b7f078f,0x33c1e2375e4b3e5e,0xf6e507f0f7ecf700,0x5998f9b4f201e545,0xe570776e02e55f7e,0x52df07fe30e545fa,0xe90e00e326e31334,0x332eac3e93399338,0xcee93399338e90e0,0xe0b2e30e90072f03,0xb652df0b0025f30,0x30eac0b30b30d0d,0x93913f90f1df0e90,0x8cf1e00efc5e0993,0x98f05c1df00c5f0,0x4e02e0b2210b2e03,0x20e0300bbd0b8c11,0x21e083f0e0acfee0,0xe9121be08c1df0,0x2e049f8e07c1dfae,0x12e3c0b1370b0b31,0xbd72df0b0003f701,0xe7f1311e932e7110,0xdfac1df1e0acf1fc,0xf14e1df9cf006d1,0xc0d1dffc22f13e0f,0xf9fc1df0e90011ef,0xc0bcf2e02e55f9b7,0xf071e00efce7f2ef,0x5503fe3703af0059,0x2233ae233227e311,0x6e033ce21e32e233,0x743df03fe39e5101,0xe300e3dcf7e3133,0xe1df0e33d1df0e30,0xacac5e34eac00e36,0xe912290e3acac1e3,0xf22d4f271e219913,0xb731e72e3c724d1d,0x74bf4bf4e50b7370,0x3708cf3cee1df22e,0x2e3c1e55e233c22,0x5e07acf7072e1df7,0x5f1f02fe5f1f50e7,0x2fe0b3e08e0b5e,0x8e913f990ac02ae,0xbe1df05fe0bcfde,0x991f0f0e0ae1df3e,0x43df0b00a8f72e0b,0xb310b132e7110bb,0xf1df0e90012efc0e,0x9312132e8c978f91,0xf7efc7c1df1efc0e,0x4f071e0e7ffcfce7,0xe083f1000e1df70f,0xae1df107708e1df0,0x3e56e4b0077cf701,0xc1df9fe1df20de4b,0xf2c1f24d1df7e595,0xf3e02238d2235d1d,0x8e1df00500be1d,0xae1df9e1df003af,0x7fe501d1df2d1df0,0xe0b00e545f5545f0,0xf0b0035fe4f3eac0,0xd0bebf0d0d0b253d,0x1df1efc0acfc90bc,0xac3e20d1df6efc8c,0xe1df1e04eac0cfac,0xb4f0fe1df00e2f0e,0x26e07e4b3e51e4b0,0x1f1df09c1df0eac,0xe50ac7e51e0fc1df,0x1e4b8e56e4b1eac0,0x4e22f1df33f1df20,0xb9e50e45e02e41e5,0x1b2e4b6e1b506fe1,0xe56e4b1b0e50e08e,0x501b1bae500fe1b8,0xee107e1a52dfde1,0x16e07e19e08e1b7e,0x972dfde13e1b7e01,0xf1df10e0ee1447e1,0x12e00e1002df0e1d,0xae1b7f5e16f1df1e,0x5e1b1e01b0e12e1d,0xf221e53e23322be3,0x3223322331e23c2d,0xbbe233224e34e5ae,0x10106e23322332ee,0xe0f34e2df22e3be5,0x23ebeb5af1df2e50,0xe51e4b039f1df023,0x6e07f1df3bf1df32,0xbae506f1df0cf1df,0xe1b0e2001e1b03e4,0xb3e4c2e4220e1b20,0x1e1b01e4b1e51e4,0xb0e25e1b0e4c1e20,0xe1000e47e58e90e1,0xf5e15e1bde25b5bb,0x40dfe40df4e18f1d,0x23e1b08e25e18e2e,0xc4f2e1bef1df1bee,0xb5e201fe99e21b1b,0x8e5af1df5bedb5b5,0x2df9e201fe94edb,0x506fe1bbe51b0e21,0xe1b9e51431b18e1b,0x91e52e1b02fe508f,0x34b21ce22e1b08fe,0xfe206fe1b229bf23,0x1e07e1443df6e10e,0xe06e10e1d110eb11,0x1b03fe01de0be0bb,0xe1b3e24e1b7edb9e,0xfe206fe99edb9e29,0xf1dfde14400fe109,0x1b1e1dbe178f5e1c,0x1bff1df2e1b1e0ce,0xf1df2e101e1b002e,0x9233df201e4b0015,0x21b1b4c4c2e59c0f,0x21b1b221b1b21b1b,0x3e09e4b8e51e4b02,0x1b01b1b005001b,0xb08fe51b1b001b1b,0xb1333df3e10e01e1,0xb9e50e12e41e55e5,0xdfdb9e50e46e01e4,0x70df070dfdbdbea1,0x2dfebeb2e22e1d00,0x70df0e0b027d2a0,0xf0cf5e070dff02df,0xd02df1e1d02e070d,0x12df0e02df8e1d,0x5f0112df0b02df0,0xe4c02df0212df00,0x1e545500fe430e41,0xfe1b00fe49e55e4,0x441e01101e47e50,0x41e011001100331e,0x1e560df09d048e04,0x560df99c99c7e200,0x2e29c29cae22e01e,0x31e040e0102512df,0xe00e560df11e025f,0xe560df0004f0e04c,0xe0999c99c7e02201,0x4af07fe01e560dfc,0x2df202df1e0111e0,0x10110003f71e050,0xe9b0df016f046e04,0xf3e0912df9c229c1,0x6b7e0122df0712d,0x3e0912df4e0a12df,0x12211223320812df,0x144e9c1cf9c0e201,0x21e6cf214f242e21,0xe209cf12df0e9c1e,0xe29c4e2222df29c2,0xc12df0e20e99c9c1,0xe040101100a8f702,0x111e0440091f046,0xc29c1e01eab0df4e,0x912df0912df2e029,0x8be54e0322df5e0,0x60df4e544e540e50,0xf205ee60df2e56ee,0xf2e24af512df622d,0xd2d12df210f2c12d,0x12df00322df3e02e,0x4e5b12df0422df08,0xf870df006e5022df,0x4be26e05e870df35,0xdf00fe23e071f0e0,0x2df2e08e2001e870,0x2fe2b02df226e0a1,0xe418e40e2622df0,0xfb2e4352df0e4003,0x2c44b42df40e00e4,0x722df79e800fe4,0x70df98f2ef70df0b,0xf1e41e01e47e02ef,0x7aa2df73a403e415,0xfa003a1e23a3767f,0x2df6e50ad2fa4b2d,0xc1e55af52c2df582,0x2e72e51e4b0e72e3,0xe5aa722dfaa22df2,0xafce5a0aa7e01ea6,0xe4006e41e4cf0e55,0xcf55e03df540e500,0xb6e41e5822df52e4,0xe45040e544ce58e1,0xe49e59e450e49e5d,0x1e41e500fe1b00f,0x4b4b6e56e41e4b2e,0xb545f5470df470df,0x401fe5ee1b4e41e4,0xe4552e4e03df01fe,0x2fe49e470df5af75,0xe582f5b22df4f3f1,0x1fe42ed60df0e41,0xae42c44833df40e0,0xf3ed60df00a22df7,0xf5e85e42ed60dfb4,0xe4c02df6e42e250d,0xb403e4a3f1e41e04,0xe4540e50e08e45e4,0x3e4de50afe49e5c,0xe001fe4340e17e4,0x2df7de4144c03df4,0xf7cf2e180df100e2,0xe45f1dfbe42e180d,0xb7e41e0be4d22df7,0x32df201e4b8e56e4,0x3231e54e2132df34,0x232df0332df6e02,0x5b1433df3e15e51e,0x9e50e101e1b1e55e,0xe4b9e51016e01e4b,0x1fe4b45e501fe45,0xe502fe1b00fe48e5,0xd0d33fbae355044a,0xe300e39c2df3000,0x7e36b2df0e37d2df,0xdf2e3c32df300e10,0x2df3e31efb2e3d32,0x32df01016e04e3b3,0x32df02efa0df0e09,0xccc3006e7bae3a0a,0xccc33cccc0e3033c,0xb8e3552df301ae3c,0xb0e3033ebeb20be7,0xb0e03b0aecc33ebe,0xeb1e3a0242df02e7,0x3ae2dfcc01e33f0e,0xefbcccc3cc30e0f,0x3752df442df00e0d,0x142df3542df3025f,0xe0342df00efb6e0,0x22df0642df02e33f,0x2e900822001e8af7,0x80e40e8990e490e4,0xaf242df1e8af440e,0xb2e4c01e8af98af8,0xe1b0e45e1b2e9001,0x2dfbaf4512df8e90,0x9e901e499009d084,0xd0105fe95b0101c,0xdf00b0e0132df030,0xf4e008fe0b8e0342,0xa42dfae040e0152d,0x44341ae805fe40e0,0x8cf0ec80df03e33f,0x7c04fe42ec80df,0xf4e47e00e4052df4,0x5b4401c01fe4c42d,0x1df0300d016e0de9,0x400fe009fe45e02f,0x84c4c41e8af2e404,0x49c0f9f33df0e900,0xb0e488448894494,0xf5e8af642df8af0e,0x6fe2cae8af5c1d,0x42df404af00a42df,0xdfe42df0f6f38f0c,0x41e004f88f00d42,0x7c03fe10e02e40,0xd6e11e00e1123df1,0x2df6e1acf0e102e4,0x1e05e4be1447e185,0x550e04e800b087e4,0xe8000e800e80800,0x1e7b0df3e00e80e0,0xe04e81e0b52df02,0x5e00e80e00e80e08,0x50bfe00e44e009f8,0x7b113e07e1de07e8,0x81e00e8de01e11e0,0xf2e1502fe847e17e,0xce17c1df0e102e30,0xf7e809e81e09e188,0x4e490df00e8d22d,0x7e0be89e001fe8ce,0xe89e01e80e02e7b,0xfbfb3e7b2e16e80,0x543df010852df11e,0x590df590df109e7b,0x7e7b2e590df8c1df,0xf07bd6fce7bd02df,0xdf45e503fe80b52d,0xe4b2e56e4b0e4703,0x5bce1c6e514fe85,0xdf062df770df5e1c,0xe770df9c1df5e770,0xdf1e1c0262df3e02,0x97f041e00e1c362,0xba2df73140162df0,0x3121213137832df7,0x62df005e4dfb5cf1,0xe3c2e0d2f1ac2df5,0xf00e1fb01862df12,0xe7003f7e72df662d,0x1efbc62dffb32f12,0xdf1b62df8b08b001,0x962df3e01ea06f1,0x62df00efb5cf2efb,0xa0762df02e4d0e04,0xe1303df11006e1,0xd1e10e01ff2df1e1,0x72df3e1ac1df14d4,0x2df472df04e14117,0x6e14e411e40e020,0x1e102e44e00e12c,0xf1e101e43e0f32df,0xe0400112e011872d,0xb40e00e40e03e84,0x272df1e96af1e91e,0x62df5e0101c13df9,0xb0b1014e0803df0e,0x462df00b0b232df0,0x142e9a72df991e0,0xe06af1e040013e01,0xf62df1e040572df4,0xe03e1ff2df008e10,0xdf3e19cf11562df4,0x40e11e45e1411b72,0x72df712dfe62df4e,0xf0b0b6e40202df00,0xe4103df004e4290d,0xdf762df4e00e42c0,0x290df3af290df290,0x5e1b0e4c72df441e,0xdff62df0e40e85e4,0x16f0172dfe8f4812,0x203dfae101e40400,0x2e10e053e10e04e1,0x88ce1bcf5e1962df,0x42e85e05e111f3e1,0x3e1303dfae1ae80e,0xe7f5e15cf2e151e4,0x3a0df6af9e144ce1,0x4e4ee83a0df912df,0xe03e4660df10e0b,0xe4043df0e4f23df4,0xfb62df660dfce400,0x660dffc1df5e660d,0x41e11f3e4883e06e,0x2e15e4116e41e05e,0x5d852df111f0e15b,0x2df1033df772df5d,0x11ffbfb4872df1b7,0x70dfc62df670df3e,0xf2e670df0d1df5e6,0xdf4e11fe02df5e11,0xf5d45da12df5da72,0xe14f2fc72df45d29,0xc0e1bf2df10e004f,0x82df1ae855113e42,0x82df6e11d1df5e11,0xe12e2cbe1887e15,0xa2df0b0b6e81e088,0x41e2ccf2df004e80,0xdf282df4e00e2c2e,0xdf2d1df0a0df0a0,0x1b0e8682df881e0a,0xe80e2c0e80e2c5e,0xf8b12df382df2c2c,0x4040036f0482df77,0x201e4b9e55e1000e,0x1e1b1e55e5bacac,0x1e31e1339e51016e,0xf222e41e144111e2,0xcf6a1df223dfe80d,0x7b1e19e7b0e80df1,0xdf790df790df123e,0x7b7b112e790df3d1,0x7b7b1e5b7b7b7e5b,0x22e841212e7b5b5b,0x2882df20e7b2441e,0x5e1de501fe45e4b4,0xe504fe1b00fe49e5,0xe7b00e35b2df6e3d,0xe300e3bc2df0e35,0x9e3ca2df0e38d2df,0xf2e3b82df330e1cc,0xeb4e3ebeb2e3c82d,0x2ea0c122e7b4e32e,0xdf22e7b0e2982df2,0xb60df692df6a2a82,0xdf326eb2292df633,0xb2dfa06f92df3e82,0x1eab4b60a832dfa7,0x2df092df066c0df6,0xe75e3abab67f6dc,0xf3592df630e4a0df,0xfbf33692df6336d9,0x2e6142df3392df63,0xdf7f1df3492df63,0xfab2ea7a7a663ea7,0xa4e890df0eabf82d,0x8b2df6e3aab192df,0xbd0dfbd0df3300e3,0xf0e300e3ec2df0e3,0xc9e3a92df0e39d2d,0xdf2e3d92df330e1c,0xbeb5e3ebeb2e3e92,0x121e7b33ebeb1e3e,0xe7b0e2b92df22ea7,0xb9e55e1a2c92df22,0xe01e87e52efc01e4,0x3ab2dfbe39e51016,0xdf0e323f23f3300e,0xe36c0df3300e31d2,0xdf2e37a2df334bf7,0xdf6e35a2df3e38a2,0x2ea7a7a7a74e36a2,0xea0df0ebb3a2dfbb,0x2fe3abb4a2dfa2e,0xdb2dfae3843df331,0x3d2df0e35e7b00e3,0x3ebeb5e34eeb00e3,0x7121e7b0e3ebeb1e,0x2da2df21cca1cca2,0xe3a2ea2df22e7b0e,0x43df600e12e03303,0xbf3a43df630a7f39,0x213321331efb0eac,0x9f1df15e2df601e6,0x7a0df1efb0332ea0,0x3efb862df1efb2e0,0x2df75d2df1004b1,0xacd2dfa9b2dfa009,0xbb2df0832dfa07f,0xcb2df02e7a0df0e,0xdf0982df22b92dfa,0x260df500932dfbb2,0x2df2e50c2df3e50e,0xf82df76feb2df3a,0xe3b342df3b6e2df2,0x22b2f2da2df7e50,0xe50462df0fb2df5e,0x3d92df30e51c2df5,0x43df603b82df30e2,0xe51e4b00c32df39,0xf67a2df32e5c3f53,0x20592df684f3e43d,0xe54e2442df37e2df,0x7e02323223322331,0x2dfd52df065d2df6,0x50662df02d2df0e5,0xe53e7af4e50c2df5,0xd2dffc2df0e5037,0xf6c9fd91dffd2df6,0xdf6e0112e0122167,0x86f4d2dfa00305d2,0xe0f030eb02ee00ea,0x962df03fe01ea00,0xe04e54e04c2df6e,0xe00e2df3e01e2df,0x82df0e3e92df3d2f,0x66d32df3a43df63c,0x43df636a0df6a0df,0x6338a2df3363bf3e,0x692df6c0df6692df,0x2e6542df38e2df63,0x3c6bf1df3be2df63,0x60df66726332632e,0xf602e7cb74d2df7b,0xdfcbf72df706cd2d,0xf7ceb60df0ecbeb2,0x6fd2df6077cbad2d,0x18b8b1337c22df70,0x3df2d2df00e10110,0xd2df132e70a8f7f4,0x12efb7792df731c,0xf1df1ce2df8b08b0,0x30f021312132ea0c,0xfbfb5cf1efb3e02e,0xe30f0e0fb2df05cf,0xe2df10770bd2df0a,0x92df007e22df7010,0xdfcb2df0a82df22c,0x4a2df2e51e4b0a32,0x2df192df96fad2df,0x41ffd2dfdd2df39a,0x2df20892df992df3,0x54e2642df242df9e,0xb2df2a1f2ea2df1e,0xe2df3e0223fd2230,0x2df00bd2df005001,0xe2dfed2df0076,0x2df550182df282df,0x55c2df6c2dfae51c,0xe55af555afbe]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w6,w0,w9,w2,w1,w3],[w6,w0,w2,w1,w32,w3],[w112,w4,w0,w2,w1,w3],[w5,0xc0c0ccccc0c0cccc,w0,w2,w1,w3],[w5,w173,w4,w0,w2,w1,w3,w7],[w5,w42,w4,w0,w8,w2,w1,w3],[w5,w42,w4,w0,w2,w1,w3,w7],[w5,0xcccccccc0000cccc,w0,w2,w1,w3],[w5,w88,w4,w0,w2,w1,w3,w7],[w5,w4,w35,w0,w2,w1,w3],[w5,w4,w0,w26,w2,w1,w3],[w5,w4,w0,w57,w2,w1,w3],[w5,w4,w0,w111,w2,w1,w3],[w5,w4,w0,w56,w2,w1,w3],[w5,w4,w0,w175,w2,w1],[w5,w4,w0,w175,w2,w1,w3],[w5,w4,w0,w110,w2,w1,w3],[w5,w4,w0,0xf0fff0ff00000000,w2,w1,w3],[w5,w4,w0,0xfcfcf0f0fcfcf0f0,w2,w1,w3],[w5,w4,w0,w116,w2,w1,w3],[w5,w4,w0,w8,w2,w1,w3,w22],[w5,w4,w0,w8,w2,w3,w7],[w5,w4,w0,w76,w2,w1,w3],[w5,w4,w0,w143,w2,w1,w3],[w5,w4,w0,w114,w2,w1,w3],[w5,w4,w0,w46,w2,w1,w142,w3],[w5,w4,w0,w46,w2,w1,w3,w7],[w5,w4,w0,w46,w2,w1,w7],[w5,w4,w0,0xff00ff0033003300,w2,w1,w3],[w5,w4,w0,w174,w2,w1,w3],[w5,w4,w0,w14,w2,w1,w3],[w5,w4,w0,w14,w2,w1,w3,w7],[w5,w4,w0,w2,0xfff0f0f0fff0f0f0,w1,w3],[w5,w4,w0,w2,0xfff0fff0f0f0f0f0,w1,w3],[w5,w4,w0,w2,w140,w3,w7],[w5,w4,w0,w2,w1,w176,w3],[w5,w4,w0,w2,w1,w23,w3],[w5,w4,w0,w2,w1,0xffff0f00ffff0f00,w3],[w5,w4,w0,w2,w1,w29,w3],[w5,w4,w0,w2,w1,0xffff333300000000,w3],[w5,w4,w0,w2,w1,w64,w3],[w5,w4,w0,w2,w1,0xfffff0f000000000,w3],[w5,w4,w0,w2,w1,0xfffff0f0f0f0f0f0,w3],[w5,w4,w0,w2,w1,w19,w3,w7],[w5,w4,w0,w2,w1,w142,w3],[w5,w4,w0,w2,w1,w3,0xffffffff0000cccc],[w5,w4,w0,w2,w1,w3,0xffffffff0f000f00],[w5,w4,w0,w2,w1,w3,0xffffffff0f0f0000],[w5,w4,w0,w2,w1,w3,0xffffffffcccc0000],[w5,w4,w0,w2,w1,w3,w22,w7],[w5,w4,w0,w2,w1,w3,w60],[w5,w4,w0,w2,w1,w3,w7,w55],[w5,w4,w0,w2,w1,w3,w55],[w5,w4,w0,w2,w1,0xffffffff0f0f0000],[w5,w4,w0,w2,w19,w3,w7],[w5,w4,w26,w2,w1,w3],[w5,w4,w111,w2,w1,w3],[w5,w0,w56,w2,w1,w3],[w5,w0,w9,w8,w2,w1,w3],[w5,w0,w9,w46,w2,w1,w3],[w5,w0,w9,w2,w140,w1,w3],[w5,w0,w9,w2,w1,w3,w7],[w5,w0,w46,w2,w1,w32,w3],[w5,w0,w2,w1,w117,w3],[w5,w0,w2,w1,w32,w19,w3],[w5,w0,w2,w1,w32,w3,w22],[w5,w0,w2,w1,w32,w3,w7],[w5,w0,w2,w1,w19,0xfffffcfcfffffcfc,w3],[w4,w0,w67,w2,w1,w3],[w4,w0,w2,w1,w10,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 586) (nx := stop_x_7) (decHints stop_P 2544 [0xdf00d0d4e7b0efb0,0xf035f68f353df7e2,0x92df74f8e2df5a2d,0x1efb2e04e7bfbfb3,0x2dfebeb3e2c62df,0x7b0e06e2df04eebf,0xf0a22df09e2df02e,0xe51e4b0b32df5e2d,0xfbe2df6a2df1eeb2,0xf0eeb26e0492dfa6,0xb62df0ce2df0062d,0xb0e50eb57e7b3e50,0x201e4b8e56e4b1ee,0xe54e2742df3ee2df,0xdf0de2df6e023231,0xb9e55e15e51e0d62,0xe01e87e52e1d01e4,0x1e50b221b9e51016,0x1b2e51e1b0e01313,0x1b1b0e20e1b0e25e,0x8e1b0e20e1b1e200,0x26e140df000e48e5,0xe3d1e2da2df2db23,0x2121d13df23d3e90,0x1e94e2903df23d5e,0xe24e93d3d2e21224,0x3f2df1e2426f2df1,0xdfb80dfb80df0b42,0x1dfb80dfb80dfea2,0xdf004e41eb80df4d,0xe1b0e43e244c0882,0x2df3f2df8e1b0e44,0x14f24f2dfa9f1bc1,0x4b9e55e121e42422,0x1e56e5b633df201e,0xb1b9e51016e01e1b,0xf75f0b2df75f75f0,0x1e1b4e75f5d1df75,0x2550e44c0782df00,0xe4c1e1b4c1b1b1e,0x1bd12df9f2df8e1b,0x242226f2af2dfb6f,0xdae060df1e1220e4,0xf060df060df102e4,0x144112e060df6d1d,0x7c033df7c65f1e41,0xdf1f23df4040011e,0xe1001e14e4df1,0xf302df323df003df,0x203df9e7c3e0502d,0x1e00e7c303df2e7c,0x140103df00e4d044,0xd1df5e12b2df05fe,0x1c15e5b0e11f7e18,0x11449e1b2e45e10e,0x1c40e14411441144,0xe100e4df2df4e41c,0x1c01e1602df0e100,0x15e46de12df6d95e,0x1ccf0e102e4d01fe,0xe18800fe1143df6e,0x2e81e7c11002e4d7,0xe1802df0e1004e4d,0x3fe10e809e4d0e00,0xf0e1243df6e18e00,0xe95b110eb4e1252d,0xe800fe03e8de004f,0xb4e11a2dfee19e02,0x5e1d05b5b9e19e24,0x23e808e28e805fe2,0x82bf81e2603df4ee,0xdf208e5ae4b9e28,0xe51e407e51e41e25,0x8e5ee4b4e5703dfc,0x408fe1b04fe45e4b,0x3df408fe545e5ae,0x4b2df01fe10e5047,0xe1352df9e1ecf5e1,0xae42e11e47e144c,0x9e250df0e100e10e,0xe5c0df0103fe43e0,0x3df5e4be0e32df00,0x49e05b440eb6e454,0xfb3e06e400fe058e,0x10052e0b23df2e0,0xe18e0ee11e01e47e,0xe97e5b0e1c03e5b8,0xe02e800fe0119e0d,0x1dcf5e1db2dfee19,0x1b8e40e1c13e5b9e,0x110e4044be81e49e,0xd0df98e1c0440e10,0x105e4ad0dff12dfa,0xb0b332df0b0b10,0x14994e0b1e0fb2df,0x6af06af1e09e910,0xe0111e040623df2e,0x4b4e0a03df5e0441,0x5e4b2e51c2df5de,0x50e9a42df9733df2,0xf2df2e3f23f2df5e,0xdf004e5802270f29,0xb03df0f62df00a03,0x2df5546e50382df0,0x2df500fe4cfce573,0x33df201e4cf8e52c,0x1b221b1b4b42df48,0x883e47e51b0e21b,0x53e42e080e500880,0xe5e03df3e5405fe,0xb8e53c2df500fedb,0x5b5bee21e57e95ed,0xe2823df9e204fe9,0x4c2df000fe0bbe54,0x5b010eb02ae0b8e0,0xe0923df9e018fe9,0xdf40e0313df9e04,0xf1e5b40dfb40df68,0x1e5de1b4e41eb40d,0xe50e4552e4be50e4,0x540df1e51e540df4,0xe42e506fe1b4e45e,0x2e46e54a2f48e50,0xe540df8e5ae540df,0xe4c42df4933df201,0x40440441b21b7e52,0xa2f5808050082e04,0x13319e401fe543e5,0x90df690df123e7b1,0xfe42e690dffd1df6,0xf0e4104fe43e5b06,0x1ee4de7b00e4423d,0x390df103e30f1134,0xe390df0e1df390df,0xbfe4ff1df04fe42,0x5e400e4523df4001,0xdf500fe20f7e41e0,0x3df201e20f8e55c2,0x2df2d42df842dfa3,0xe55e21532df2211f,0x3df00224f24f2df1,0xdf6e01952df00151,0xfe5b1f5172df0613,0xdf52e20f2e548f09,0xb33df1e20f1e56c2,0x2df5521b21be42df,0x813df8080221f2af,0xf482df0713df0e05,0xfde545412df2e534,0x1e599f5bf0e5022d,0xf5b22df1e5b1f34f,0xfe0b5e06e155b22d,0xe95b110eb114e003,0xe18e808fe011ce0e,0xe12e1df9e12e30f6,0xfce81e44e14407f,0x5e4ae844112e4ce3,0x4be51cfe45e4b9e5,0xb044f22df032df0e,0xf1228c2df33e41e5,0x960df3e1df2e960d,0x4e5b4e41e5b4e4ae,0xd03df41e20ffe454,0x40dfbe4112e402e4,0xf209e840df8e56e8,0xe2f42df942dfc33d,0xf1df2212f2df1e54,0xe02a4f25f2df2214,0x1c52df001f13df7,0x1fe50372df0023df,0xe18e5a23df5544f0,0x9d0df1812e03ae05,0x2e82e01ee09d0df,0x5e100bbf0e041efe,0xea50dfac2dfa50df,0x2c0aea50df4e1df5,0xdf9043df0e90012e,0xe2c4e41144119002,0x122df00803df005f,0x2df00013dff03df0,0x40b5f0400502df40,0x11e02c2c1e402c2e,0x279f2334b21ce25e,0xfe43e5b7e200fe42,0x3d2df36e10efe207,0xf6e1df4ee50df122,0x6e5b4c4c11bee50d,0x2e5b1e4c4e5b0e4c,0x911212245b5b4c4c,0x1944991144114419,0xdf2222df22903df2,0xf7a1df22213df113,0x24c2e4261f24221c,0xce05e11e24c4c1e4,0xfe400e5f0304b01,0xfe95b440eb442e00,0x6e15e45e0fbbe013,0xeb114e003fe1be0,0x8fe01ce08e45b11,0xf460df0b0b0e09e4,0x7e0b00be1df0460d,0x9c0f994c2e1b01e8,0x2e0881e00e53e03e,0x400e802e803fe088,0x40df004402e2c1e0,0xf209eb40df8e56eb,0x1b7e54052df4d33d,0x82e04e41b1b221b,0x2fe53e800880050,0x8edb3e50e40e50e4,0x1b6e24e1bdedb8e2,0x9fe207fe94e5b6e,0xbce81e04e89e07e1,0x9e57e10ffe014fe1,0xfe518fe1bbe8de4b,0x9e1b9e4b9e55e115,0xdf11fe512fe1b1e5,0x1df080df080dfbd2,0x6e1b0e45e080df8e,0x3df886e42c2c2e84,0xf080481f8322dfa0,0x81e4040091f0613d,0x4b0e06e2c0e04e48,0xe33df209e4b8e56e,0x26f2df7e59152df9,0x164f2218f2df2e6f,0x72df00623df7e022,0x82df001723df005,0xd82dfed2df11fe51,0x1fe2df9e1df153df,0xe80b880f2df150f,0xc882c2c2e82c6e1b,0x422dfb03df1e81e2,0xdf066f0713dfd3f8,0x15e03e4040080b13,0x1ae1df5e10e2df6e,0xde81e2cce18807fe,0x2e8a13df2e81e0,0x4b9e55e10e0441e8,0x6e01e87e52e2c01e,0xdf460df5e89e5101,0xc07fe8de460df1e2,0xe2c0e82e2c4e81e2,0xf846f5e8313df882,0x2c5e80e0e9f0813d,0x11f11f1e5b01e82e,0x80df1313e2df31e1,0x12e380dfce1df2e3,0x2e11f4e5b11f11f1,0x16d1ef2df11f4e5b,0xc1c41702df1403df,0xf6dd23df11f11f41,0xf46d37f6d46d522d,0x4b9e55e1469fe23d,0x1042df1343df201e,0x9e51016e01e86e51,0xdf2a2df3ee40df0,0x5ee40df4e2df2ee4,0xb5b12ee40dfde1df,0xf1d1da52df1e1d05,0x3e2972df5e1d443d,0xf88133df81d1d2eb,0x3df0019f081e0827,0xe2a0dfcedb8023,0x6e2df00b0e0432df,0x2df7e0be93e0b8e0,0x32df00e7b220e0a7,0xfde2012df9e20e06,0x733dfae040e2e33d,0x2e7b2e7bf1ae40e0,0x2e7bfee1df0e7bf0,0x2e4852df4e4fb3e4,0x7b6e8112df09fe8,0x4e47e00e4d33df40,0xd016e0ae4933df,0x7e2be0b3f1df0b0b,0x2312df220eb06fe4,0xc0e0b02e404411fe,0xdf9e2df450df3e4,0xae450dffe1df5e45,0xcb52df1e2c04c2c4,0x82df7e2cc72dfbe2,0x2df4c4c3e2582df6,0xdf00733df0ce4c21,0x3fcaf0933df40622,0x9f00a33dfb33df0b,0xe02e40041e071ff,0x512fe48e5ae570df,0x50e451e405fe7b6e,0xfa60df0e0b01e41e,0xf1df5ea60dfae2d,0x1e002fe1c6ea60df,0xf00e5b089f041e1c,0x3fe0bde02e40f33d,0xe085e9262df9ce00,0x5b00e1c6e83e904f,0xe2dfd40df0e10be8,0xdf1f1df5ed40dfc,0x362dfae81e40eed4,0xe1088108e41e07e8,0x51e4b0de41e84e40,0x7d0df7d0df4b4b4e,0xc2050083e001fe4b,0xe404400162df0e4,0x5004c08fe5880088,0xe104fe0ae4c2e41e,0x11e01262df1ee0d,0x4e8001d11e07e8ae,0x52df253df20be85b,0xdf7e51e4b2652df4,0x5e01e0b02c2f2743,0xe54b5d72df0b43df,0xf353df205e57e4b4,0xf1e54e2752df552d,0xf2843df21bf2643d,0x52df0d43df6e0217,0xe50e72df0f43df0f,0xf1e5c3f5e52e7af6,0xabfdbf053dfc43d]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 220 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w41,w5,w4,w0,w2,w1,w3],[w11,w5,w4,w0,w2,w1,w3],[w75,w5,w4,w0,w2,w1,w3],[w12,w4,w0,w2,w1,w3],[w28,w5,w4,w0,w2,w1,w3],[w28,w5,w0,w2,w1,w3],[w25,w5,w4,w0,w2,w1,w3],[w33,w5,w4,w0,w2,w1,w3],[w15,w5,w4,w0,w2,w1,w3],[w15,w5,w0,w2,w1,w3],[w31,w5,w4,w0,w2,w1,w3],[w82,w5,w4,w0,w2,w1,w3],[w13,w5,w4,w0,w2,w1,w3],[w6,w4,w0,w2,w1,w3],[w5,w173,w4,w0,w2,w1,w3],[w5,0xcccc0000cccc0000,w4,w0,w2,w1,w3],[w5,w42,w4,w0,w2,w1,w3],[w5,w4,w0,w8,w2,w1,w3],[w5,w4,w0,w46,w2,w1,w3],[w5,w4,w0,w2,w140,w1,w3],[w5,w4,w0,w2,w1,w19,w3],[w5,w4,w0,w2,w1,w3,w22],[w5,w4,w0,w2,w1,w3,w7],[w5,w0,w9,w2,w1,w3],[w5,w0,w2,w1,w32,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 220) (nx := stop_x_8) (decHints stop_P 1624 [0x50df5b5b14b5b5b1,0xe5b7d1df67f4e5b1,0xbf45155b5b16c6c1,0xe5c55b5b17cf451e,0xe150dffd7e150df1,0x5c5c112e150df8d5,0x145c5e5b2e5c4e5b,0xf11c441c4141414,0x47b52f7b47bed7b7,0xbf7f5e23f460f21f,0x2f7c7c5b53f1e7b5,0x9dec7c7ccdbdabf8,0x41f43f8cf04f55ec,0x23f52eec6e23f2e5,0x14f7b7c2e23f7d0e,0x2cf7b52e7b31f90f,0xb52f7b63f7bdd80f,0xc57c88f5b0f2eec7,0x9dec1e518f7c16f7,0x2f5b21df36f52eec,0xe507af4b0e5051f6,0x505c5c1e4be0f4b0,0x9bf0e507a1df5b0e,0xfae56c6c1e58d1df,0x1e4b8e56e4be30d,0x256f7e59eaf991f2,0x1f050034f3e0260f,0xc64f26fce50daf0b,0x8f4b44f4bfc4baca,0x4b4e1df4b54b92fc,0x40f4bf31df7af7af,0xc76ffbf1afacfc4b,0xfd1fac5ac5ac74fa,0x8daca6fac141df83,0x5fc84f586f55fcac,0xcbf1e596ffcd0ffc,0xb1241df52af557d5,0xf3e5b85f20e4b5b5,0xe55b5b2fb0e5b79,0x5b5b1ebeb27b1df2,0xe5b7c1df0e5bbcf,0x83f5e85fa1f7e85f,0x5b5c5c5b5b12e85f,0x5c20e55b5b5c5c5b,0xb5c5c5b5b5e5c55c,0xb1b12e915595c5b5,0x524f5580f51b1e51,0xbccfa4f5b1e85f1b,0xe5ce6f555b1de9f5,0x2e85f17f5b2bf5b0,0x85f141df5e85fe3f,0x51dc4f510f551d2e,0xc2f1e5b2f1d27f1d,0xdf55c1f507f55dd5,0x5b55e550df92f550,0x71f550fb550eb550,0xdf5541f0e501f6e5,0x1e550df8e56e550,0x1e54e228f93fd4f2,0x2f049f6e02ed2c5f,0xd30df0e559f9e507,0xb45b4eb4eb45b45e,0x1f4fb4f9f425f4f,0x2fe2f6b1dff1f1e5,0x6ed30df0e5e30df0,0xf241df5ed30df57f,0x447f405f442ed30d,0x4c1f1b15f454551b,0x4250df454858553e,0xf5f4f41e54250df4,0x5502fe2f0e551f62,0x6e1c0e0d5b5b126f,0x1c451c1c45155b5b,0x1c1c5b5b155b5b1c,0xf9e230df1c1c5b5b,0x30dffbf5e230dff6,0xf5b5b2e5c2e1c2e2,0xc1c5b5b1c1c40e33,0xc1c5b5b1c1c5b5b1,0xb93f7b9ae1c5b5b1,0xf4909f47b90f7b47,0xf33f5b0e5c1e230d,0xf5bfd1df1c5b1c33,0x6c1c1c5b1c5b1ce9,0xe230dff8f230df0e,0xf9e6c2e230df76f5,0x3f97f33f28f33fd6,0xeaf29fe8f33f31f3,0xc05b14e370df147f,0x50fbfb05505b00e1,0x77f15071f05c1df0,0xec5e103f0cd1e7f0,0x6f370df370df103e,0x6f6c7b102e370df8,0xf1c6f8080011e6cb,0xe6c556c6c01e8010,0xe6ca9f2e6c8bf1,0x87f0ecb0f1eec1e,0xb0e507af7af0e508,0xe505c5c1e4bcaf4,0xc1dfce56c50c0f5b,0xa1dfe4f1e55d1dff,0x2e6c01e4b9e55e1e,0x3e6c1e52e01e87e5,0xec50df10e5aaf7e5,0x61f15b10e1c15b14,0x1bf48f1e4d77f16c,0x55bff9f1acfa5f51,0xa2fc50df5e1fbfb4,0xec50df96f5ec50df,0x11e6c81f6c11f112,0xc3e4b2f1d5f41414,0xe6c61f3e6cb5f2e6,0x8f4d44d72f4d99f0,0xeb6bf4daf73f44d1,0xffb38ff5ffb37feb,0xf5e1df69f50ef40d,0xfd91dfb3f592f0b,0x8ff6fe5febfb19f5,0xa1f13feb51e7bebf,0xecebfdeb89febe3f,0xfbc9ffb5fbbbf51e,0xf52eec0e5f2f5a2f,0xf1e7b5b5b157f5db,0x60df152e7b7ec60d,0x2ec60df74fc60dfc,0x2e7b5b5b7b7b3e5b,0x5b5b155b5b7b7b25,0x1e5b2e7b5b5b7b7b,0x5b5b7b7b1e5b6e7b,0x5e7b2e1b1c151e7b,0xaf4b4b5501b5f0f5,0x8e58e4b06f4b4b57,0x5d9f55085f5b3e4b,0xf0e50d1dfbe5fb0e,0xb2e55e5b5c5c20d8,0xb5b19e51016e01e1,0xdf89f9e050df14b5,0xb2e050dfa6f5e050,0xb5b1fb0e5b68f3e5,0x1df0e5b46f5b5155,0xc5e5b4e5c50e5b8c,0x40e5b5c5c1e5b5c5,0xf11c441c41414141,0xb63f7b47bc5f7bd2,0x260df456f6a1df47,0x5f2f54b0e5a3f5de,0x6f9ad1df201e4b8e,0xaf55b55c5eb5599d,0xf552270f2d2f9e5b,0x99f058f07e5fb598,0x71df0e52d1df5e50,0xea40df0e5a7fae53,0xcbf0ea40df52eece,0xf4bd1df442ea40df,0x3e7b5b4eb45b4497,0x4fb3e4c2f1bfcf45,0x85855477f4fb445f,0xfa8f55ec9dec2e84,0xc9decec8e501f43a,0xbf4f4535fc3f5ece,0x4b57af4b4b5e56e4,0xf4ecf209e4b94f4b,0xf55b55c5eb4e54e8,0x1df551e02e45e539,0x2fe51e403e5fb5ac,0xe11e5b4f55d30df0,0x5e750dfbbf750df5,0x12e6c0ae750df84f,0x99c4f90e1df0e900,0xf5b15c3e1dfeb15b,0x1e6c01e8eb0e9ffa,0xf1e6c01e53e6c8bf,0x5071f0503bf2e0b5,0xf9cf0fbfb0088f08,0x89c1df8834f06d1d,0x5e1f9f866f84d1df,0xf5e650dfc9f650df,0x1413e6cae650dfd0,0xb3e427f11e1df414,0x1e6c1c1c15b1eb15,0x1f6c6c61f7e6ca9f,0xf430f49f30f58f6,0xcd151b7f430f16f3,0xf1544b1f1d1df454,0xffbfb4f3f4514d1d,0x5ee30dfdbf6ee30d,0xcf4c2caee30df2af,0xc54cf0f4c29f09fd,0xc07f24f2e1df4c54,0x1cf4c21f4c6a1df4,0xc4c4c5b42f4c4c5b,0xc6d1df9cf587f552,0x2c1d1df2c2caaf52,0xdf3d1df2c2c73f2c,0x7f5d3fb8f2c2c4d1,0x6f535fc3f559f55a,0xf5578f0cf5b21df3,0xe2f55b4f1e541fa0,0xe502fd30dfe2f02f,0x60df2e5c2e360df0,0xdf1af5e360dfe5f3,0xf2e6c5c6c6c2e360,0xe1f5e5c81f6e6cb6,0x7bd4f7bad1df4e5c,0xfecf7b14f7bbd1df,0xf2e350df05f91fdc,0x50dfd1f5e350df13,0xe1df5c6f551c6e3,0xe1df1c54f2e5c51c,0xfcf1e7b1e5d5f1c1,0xf55c85f5c7b2cf7b,0x1e5c15f52e1d]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 25 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w5,w4,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 25) (nx := stop_x_9) (decHints stop_P 52 [0x5ef40dffd6ef40df,0xf5c6c2ef40df41f,0xec5c70f5c52ff7fb,0xcbda0f18f5c21f5c,0xecec6c5c40f5c7d5,0xf6c8d6c62f6c60f,0xddeccdec80fed6c9,0x43f31f51fec42fec,0x50f]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17365871362769398531
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 18) (p3 := 26) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128086__k13

theorem PEqualNP.Outside.V_meta_128086__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365871362769398531 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365871362769398531 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128086__k13.upper, PEqualNP.Outside.V_meta_128086__k13.lower⟩
