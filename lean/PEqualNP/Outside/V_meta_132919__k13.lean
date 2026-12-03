import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_132919__k13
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xffffffff00000000
def Jb : Nat := 0xf0f0f0f0f0f0f0f0
def Jc : Nat := 0xaaaaaaaaaaaaaaaa
def Jd : Nat := 0xcccccccccccccccc
def Je : Nat := 0xffff0000ffff0000
def Jf : Nat := 0xff00ff00ff00ff00
def Jg : Nat := 0xffffffffff00ff00
def Jh : Nat := 4294901760
def Ji : Nat := 0xa0a0a0a0a0a0a0a0
def Jj : Nat := 4278255360
def Jk : Nat := 0xf0f0f0f0f000f000
def Jl : Nat := 0x5050505050505050
def Jm : Nat := 0xffffffffffff0000
def Jn : Nat := 0x3232323232323232
def Jo : Nat := 0xecececececececec
def Jp : Nat := 0x0f0f0f0f0f000f00
def Jq : Nat := 0xeeeeeeeeeeeeeeee
def Jr : Nat := 0xfafafafafafafafa
def Js : Nat := 0x3030303030303030
def Jt : Nat := 0x0a0a0a0a0a0a0a0a
def Ju : Nat := 0x3333333333003300
def Jv : Nat := 0xf0f0f0f000000000
def Jw : Nat := 0x5555555500000000
def Jx : Nat := 0x0f0f0f0f00000000
def Jy : Nat := 0xfcfcfcfcfcfcfcfc
def Jz : Nat := 0x3333333300000000
def JA : Nat := 0xaaaaaaaaaa00aa00
def JB : Nat := 0x5555555555005500
def JC : Nat := 0x2222222222222222
def JD : Nat := 0xaaaaaaaa00000000
def JE : Nat := 0xfffffffff0f0f0f0
def JF : Nat := 0xf000f000f000f000
def JG : Nat := 0xe0e0e0e0e0e0e0e0
def JH : Nat := 4042322160
def JI : Nat := 0xafafafafaf00af00
def JJ : Nat := 0x00ff000000ff0000
def JK : Nat := 0xf0f00000f0f00000
def JL : Nat := 0x5050505050005000
def JM : Nat := 0xf0f00000f0ff0000
def JN : Nat := 0x00f000f000f000f0
def JO : Nat := 0x3333333330303030
def JP : Nat := 0x0f000f000f000f00
def JQ : Nat := 0x5f5f5f5f5f005f00
def JR : Nat := 0xffffffffcccccccc
def JS : Nat := 0x5555555550505050
def JT : Nat := 0xfafafafafa00fa00
def JU : Nat := 0x3300330033003300
def JV : Nat := 0xf0f0f0f00000f0f0
def JW : Nat := 0xf5f5f5f5f0f0f0f0
def JX : Nat := 0xfff0fff0ff00ff00
def JY : Nat := 0xaaaaaaaaffffaaaa
def JZ : Nat := 0x5a5a5a5a5a5a5a5a
def J0 : Nat := 0xcfcfcfcf00000000
def J1 : Nat := 0xfafafafaaaaaaaaa
def J2 : Nat := 0xfff0fff0fff0fff0
def J3 : Nat := 0x5f5f5f5f00000000
def J4 : Nat := 0xa0a0a0a0f0f0f0f0
def J5 : Nat := 0xfffffffff0f00000
def J6 : Nat := 0xfffffffff0ff0000
def J7 : Nat := 0x3232323232223222
def J8 : Nat := 0x3333000033330000
def J9 : Nat := 0xcc00cc00ff00ff00
def Ka : Nat := 0xcccc0000ffff0000
def Kb : Nat := 0x0f000f00ff00ff00
def Kc : Nat := 0xaaaaaaaaff00ff00
def Kd : Nat := 0xdddddddd00000000
def Ke : Nat := 0xfafafafa00000000
def Kf : Nat := 0xff0fff0fff00ff00
def Kg : Nat := 0xffffffffaaaaaaaa
def Kh : Nat := 0x0f0f0000ffff0000
def Ki : Nat := 0xfafafafafaaafaaa
def Kj : Nat := 0xff00ff00ffffff00
def Kk : Nat := 0x00ff00ff00000000
def Kl : Nat := 0x0e0e0e0e0e0e0e0e
def Km : Nat := 0xccff0000ccff0000
def Kn : Nat := 0xf000f000ff00ff00
def Ko : Nat := 0xf0f00000ffff0000
def Kp : Nat := 0xff33ff33ff00ff00
def Kq : Nat := 0xffccffccffccffcc
def Kr : Nat := 0x1010101010101010
def Ks : Nat := 0x3030303030003000
def Kt : Nat := 0xa0a0a0a0a000a000
def Ku : Nat := 0xa0a0a0a0a0f0a0f0
def Kv : Nat := 0xcccccccccc00cc00
def Kw : Nat := 0xfffffffff000f000
def Kx : Nat := 0x0f0f0f0ff0f0f0f0
def Ky : Nat := 0x50505050f0f0f0f0
def Kz : Nat := 0xafafafafaaaaaaaa
def KA : Nat := 0xafafafafafaaafaa
def KB : Nat := 0xbabababababababa
def KC : Nat := 0xf0f0f0f0fffff0f0
def KD : Nat := 0x0f0f00000f0f0000
def KE : Nat := 0xa0a0a0a0a0aaa0aa
def KF : Nat := 0xaaaaaaaaa0a0a0a0
def KG : Nat := 0xaaaaaaaaffaaffaa
def KH : Nat := 0xecececececeeecee
def KI : Nat := 0xf0ff0000f0ff0000
def KJ : Nat := 0xffff000000ff0000
def KK : Nat := 0x5050505050f050f0
def KL : Nat := 0xa0a0a0a0ffffa0a0
def KM : Nat := 0xddddddddcccccccc
def KN : Nat := 0xf0f0f0f0a0a0a0a0
def KO : Nat := 0xfafafafaf0f0f0f0
def KP : Nat := 0xff000000ff000000
def KQ : Nat := 0xff00ff0000000000
def KR : Nat := 0xff55ff55ff00ff00
def KS : Nat := 2863311530
def KT : Nat := 0x5454545454545454
def KU : Nat := 0x55555555ff00ff00
def KV : Nat := 0xaa00aa00ff00ff00
def KW : Nat := 0xcccccccceeeeeeee
def KX : Nat := 0xcfcfcfcfcccccccc
def KY : Nat := 0xeeeeeeeeee00ee00
def KZ : Nat := 0xfcfcfcfccccccccc
def K0 : Nat := 0x0a0a0a0a0aaa0aaa
def K1 : Nat := 0x0f0f0f0fff00ff00
def K2 : Nat := 0xaaaa0000ffff0000
def K3 : Nat := 0xc8c8c8c8c8c8c8c8
def K4 : Nat := 0xd0d0d0d0d0d0d0d0
def K5 : Nat := 0xdcdcdcdcdcdcdcdc
def K6 : Nat := 0xf0f0f0f000f000f0
def K7 : Nat := 0xf0f0f0f0ff00ff00
def K8 : Nat := 0xfcfcfcfcfc00fc00
def K9 : Nat := 0xffff000000000000
def Qa : Nat := 0x5555000055550000
def Qb : Nat := 0xaa00aa00aa00aa00
def Qc : Nat := 0xaaaa0000aaaa0000
def Qd : Nat := 0xaaaaaaaa0000aaaa
def Qe : Nat := 0xf2f2f2f2f2f2f2f2
def Qf : Nat := 0xfcfcfcfcfcccfccc
def Qg : Nat := 0x00f000f000ff00f0
def Qh : Nat := 0x00ff0000ffff0000
def Qi : Nat := 0x3232323230303030
def Qj : Nat := 0x50505050ff50ff50
def Qk : Nat := 0x5555555544444444
def Ql : Nat := 0xa0a0a0a0f0f0a0a0
def Qm : Nat := 0xa0a0a0a0ffa0ffa0
def Qn : Nat := 0xcccc0000ccff0000
def Qo : Nat := 0xcececececececece
def Qp : Nat := 0xcfcfcfcfcf00cf00
def Qq : Nat := 0xf0f0f0f0c0c0c0c0
def Qr : Nat := 0xfa00fa00fa00fa00
def Qs : Nat := 0xfafafafa00fa00fa
def Qt : Nat := 0xff000000ffff0000
def Qu : Nat := 0xffffffff00ff0000
def Qv : Nat := 0xffffffff30303030
def Qw : Nat := 0x00aa00aa00aa00aa
def Qx : Nat := 0x0f0f0f0f0c0c0c0c
def Qy : Nat := 0x1111111111001100
def Qz : Nat := 0x3232323232303230
def QA : Nat := 0x5500550055005500
def QB : Nat := 0xaaaaaaaa00aa00aa
def QC : Nat := 0xaafaaafaaafaaafa
def QD : Nat := 0xecececececcceccc
def QE : Nat := 0xf000f000ff00f000
def QF : Nat := 0xf050f050f050f050
def QG : Nat := 0xf0a0f0a0f0a0f0a0
def QH : Nat := 0xf0f0f0f0fff0fff0
def QI : Nat := 0xfafa0000fafa0000
def QJ : Nat := 0xfefefefefefefefe
def QK : Nat := 0xffaaffaaffaaffaa
def QL : Nat := 0xffff3333ffff0000
def QN : Nat := 0x0000ff00ff00ff00
def QO : Nat := 0x0a0a0a0aff0aff0a
def QP : Nat := 0x0c0c0c0c0c0c0c0c
def QQ : Nat := 0x3232323232003200
def QR : Nat := 0x5050000050ff0000
def QS : Nat := 0xaaaaaaaafafafafa
def QT : Nat := 0xeeeeeeeecccccccc
def QU : Nat := 0xf0f0f0f050505050
def QV : Nat := 0xf0f0f0f0ffff0000
def QW : Nat := 0xf5f5f5f5f500f500
def QX : Nat := 0xfaaafaaafaaafaaa
def QY : Nat := 0xfafafafa0000fafa
def QZ : Nat := 0xfafafafafaf0faf0
def Q0 : Nat := 0xff00ff000000ff00
def Q1 : Nat := 0xffffff00ff00ff00
def Q2 : Nat := 0x0505050505000500
def Q3 : Nat := 0x0a0a0a0affff0a0a
def Q4 : Nat := 0x0f0f0f0f0a0a0a0a
def Q5 : Nat := 0x1212121212121212
def Q6 : Nat := 0x50505050ffff5050
def Q7 : Nat := 0x50f050f050f050f0
def Q8 : Nat := 0xa0a0a0a0f0a0f0a0
def Q9 : Nat := 0xa0f0a0f0a0f0a0f0
def Va : Nat := 0xafafafafa0a0a0a0
def Vb : Nat := 0xcdcdcdcd00000000
def Vc : Nat := 0xcdcdcdcdcdcccdcc
def Vd : Nat := 0xececececec00ec00
def Ve : Nat := 0xf5f5f5f5f5f0f5f0
def Vf : Nat := 0xfafaaaaafafaaaaa
def Vg : Nat := 0xffff5555ffff0000
def Vh : Nat := 0xfffff0f0ffff0000
def Vi : Nat := 0xffffffff50ff0000
def Vj : Nat := 0x00aa00aa00ff00aa
def Vk : Nat := 0x00fa00fa00fa00fa
def Vl : Nat := 0x0303030303000300
def Vm : Nat := 0x0f0a0f0a0f0a0f0a
def Vn : Nat := 0x5550555055505550
def Vo : Nat := 0x8888888888888888
def Vp : Nat := 0xa0a0a0a0aaaaaaaa
def Vq : Nat := 0xaa00aa00ff00aa00
def Vr : Nat := 0xafaaafaaafaaafaa
def Vs : Nat := 0xafafafaf00000000
def Vt : Nat := 0xccccccccc0c0c0c0
def Vu : Nat := 0xcfcfcfcfcfcccfcc
def Vv : Nat := 0xdddddddddd00dd00
def Vw : Nat := 0xececececeeeeeeee
def Vx : Nat := 0xeeeeeeee00000000
def Vy : Nat := 0xf0f0f0f0fafafafa
def Vz : Nat := 0xf0faf0faf0faf0fa
def VA : Nat := 0xf5f5f5f5f000f000
def VB : Nat := 0xffffffff33003300
def VC : Nat := 0x0a0a0a0a0f0f0a0a
def VD : Nat := 0x0a0a0a0aaaaaaaaa
def VE : Nat := 0x0f000f00ffff0f00
def VF : Nat := 0x0f0fffff00000000
def VG : Nat := 0x1313131300000000
def VH : Nat := 0x1f1f1f1f1f001f00
def VI : Nat := 0x5050505055555050
def VJ : Nat := 0x50505050f050f050
def VK : Nat := 0x55555555ffff0000
def VL : Nat := 0x55ff000055ff0000
def VM : Nat := 0xaaaaaaaaffff0000
def VN : Nat := 0xaaaaaaaaffffaa00
def VO : Nat := 0xaf00af00af00af00
def VP : Nat := 0xafafaaaaafafaaaa
def VQ : Nat := 0xddddddddddccddcc
def VR : Nat := 0xe0e0e0e0e0f0e0f0
def VS : Nat := 0xec00ec00ec00ec00
def VT : Nat := 0xecececececfcecfc
def VU : Nat := 0xeeeeeeeeeecceecc
def VV : Nat := 0xf0fff0fff0ff0000
def VW : Nat := 0xf5f0f5f0f5f0f5f0
def VX : Nat := 0xfaf0faf0faf0faf0
def VY : Nat := 0xfafafafaf000f000
def VZ : Nat := 0xfcfcfcfc00000000
def V0 : Nat := 0xffaaffaaff00ff00
def V1 : Nat := 0xffff0f0fffff0000
def V2 : Nat := 0xfffff0f0fffff0f0
def V3 : Nat := 0xffffffff0f000f00
def V4 : Nat := 0xffffffff32323232
def V5 : Nat := 0xffffffffa0a0a0a0
def V6 : Nat := 808464432
def V7 : Nat := 4008636142
def V8 : Nat := 4210752250
def V9 : Nat := 0x0f0f0f0fffff0000
def Xa : Nat := 0x0f0f0f0fffff0f00
def Xb : Nat := 0x0fff0fff00000000
def Xc : Nat := 0x3030303000000000
def Xd : Nat := 0x33003300ffff3300
def Xe : Nat := 0x3322332233223322
def Xf : Nat := 0x3333333330003000
def Xg : Nat := 0x3333333330300000
def Xh : Nat := 0x5050505000005050
def Xi : Nat := 0x50505050f0f05050
def Xj : Nat := 0x5050f0f05050f0f0
def Xk : Nat := 0x55005500ff00ff00
def Xl : Nat := 0x55550000ffff0000
def Xm : Nat := 0xa0a0a0a0aaaaa0a0
def Xn : Nat := 0xa0a0f0f0a0a0f0f0
def Xo : Nat := 0xccccccccfcfcfcfc
def Xp : Nat := 0xccfcccfcccfcccfc
def Xq : Nat := 0xccffccffccff0000
def Xr : Nat := 0xe0e0e0e0e0eee0ee
def Xs : Nat := 0xecec0000ecec0000
def Xt : Nat := 0xececececeeeeecec
def Xu : Nat := 0xeeeeeeeee0e0e0e0
def Xv : Nat := 0xefefefefef00ef00
def Xw : Nat := 0xf0f0f0f0e0e0e0e0
def Xx : Nat := 0xf1f1f1f1f1f0f1f0
def Xy : Nat := 0xf5f5f0f0f5f5f0f0
def Xz : Nat := 0xf5f5f5f500000000
def XA : Nat := 0xfafaf0f0fafaf0f0
def XB : Nat := 0xffffffff50505050
def XC : Nat := 0xffffffffccff0000
def XD : Nat := 0xfffffffffa00fa00
def XE : Nat := 1515870810
def XF : Nat := 4244438268
def XG : Nat := 0x0000ffcc0000ffcc
def XH : Nat := 0x00a000a000ff00a0
def XI : Nat := 0x00ec00ec00ec00ec
def XJ : Nat := 0x00ff00ffff00ff00
def XK : Nat := 0x00ff00ffffff0000
def XL : Nat := 0x0303030300000000
def XM : Nat := 0x05000500ff00ff00
def XN : Nat := 0x05050000ffff0000
def XO : Nat := 0x0a0a0a0a0f0a0f0a
def XP : Nat := 0x0afa0afa0afa0afa
def XQ : Nat := 0x0e0e0e0e0eee0eee
def XR : Nat := 0x0ff00ff00ff00ff0
def XS : Nat := 0x10101010f0f0f0f0
def XT : Nat := 0x1111111100000000
def XU : Nat := 0x1111111110101010
def XV : Nat := 0x1313131313001300
def XW : Nat := 0x2020202020202020
def XX : Nat := 0x2222222222002200
def XY : Nat := 0x2f2f2f2f2f002f00
def XZ : Nat := 0x3030303010101010
def X0 : Nat := 0x3232323230003000
def X1 : Nat := 0x3330333033303330
def X2 : Nat := 0x3333333310101010
def X3 : Nat := 0x3333333322222222
def X4 : Nat := 0x4444444444444444
def X5 : Nat := 0x5050505050fa50fa
def X6 : Nat := 0x50505050f000f000
def X7 : Nat := 0x50ff000050ff0000
def X8 : Nat := 0x5454545454fc54fc
def X9 : Nat := 0x5555000055ff0000
def Ya : Nat := 0x55555555aaaaaaaa
def Yb : Nat := 0x5a5a5a5a5a005a00
def Yc : Nat := 0x5a5a5a5a5a0a5a0a
def Yd : Nat := 0x5a5a5a5a5aaa5aaa
def Ye : Nat := 0x5f505f505f505f50
def Yf : Nat := 0x8a8a8a8a8a8a8a8a
def Yg : Nat := 0xa000a000ff00a000
def Yh : Nat := 0xa0a0a0a0f000f000
def Yi : Nat := 0xa0a0a0a0ffffa000
def Yj : Nat := 0xa8a8a8a8a8a8a8a8
def Yk : Nat := 0xaaaaaaaa00ff00aa
def Yl : Nat := 0xaaaaaaaaff00aa00
def Ym : Nat := 0xafa0afa0afa0afa0
def Yn : Nat := 0xafaf0000afaf0000
def Yo : Nat := 0xafafafafaa00aa00
def Yp : Nat := 0xbababababa00ba00
def Yq : Nat := 0xc0f0c0f0c0f0c0f0
def Yr : Nat := 0xc8c8c8c8c800c800
def Ys : Nat := 0xcceecceecceeccee
def Yt : Nat := 0xccffccff00000000
def Yu : Nat := 0xccffccffcccccccc
def Yv : Nat := 0xcdcdcdcdcccccccc
def Yw : Nat := 0xcdcdcdcdcd00cd00
def Yx : Nat := 0xd0d0d0d0d0f0d0f0
def Yy : Nat := 0xddddddddd0d0d0d0
def Yz : Nat := 0xdddddddddcdcdcdc
def YA : Nat := 0xe0e0e0e0e000e000
def YB : Nat := 0xe0e0e0e0e0c0e0c0
def YC : Nat := 0xecececececa0eca0
def YD : Nat := 0xefefefefa0a0a0a0
def YE : Nat := 0xefefefefe0e0e0e0
def YF : Nat := 0xefefefefefeeefee
def YG : Nat := 0xf010f010f010f010
def YH : Nat := 0xf0c0f0c0f0c0f0c0
def YI : Nat := 0xf0f0f0f000ff00f0
def YJ : Nat := 0xf0f0f0f0ff00f000
def YK : Nat := 0xf0fff0ff00000000
def YL : Nat := 0xf2f2f2f2f200f200
def YM : Nat := 0xf2f2f2f2f222f222
def YN : Nat := 0xf2f2f2f2f2f0f2f0
def YO : Nat := 0xf3f3f3f3f0f0f0f0
def YP : Nat := 0xfa0afa0afa0afa0a
def YQ : Nat := 0xfafaaaaaf0f00000
def YR : Nat := 0xfafafafaaa00aa00
def YS : Nat := 0xfafafafaaaaafafa
def YT : Nat := 0xfcfcfcfc54545454
def YU : Nat := 0xfcfcfcfca8a8a8a8
def YV : Nat := 0xfefefefefe00fe00
def YW : Nat := 0xff00ffff00000000
def YX : Nat := 0xff50ff50ff50ff50
def YY : Nat := 0xfffafffaff00ff00
def YZ : Nat := 0xffffffff00f000f0
def Y0 : Nat := 0xffffffff22222222
def Y1 : Nat := 0xffffffffaa00aa00
def Y2 : Nat := 0xffffffffaaaa0000
def Y3 : Nat := 0xffffffffe0e0e0e0

def s0_T : Nat := 0x2e2e2e2e2e2e2e2e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[Jc,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0xacacacacacacacac
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Jc,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x6666666666666666
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0x99f099f099f099f0
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (13107,3,[2,3,0],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (61440,3,[0,1],true) := mkSlice (w := 12) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(13107,3,[2,3,0],false),(52428,3,[0,2,3],false),(61440,3,[0,1],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,s3_s_2,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[4,5,6,7,8,11,12,15],[0,1,2,3,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [16,32,64,128,256,2048,4096,32768]
def s3_QM : List Nat := [1,2,4,8,512,1024,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 3 3 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[2,0,1,3]]
def s3_d_5 : List (List Nat) := [[Jc,Jd,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 5 [66051]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 1 = s3_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 0x9890989098909890
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (240,3,[0,1],true) := mkSlice (w := 4) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (61440,3,[0,1],true) := mkSlice (w := 12) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(240,3,[0,1],true),(61440,3,[0,1],true)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,128,2048,4096,32768]
def s4_QM : List Nat := [1,2,4,8,32,64,256,512,1024,8192,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s4_d_3 : List (List Nat) := [[Vo,Jq,Jb,Jf],[Jc,0xb0b0b0b0b0b0b0b0,Jd,Jf],[Jc,Jd,K4,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 3 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[JC,Jc,Jd,Jb,Jf],[X4,Jc,Jd,Jb,Jf],[Vo,Jc,Jd,Jb,Jf],[Jc,Jd,Jq,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 3) (nx := s4_x_3) (decHints s4_P 12 [0x0000012201031405]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 4 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[Jc,Jd,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 4) (nx := s4_x_4) (decHints s4_P 9 [269690182]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 0x0ee20ee20ee20ee2
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (255,3,[2,0,1],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (34952,3,[2,3],false) := mkSlice (w := 3) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(255,3,[2,0,1],false),(3855,3,[3,0,1],false),(34952,3,[2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,s5_s_2,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,5,6,7,9,10,11],[0,2,3,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,32,64,128,512,1024,2048]
def s5_QM : List Nat := [1,4,8,16,256,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 3 3 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[1,3,0,2,4]]
def s5_d_4 : List (List Nat) := [[Jc,Jd,Jb,Jf,J2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [1]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 1 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[Jc,Jd,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 1) (nx := s5_x_4) (decHints s5_P 5 [4900]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 1 = s5_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 0x8282828282828282
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (170,3,[1,2],true) := mkSlice (w := 1) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(170,3,[1,2],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,128]
def s6_QM : List Nat := [1,4,8,16,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 2 6 64 (ofL [65]) (ofL [4095]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1]]
def s6_d_3 : List (List Nat) := [[Jc,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x98989f9098989f90
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (65535,6,[0,1,3,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (4278255360,6,[4,2,0,1],true) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (255,4,[2,0,1],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (21845,3,[3,2,1],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SliceProp true s7_R s7_T (1426085120,3,[1,4,2],true) := mkSlice (w := 8) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_9 : SliceProp true s7_R s7_T (4026531840,3,[0,1],true) := mkSlice (w := 28) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(65535,6,[0,1,3,2],false),(16711935,6,[0,1,2,4],false),(4278255360,6,[4,2,0,1],true),(255,4,[2,0,1],false),(21845,3,[3,2,1],false),(43690,3,[1,3,2],false),(168430090,3,[1,3,4],false),(202116108,3,[0,3,4],false),(1426085120,3,[1,4,2],true),(4026531840,3,[0,1],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,s7_s_2,s7_s_3,s7_s_4,s7_s_5,s7_s_6,s7_s_7,s7_s_8,s7_s_9,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(7,[]),(3,[]),(6,[]),(4,[]),(5,[]),(0,[]),(8,[]),(1,[]),(2,[]),(1,[(0,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,7,8,9,10,11,12,15,19,20,23,27,28,31],[0,1,2,3,5,6,13,14,16,17,18,21,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,128,256,512,1024,2048,4096,32768,524288,1048576,8388608,134217728,268435456,2147483648]
def s7_QM : List Nat := [1,2,4,8,32,64,8192,16384,65536,131072,262144,2097152,4194304,16777216,33554432,67108864,536870912,1073741824]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 11 11 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,0,3,4,8,2,5,11,6,12,13,14,7,10,15,9],[16,17,18,19,20]]
def s7_d_5 : List (List Nat) := [[Js,Jc,Jd,Jf,V2],[Jl,Jc,Jd,Jf,V2],[Vo,Jc,Jd,Jb,Jf,V2],[Vo,Jq,Jb,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 15 [0x0303201010121067]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 4 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[JC,Jc,Jd,Jb,Jf,Je],[Js,Jc,Jd,Jb,Jf,Je],[X4,Jc,Jd,Jb,Jf,Je],[Jl,Jc,Jd,Jb,Jf,Je],[Vo,Jc,Jd,Jb,Jf,Je],[Ji,Jc,Jd,Jb,Jf,Je],[Jc,0xc0c0c0c0c0c0c0c0,Jd,Jb,Jf,Je],[Jc,Jd,Jq,Jb,Jf,Je],[Jc,Jd,Jb,Jf,V2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 4) (nx := s7_x_5) (decHints s7_P 88 [0x01401023031b033b,0x0106206412307125,0xb032b01209105014,0x0140103a2b1b2020,0x0210501401021235,0x079120a60615020b]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 9 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[Jc,Jd,Jb,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 9) (nx := s7_x_6) (decHints s7_P 19 [0xb840b15ba77b3b9b,0x000008b844b84916]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 1 = s7_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 0xead8ead8ead8ead8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (255,3,[1,2,0],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12336,3,[0,3],true) := mkSlice (w := 4) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(255,3,[1,2,0],false),(12336,3,[0,3],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,64,128,512,2048,8192,16384,32768]
def s8_QM : List Nat := [1,2,4,32,256,1024,4096]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,3,4,1,5]]
def s8_d_3 : List (List Nat) := [[Xe,Jc,Jb,Jf],[Jc,Jd,QF,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[Qw,Jc,Jd,Jb,Jf],[Jl,Jc,Jd,Jf],[Jc,Jd,Jb,Jf,QK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [4611]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[Jc,Jd,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 7 [1262085]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 1 = s8_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 0x02ca02ca02ca02ca
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (255,3,[1,0,2],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(255,3,[1,0,2],false),(43690,3,[3,2,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,64,128,512]
def s9_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4]]
def s9_d_3 : List (List Nat) := [[0x00cc00cc00cc00cc,Jc,Jd,Jb],[Jt,Jd,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[Jc,Jd,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 5 [131860]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 1 = s9_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 0x000a32ca000a32ca
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (65535,6,[0,2,1,3],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (2863311530,6,[3,4,2,1],true) := mkSlice (w := 1) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (858993459,5,[0,3,2,4],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (255,3,[1,0,2],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (20560,3,[1,3],false) := mkSlice (w := 4) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (41120,3,[1,3],false) := mkSlice (w := 5) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(65535,6,[0,2,1,3],false),(2863311530,6,[3,4,2,1],true),(858993459,5,[0,3,2,4],false),(255,3,[1,0,2],false),(13369548,3,[0,2,4],false),(20560,3,[1,3],false),(41120,3,[1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,s10_s_1,s10_s_2,s10_s_3,s10_s_4,s10_s_5,s10_s_6,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(4,[]),(5,[]),(2,[]),(0,[]),(0,[(1,2,3)]),(2,[(2,0,2)]),(3,[]),(1,[(3,0,2)]),(1,[(2,0,3),(3,4,2)]),(1,[(2,0,3)]),(1,[(1,0,3),(2,4,1)]),(1,[(1,0,3)]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,6,7,9,12,13,17,19],[0,2,4,5,8,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,64,128,512,4096,8192,131072,524288]
def s10_QM : List Nat := [1,4,16,32,256,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 14 14 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,0,3,2,15,14,16,4,5,7,10,17,18,19,6,8],[9,11,12,13,20]]
def s10_d_4 : List (List Nat) := [[XG,Jt,Jd,Jb,Jf],[Jt,Jd,YH,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 2 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[XG,Jc,Jd,Jb,Jf],[Jt,JU,Jd,Jb,Jf,Je],[Jt,Jd,Jb,Jf,Kq,Je],[Jc,Yq,Jd,Jb,Jf,Je],[Jc,Jd,YH,Jb,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 2) (nx := s10_x_4) (decHints s10_P 13 [0x0435b3514056b086]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 5 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[JN,Jc,Jd,Jb,Jf,Je],[Jt,Jd,Jb,Jf,Je],[Js,Jc,Jd,Jb,Jf,Je],[JU,Jc,Jd,Jb,Jf,Je],[Jc,Jd,JF,Jb,Jf,Je],[Jc,Jd,Jb,Jf,Kq,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 5) (nx := s10_x_5) (decHints s10_P 55 [0x101014b10202312b,0x0a0201210231463b,0xb0190312024a90b1,0x00058010101b2067]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 6 = s10_d_6.length := rfl
def s10_d_7 : List (List Nat) := [[Jc,Jd,Jb,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 6) (nx := s10_x_6) (decHints s10_P 14 [0x1b70b2b261248b9b,1873]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_7 : 1 = s10_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 0xa8acf0fca8acf0fc
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3435973836,5,[3,4,2,0],true) := mkSlice (w := 2) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (16711680,3,[0,1,2],false) := mkSlice (w := 16) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1145324612,3,[4,3,2],true) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(3435973836,5,[3,4,2,0],true),(16711680,3,[0,1,2],false),(1145324612,3,[4,3,2],true),(3422604288,3,[0,2,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,s11_s_1,s11_s_2,s11_s_3,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(2,[]),(0,[]),(0,[(2,0,2)]),(0,[(2,1,3)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,6,7,12,13,14,15,18,19,21,23,27,29,31],[0,1,8,9,10,11,16,17,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,64,128,4096,8192,16384,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648]
def s11_QM : List Nat := [1,2,256,512,1024,2048,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 6 6 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,4,6,7,8,9,10,11,13,14,16,12,15,17],[3,5,18,19]]
def s11_d_3 : List (List Nat) := [[0x5550fff05550fff0,Jd,Jb,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[0x000c000c000c000c,QP,Jc,Jb,Je],[0x0c000c000c000c00,QP,Jc,Jb,Je],[QP,JP,Jc,Jb,Je],[QP,Qa,Jb,Jf,Je],[QP,Qc,Jb,Jf,Je],[QP,Jc,Jb,J2,Je],[0x0c0ccccc0c0ccccc,Jc,Jb,Jf,Je],[KD,Qa,Jd,Jb,Jf],[Qa,Jd,Jb,J2,Je],[0x8c8c8c8c8c8c8c8c,Jc,Jb,Jf,Je],[Qc,Jd,JK,Jb,Jf],[Qc,Jd,Jb,J2,Je],[Jc,Jd,Jb,QI,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 4 [16693]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 13 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[QP,Jc,Jb,Jf,Je],[JP,Jc,Jd,Jb,Je],[KD,Jc,Jd,Jb,Jf,Je],[Jl,Jc,Jd,Jb,Jf,Je],[Qa,Jc,Jd,Jb,Jf,Je],[Qa,Jd,Jb,Jf,Je],[Qc,Jd,Jb,Jf,Je],[Jc,Jd,JK,Jb,Jf,Je],[Jc,Jd,Jb,Jr,Jf,Je],[Jc,Jd,Jb,J2,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 13) (nx := s11_x_4) (decHints s11_P 40 [0x3ba630169784538b,0x4b8202a00b76b201,0x0b4b17b02b11b1b0,313]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 10 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[Jc,Jd,Jb,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 10) (nx := s11_x_5) (decHints s11_P 20 [0x5b9802b20170b21b,28538286340]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 1 = s11_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 0xa888f0f0a888f0f0
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,21,29),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (11141290,3,[1,2,4],false) := mkSlice (w := 1) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(11141290,3,[1,2,4],false),(3422604288,3,[0,2,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,s12_s_1,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,12,13,14,15,19,23,27,29,31],[0,1,2,3,8,9,10,11,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,4096,8192,16384,32768,524288,8388608,134217728,536870912,2147483648]
def s12_QM : List Nat := [1,2,4,8,256,512,1024,2048,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4]]
def s12_d_4 : List (List Nat) := [[Qc,Jd,Jb,Jf,Je],[Jc,0xcccc0000cccc0000,Jb,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 2 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[Jc,Jd,Jb,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 2) (nx := s12_x_4) (decHints s12_P 9 [4311945732]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 0xeaeaefe0eaeaefe0
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (21845,3,[1,3,2],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(21845,3,[1,3,2],false),(202116108,3,[0,3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,s13_s_1,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,6,7,8,9,10,11,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,2,3,4,12,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,64,128,256,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s13_QM : List Nat := [1,2,4,8,16,4096,65536,262144,1048576,16777216,67108864,268435456]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,0,2]]
def s13_d_5 : List (List Nat) := [[Jc,Jd,Jb,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 4 [258]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 0xeeeaeef0eeeaeef0
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(21845,3,[1,2,3],false),(3342387,3,[0,2,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,s14_s_1,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,5,6,7,9,10,11,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,8,12,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s14_QM : List Nat := [1,2,4,8,256,4096,65536,262144,1048576,16777216,268435456]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2]]
def s14_d_5 : List (List Nat) := [[Jc,Jd,Jb,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 3 [18]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 1 = s14_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 0xeac2eac2eac2eac2
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (170,3,[1,2],true) := mkSlice (w := 1) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(170,3,[1,2],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_s_0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,6,7,9,11,13,14,15],[0,2,3,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,64,128,512,2048,8192,16384,32768]
def s15_QM : List Nat := [1,4,8,16,32,256,1024,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1]]
def s15_d_4 : List (List Nat) := [[Jc,Jd,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 1 = s15_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 0xeac8eac8eac8eac8
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s16_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[Jc,Jd,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def stop_T : Nat := 0xedededede0ffa000
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,28,30),(2,9,13),(3,5,13),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,2,5,4,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,8,[3,0,5,2,1],true) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6148914691236517205,7,[1,4,5,3,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,6,[2,0,4,1,3],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,6,[2,1,5,4,3],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (17361641481138401520,6,[0,1,4,5,3],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (56294136361779,6,[0,2,5,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14355442858917939,6,[0,2,4,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689292520605548544,6,[3,5,0,2],true) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18374686483949813760,6,[2,1,5,0],false) := mkSlice (w := 24) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (280375465148160,5,[5,0,2,1],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (6148820867675914240,5,[3,2,5,1],true) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (187647121205930,4,[2,5,1,3],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (264913582878960,4,[0,5,1,3],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (572662306,3,[2,4,3],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (808464432,3,[0,4,3],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (2290649224,3,[2,4,3],false) := mkSlice (w := 3) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (844437815230467,3,[4,5,0],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (2814792717434890,3,[1,4,5],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (4785147619639313,3,[4,5,2],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (9570295239278626,3,[2,4,5],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (13511005043687472,3,[0,4,5],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (22518341739479120,3,[1,4,5],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (217017207094444032,3,[0,3,5],true) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (723390690314813440,3,[3,5,1],true) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1229764173535182848,3,[2,3,5],true) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (6124895494649937920,3,[1,5,2],false) := mkSlice (w := 24) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (219043332096,3,[0,2],true) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (14355223812243456,3,[0,2],true) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3674937295934324736,3,[0,2],true) := mkSlice (w := 56) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,8,[0,2,5,4,3],false),(18446462603027742720,8,[3,0,5,2,1],true),(6148914691236517205,7,[1,4,5,3,2],false),(4294967295,6,[2,0,4,1,3],false),(12297829382473034410,6,[2,1,5,4,3],false),(17361641481138401520,6,[0,1,4,5,3],false),(56294136361779,6,[0,2,5,3],false),(14355442858917939,6,[0,2,4,5],false),(3689292520605548544,6,[3,5,0,2],true),(18374686483949813760,6,[2,1,5,0],false),(280375465148160,5,[5,0,2,1],false),(6148820867675914240,5,[3,2,5,1],true),(187647121205930,4,[2,5,1,3],false),(264913582878960,4,[0,5,1,3],false),(572662306,3,[2,4,3],false),(808464432,3,[0,4,3],false),(2290649224,3,[2,4,3],false),(844437815230467,3,[4,5,0],false),(2814792717434890,3,[1,4,5],false),(4785147619639313,3,[4,5,2],false),(9570295239278626,3,[2,4,5],false),(13511005043687472,3,[0,4,5],false),(22518341739479120,3,[1,4,5],false),(217017207094444032,3,[0,3,5],true),(723390690314813440,3,[3,5,1],true),(1229764173535182848,3,[2,3,5],true),(6124895494649937920,3,[1,5,2],false),(219043332096,3,[0,2],true),(14355223812243456,3,[0,2],true),(3674937295934324736,3,[0,2],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,stop_s_26,stop_s_27,stop_s_28,stop_s_29,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(27,[]),(16,[]),(18,[]),(29,[]),(15,[]),(26,[]),(11,[]),(3,[]),(22,[]),(9,[]),(6,[]),(4,[]),(23,[]),(7,[]),(2,[]),(5,[]),(12,[]),(2,[(1,2,3)]),(9,[(2,0,3)]),(6,[(0,0,1)]),(9,[(1,0,3)]),(9,[(1,0,3),(2,4,1)]),(2,[(2,1,2)]),(24,[]),(14,[]),(13,[]),(19,[]),(2,[(3,2,3)]),(8,[]),(28,[]),(0,[(0,0,1)]),(0,[]),(0,[(1,2,4)]),(2,[(3,0,4)]),(3,[(0,0,4)]),(1,[]),(1,[(1,1,3),(2,5,4)]),(2,[(2,1,2),(1,2,3)]),(1,[(3,1,3)]),(10,[]),(9,[(3,0,2)]),(0,[(1,2,4),(0,0,1)]),(21,[]),(1,[(1,1,3)]),(0,[(0,1,2)]),(1,[(2,0,2)]),(3,[(0,1,4)]),(0,[(1,0,1)]),(0,[(3,0,1)]),(1,[(0,2,3)]),(2,[(3,2,3),(2,1,2)]),(1,[(2,2,3)]),(1,[(2,0,2),(0,1,3)]),(1,[(3,1,2)]),(0,[(3,1,2)]),(2,[(3,0,4),(1,2,3)]),(0,[(3,0,2)]),(2,[(0,2,4)]),(6,[(3,0,1)]),(2,[(3,2,3),(1,1,2)]),(0,[(0,0,2)]),(0,[(2,0,1)]),(2,[(3,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2),(1,1,3)]),(2,[(2,1,2),(0,5,3)]),(1,[(2,0,2),(3,1,3)]),(6,[(2,0,1)]),(6,[(1,0,1)]),(1,[(1,1,3),(0,5,2)]),(2,[(2,1,2),(3,0,4)]),(1,[(2,0,2),(1,1,3),(2,6,4)]),(1,[(2,0,2),(0,1,3),(1,6,4)]),(2,[(3,2,3),(3,5,1)]),(2,[(1,0,2)]),(17,[]),(9,[(2,0,3),(3,4,2)]),(2,[(2,1,2),(2,5,3)]),(2,[(3,2,4)]),(1,[(3,1,3),(3,5,2)]),(0,[(3,0,2),(1,2,4)]),(0,[(1,0,1),(0,0,1)]),(20,[]),(2,[(0,0,4)]),(1,[(0,1,2),(1,5,3),(3,4,6)]),(1,[(2,0,2),(1,1,3),(0,6,2)]),(1,[(0,1,3),(3,5,2),(3,6,0)]),(1,[(2,0,2),(0,1,3),(3,6,2)]),(1,[(2,0,2),(0,1,3),(1,5,6)]),(0,[(3,1,2),(1,2,4)]),(2,[(2,1,2),(0,0,4)]),(2,[(0,0,4),(1,2,3)]),(25,[]),(2,[(3,0,4),(1,1,2)]),(2,[(3,0,2),(3,5,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[13,15,16,17,18,19,20,21,22,23,29,30,31,32,34,35,37,38,39,40,42,43,45,46,47,48,50,51,53,54,55,56,58,59,61,62,63],[0,1,2,3,4,5,6,7,8,9,10,11,12,14,24,25,26,27,28,33,36,41,44,49,52,57,60])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8192,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,536870912,1073741824,2147483648,4294967296,17179869184,34359738368,137438953472,274877906944,549755813888,1099511627776,4398046511104,8796093022208,35184372088832,70368744177664,140737488355328,281474976710656,1125899906842624,2251799813685248,9007199254740992,18014398509481984,36028797018963968,72057594037927936,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,16384,16777216,33554432,67108864,134217728,268435456,8589934592,68719476736,2199023255552,17592186044416,562949953421312,4503599627370496,144115188075855872,1152921504606846976]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 95 95 134217727 37 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,4,3,2,7,5,8,6,11,9,12,15,10,23,13],[29,14,24,16,17,18,19,20,25,42,75,26,22,21,27,28],[82,34,58,33,39,37,57,30,36,49,51,32,40,41,44,54],[35,38,48,53,68,47,43,46,92,50,45,67,31,62,56,78],[97,113,52,55,146,74,96,100,111,144,59,103,114,61,99,102],[106,110,115,116,224,98,101,126,127,131,177,64,66,104,105,107],[108,109,124,130,133,149,153,158,194,196,221,112,134,145,147,152],[154,157,163,165,176,183,184,185,195,210,218,222,232,252,273,504],[604,60,63,71,95,118,125,128,129,139,150,151,155,162,175,186],[192,199,209,214,215,225,226,233,241,244,253,259,261,271,272,275],[369,1066,1667,65,70,72,120,121,122,132,136,137,140,142,143,164],[169,172,187,190,193,197,200,211,213,219,220,234,235,240,242,255],[266,267,269,285,343,344,356,376,402,409,491,119,123,135,141,148],[159,168,173,182,189,191,198,203,205,206,207,208,223,227,229,230],[231,236,239,243,250,254,257,260,263,265,274,276,286,287,337,368],[399,400,426,497,527,535,559,560,561,613,615,741,746,69,79,117],[156,160,161,167,171,174,179,181,188,202,204]]
def stop_d_3 : List (List Nat) := [[Jc,KH,Jk,J6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[Jp,Jc,Jo,J6,Jg],[Jp,Jc,KH,J6,Jg],[J7,JQ,Jk,Je,Ja],[J7,Jc,JM,Jk,Ja],[J7,JI,Jk,Je,Ja],[Jn,JQ,JF,Je,Ja],[Jn,JQ,Jk,Je,Ja],[Jn,Ji,Je,J5,Jg],[Jn,JI,Jk,Je,Ja],[Ju,Jc,JI,Jb,Vi],[JB,JI,Jd,Jb,Vi],[KE,Jc,Jd,Jk,J6],[Jc,JI,Jd,Jk,Vi],[Jc,QD,JM,Jk,Ja],[Jc,Jo,JM,Jk,Ja],[Jc,Jo,Jb,J6,Jg],[Jc,KH,JM,Jk,Ja],[Jc,KH,Jb,J6,Jg],[JI,Jd,Kd,Jk,Je],[JI,Jd,VA,Je,Ja],[JI,Vc,Jk,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 6 [0x0000e94f0294fb0f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 21 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[XE,Q5,Jb,Jf,Je,Ja],[Jj,Jh,Jn,Jc,Jb,Jg],[Jj,Jh,Jc,Jo,Jb,Jg],[Jj,Jz,Ji,Jq,Jb,Jm],[Jj,Jz,Jc,JG,Jb,Jm],[Jh,Qg,Jc,Jo,Jb,Ja],[Jh,Qg,Jc,Xt,Jb,Ja],[Jh,Jp,Jc,Jo,Jf,Ja],[Jh,Jp,Jc,Jo,Ja,Jg],[Jh,Jp,Jc,KH,Jf,Ja],[Jh,Jp,Jc,KH,Ja,Jg],[Jh,Q5,JZ,Jb,Jf,Ja],[Jh,J7,Jc,Jk,Jf,Ja],[Jh,J7,Jc,Jk,Ja,Jg],[Jh,Qz,JA,Jb,Ja,Jg],[Jh,Jn,Ji,JF,Jf,Ja],[Jh,Jn,JA,Jb,Ja,Jg],[Jh,Jn,Jc,Jk,Jf,Ja],[Jh,Jn,Jc,Jk,Ja,Jg],[Jh,JZ,Jd,JF,Jf,Ja],[Jh,JQ,Jc,Jd,Jk,Ja],[Jh,Qm,Jc,Jd,Jb,Jg],[Jh,KL,Jc,Jd,Jb,0xffffffffff00a000],[Jh,Jc,JI,Jd,Jk,Ja],[Jh,Jc,Vd,Jb,Jf,Ja],[Jh,Jc,Vd,Jb,Ja,Jg],[Jh,Jc,YC,Jb,Ja,Jg],[Jh,Jc,QD,Jk,Jf,Ja],[Jh,Jc,QD,Jk,Ja,Jg],[Jh,Jc,Jo,QE,Jb,Ja],[Jh,Jc,Jo,YG,Jf,Ja],[Jh,Jc,Jo,Jk,Jf,Ja],[Jh,Jc,Jo,Jk,Ja,Jg],[Jh,Jc,Xt,QE,Jb,Ja],[Q2,JI,Jd,Jk,Je,Ja],[Jt,Ju,JI,Jb,Je,Ja],[Jt,JI,Jd,Jk,Je,Ja],[K0,Jc,Jd,JM,Jk,Ja],[K0,JI,Jd,Jk,Je,Ja],[VE,Jc,Jo,Jb,Jf,Ja],[Jp,Ks,Jc,K8,Je,Ja],[Jp,QQ,Jc,JT,Je,Ja],[Jp,J7,Jc,Jk,Je,Ja],[Jp,JL,Jd,JT,Je,Ja],[Jp,Jl,Jc,Jd,J6,Jg],[Jp,Ji,Jc,Jd,J6,Jg],[Jp,KE,Jc,Jd,J6,Jg],[Jp,Jc,KA,Jd,J6,Jg],[Jp,Jc,Jd,Jk,J6],[Jp,Jc,QD,Jk,Je,Ja],[Jp,Jc,Jo,JM,Ja,Jg],[Jp,Jc,Jo,Jk,Je,Ja],[Jp,Jc,KH,JM,Ja,Jg],[Jp,Jc,KH,Jk,Je,Ja],[Jp,Jc,Jq,K8,Je,Ja],[Q5,JZ,Jb,Je,Ja,Jg],[VH,JA,Jd,Jb,Je,Ja],[VH,Jc,Jd,Jk,Je,Ja],[JC,Jc,Qp,Jk,Je,Ja],[JC,JI,Jd,Jk,Je,Ja],[XY,Jc,Jd,Jk,Je,Ja],[Ks,Jc,Kd,Jk,Je,Jg],[Js,Jc,Kd,Jk,Je,Jg],[X0,Jc,Jk,Jf,Je,Ja],[X0,Jc,Jk,Je,Ja,Jg],[Qi,Jc,Jk,Jf,Je,Ja],[Qi,Jc,Jk,Je,Ja,Jg],[QQ,Ji,Jb,Jf,Je,Ja],[QQ,Ji,Jb,Je,Ja,Jg],[J7,JL,Jk,Je,Ja,Jg],[J7,Jl,Jk,Je,Ja,Jg],[J7,Kt,Jk,Je,Ja,Jg],[J7,Kt,Jb,Je,Ja,Jg],[J7,Ji,Jk,Je,Ja,Jg],[J7,Ji,Jb,Je,Ja,Jg],[J7,Jc,Vb,Jk,Je,Jg],[J7,Jc,Jk,Je,0xffffffff32223222,Jg],[Qz,KK,Jb,Je,Ja,Jg],[Qz,JA,Vb,Jb,Je,Jg],[Qz,JA,Jb,Je,0xffffffff32303230,Jg],[Jn,0x32323232ff00ff00,Jc,Jb,Je,Jg],[Jn,JL,Jk,Je,Ja,Jg],[Jn,Jl,Jk,Je,Ja,Jg],[Jn,KK,Jb,Je,Ja,Jg],[Jn,X5,Jb,Je,Ja,Jg],[Jn,JQ,Jb,Jf,Je,Ja],[Jn,JQ,Jb,Je,Ja,Jg],[Jn,Kt,Jk,Je,Ja,Jg],[Jn,Ji,JF,Je,Ja,Jg],[Jn,Ji,JK,Je,Ja,Jg],[Jn,Ji,Jk,Je,Ja,Jg],[Jn,Ji,Jf,Je,Ja,Kw],[Jn,Ji,Jf,Je,Ja,J5],[Jn,Ku,Jb,Je,Ja,Jg],[Jn,JA,Vb,Jb,Je,Jg],[Jn,JA,Jb,Je,V4,Jg],[Jn,Jc,Vb,Jk,Je,Jg],[Jn,Jc,Jk,Je,V4,Jg],[Jn,Jc,Jb,Je,J5,Jg],[Jn,JI,Jb,Je,Ja,Jg],[Ju,QR,Jc,JI,Jb,Ja],[Ju,JZ,Jb,Jf,Je,Ja],[Ju,JZ,Jb,Je,Ja,Jg],[Ju,Ji,Kc,Jb,Je,Ja],[Ju,Ji,KY,Jb,Je,Ja],[0x3737373737003700,JA,Jb,QZ,Je,Ja],[QR,JL,Jc,Jd,Jk,Ja],[QR,Jl,Jc,Jd,Jk,Ja],[QR,JB,JI,Jd,Jb,Ja],[QR,Jc,JI,Jd,Jk,Ja],[JL,Jc,Jd,JM,Jk,Ja],[JL,Kc,Jd,Jk,Je,Ja],[JL,Jd,Kd,Jk,Je,Jg],[JL,Jd,VA,Je,Ja,Jg],[Jl,Jc,Jd,JM,Jk,Ja],[Jl,Jc,Jd,Jb,Vi,Jg],[Jl,Jc,Jd,Jb,J6,Jg],[Jl,Kc,Jd,Jk,Je,Ja],[Jl,VN,Jd,Jb,Ja,Jg],[Jl,Jd,Kd,Jk,Je,Jg],[Jl,Jd,VA,Je,Ja,Jg],[KK,VN,Jd,Jb,Ja,Jg],[KK,Jd,JW,Je,Ja,Jg],[Jw,JQ,Jd,Jk,Je,Ja],[Jw,JI,Jd,Jk,Je,Ja],[KU,JI,Jd,Jb,Je,Ja],[Yb,Jd,Jb,Jf,Je,Ja],[Yb,Jd,Jb,Je,Ja,Jg],[Yc,Jd,Jk,Je,Ja,Jg],[Yc,Jd,Jb,Je,Ja,Jg],[JZ,Jd,JF,Je,Ja,Jg],[JZ,Jd,Jk,Je,Ja,Jg],[JZ,Jd,Jf,Je,Ja,Kw],[Yd,Jd,Jk,Je,Ja,Jg],[Yd,Jd,Jb,Je,Ja,Jg],[0x5a5a5a5a5afa5afa,Jd,Jk,Je,Ja,Jg],[JQ,Kc,Jd,Jb,Je,Ja],[JQ,Jd,KY,Jb,Je,Ja],[JQ,Jd,Jq,Jk,Je,Ja],[JQ,Jd,JF,Jr,Je,Ja],[JQ,Jd,Jk,Ki,Je,Ja],[JQ,Jd,Jk,Jr,Je,Ja],[JQ,Jd,Jb,JT,Je,Ja],[Kt,Jc,Jd,JM,Jk,Ja],[Kt,Kc,Jd,Jk,Je,Ja],[Ji,Jc,Jd,JM,Jk,Ja],[Ji,Jc,Jd,Jb,J6,Jg],[Ji,Kc,Jd,Jk,Je,Ja],[Ji,Jd,Jr,Je,J5,Jg],[KE,Jc,Jd,JM,Jk,Ja],[KE,Jc,Jd,Jb,J6,Jg],[Ku,Kc,Jd,Jb,Je,Ja],[Ku,Vc,Jb,Je,Ja,Jg],[Yi,Jc,Jd,Jk,Jf,Ja],[Yi,Jc,Jd,Jk,Ja,Jg],[0xa5a5a5a5a500a500,Jd,Jb,Je,Ja,Jg],[0xa5a5a5a5a5f0a5f0,Jd,Jb,Je,Ja,Jg],[JD,JI,Jd,Jk,Je,Ja],[Jc,Va,Jd,Jb,Jg,Jm],[Jc,JI,Jd,Jb,Vi,Jg],[Jc,KA,Jd,JM,Jk,Ja],[Jc,KA,Jd,Jb,J6,Jg],[Jc,0xafafafafffffaf00,Jd,Jb,Ja,Jg],[Jc,Jd,YD,Jb,Je,Jg],[Jc,Jd,Xv,Jk,Je,Ja],[Jc,Jd,JM,Jk,Ki,Ja],[Jc,Qp,Jk,Qf,Je,Ja],[Jc,Jo,JM,Jb,Ja,Jg],[Jc,Jo,Jb,KI,Ja,Jg],[Jc,Jo,Jb,VV,Jf,Ja],[Jc,Jo,Jb,Jf,Ja,J6],[Jc,Jo,Jb,Je,J5,Jg],[Jc,Jo,Jb,JE,Jg,Jm],[Jc,KH,JM,Jb,Ja,Jg],[JY,Jo,Jb,Jf,Kj,Ja],[JI,Jd,Kd,Jb,Je,Jg],[JI,Jd,Jq,Jk,Je,Ja],[JI,Jd,Jk,Ki,Je,Ja],[JI,Jd,Jk,Jr,Je,Ja],[JI,Jd,Jb,QW,Je,Ja],[JI,Jd,Jb,JT,Je,Ja],[JI,Jd,JW,Je,Ja,Jg],[JI,Vc,Jb,Je,Ja,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 21) (nx := stop_x_4) (decHints stop_P 88 [0x94f2a1f2c71f081f,0x62f52f051fb0f51f,0x2d0fb0fd0f62f94f,0x0f50f31f31f2060f,0xb1fb1fc0f01f01f5,0x41f20b4b1f41fc0f,0x2f022f01f141f28b,0x11f60f11f60f42f3,0xfb1f50fc0f0b411f,0x41f61f262f020352,0x32f051f03f51fd0f,0x462f61fa1f42f22f,0x60f1d0f03f61f61f,0x000071f11f01f31f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 183 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[XE,JZ,Jd,Jb,Jf,Je,Ja],[JH,Jh,Jc,Jo,Jb,Jf,Ja],[JH,Jn,Ji,Jf,Je,Ja],[JH,JZ,Jd,Jf,Je,Ja],[JH,Jc,Jo,Jb,Je,Ja,Jg],[Jj,Jh,Jt,Jc,Jd,Jb,Jg],[Jj,Jh,QO,Jc,Jd,Jb,Ja],[Jj,Jh,Q3,Jc,Jd,Jb,Ja],[Jj,Jh,Jn,Jc,Jb,Jf,Ja],[Jj,Jh,Jn,Jc,Jb,Je,Ja],[Jj,Jh,Jn,Jc,Jb,Ja],[Jj,Jh,Jl,Qd,Jd,Jb,Ja],[Jj,Jh,Jl,QB,Jd,Jb,Ja],[Jj,Jh,Jl,Jc,Jd,Jb,Jg],[Jj,Jh,VJ,Jc,Jd,Jb,Ja],[Jj,Jh,Xi,Jc,Jd,Jb,Ja],[Jj,Jh,Qj,Jc,Jd,Jb,Ja],[Jj,Jh,Q6,Jc,Jd,Jb,Ja],[Jj,Jh,Ji,Jc,Jd,Jb,Jg],[Jj,Jh,Ji,KG,Jd,Jb,Ja],[Jj,Jh,Ji,JY,Jd,Jb,Ja],[Jj,Jh,Ji,Jd,Jq,Jb,Ja],[Jj,Jh,Q8,Jc,Jd,Jb,Ja],[Jj,Jh,Ql,Jc,Jd,Jb,Ja],[Jj,Jh,Qm,Jc,Jd,Jb,Ja],[Jj,Jh,KL,Jc,Jd,Jb,Ja],[Jj,Jh,Jc,Jd,JG,Jb,Ja],[Jj,Jh,Jc,Jd,Jb,QY,Ja],[Jj,Jh,Jc,Jd,Jb,Qs,Ja],[Jj,Jh,Jc,Jd,Jb,Jr,Jg],[Jj,Jh,Jc,Jo,Jb,Jf,Ja],[Jj,Jh,Jc,Jo,Jb,Je,Ja],[Jj,Jh,Jc,Jo,Jb,Ja],[Jj,JJ,Jn,Jc,Jb,Je,Ja],[Jj,JJ,Jc,Jo,Jb,Je,Ja],[Jj,Jt,Ju,Jc,Jb,Je,Ja],[Jj,XO,Jl,Jd,Je,Ja],[Jj,QO,Jc,Jd,Jb,Ja,Jm],[Jj,Jx,Jc,Jd,Jk,Je],[Jj,Jp,Jc,Jd,Jv,Je],[Jj,Kx,Jc,Jd,Jb,Je],[Jj,Js,Jz,Jc,Jb,Jm],[Jj,Qi,Jc,Jb,Je,Ja],[Jj,0x3232323230323032,Jc,Jb,Je,Ja],[Jj,Jn,Jl,Jb,Je,Ja],[Jj,Jn,Ji,Jb,Je,Ja],[Jj,Jn,Jc,Jb,QI,Je,Ja],[Jj,Jn,Jc,Jb,Jf,Ja,Jm],[Jj,Jn,Jc,Jb,KJ,Je,Ja],[Jj,Jn,Jc,Jb,Je,Ja],[Jj,Jn,Jc,Jb,Je,Ja,Jg],[Jj,Jn,Jc,Jb,Je,Jg],[Jj,Jn,Jc,Jb,Ja,Jm],[Jj,0x3232323233323332,Jc,Jb,Je,Ja],[Jj,Jz,Ji,Jc,Jd,Jb,Jm],[Jj,Jz,Ji,Jq,Jb,Je,Ja],[Jj,Jz,Jc,JG,Jb,Je,Ja],[Jj,Jz,Jc,Jq,Jb,Jm],[Jj,Ju,Ji,Jc,Jb,Je,Ja],[Jj,Jl,QB,Jd,Jb,Ja,Jm],[Jj,Jl,Jd,JW,Je,Ja],[Jj,VJ,Jc,Jd,Jb,Ja,Jm],[Jj,Qj,Jc,Jd,Jb,Ja,Jm],[Jj,JB,JD,Jd,Jb,Je],[Jj,JZ,Jd,Jb,Je,Ja],[Jj,JQ,Jc,Jd,Jb,Je,Ja],[Jj,Ji,Jc,Ka,Jd,Jb,Ja],[Jj,Ji,Jc,Jd,Jb,Qt,Ja],[Jj,Ji,Jc,Jd,Jb,JR,Jm],[Jj,Ji,KG,Jd,Jb,Ja,Jm],[Jj,Ji,Jd,Jq,Jb,Ja,Jm],[Jj,Q8,Jc,Jd,Jb,Ja,Jm],[Jj,Qm,Jc,Jd,Jb,Ja,Jm],[Jj,KL,Jc,Jd,Jb,Je,Ja],[Jj,Jc,Jd,JG,Jb,Ja,Jm],[Jj,Jc,Jd,Jb,QY,Je,Ja],[Jj,Jc,Jd,Jb,Qs,Ja,Jm],[Jj,Jc,Jd,Jb,JT,Je,Ja],[Jj,Jc,Jo,Jb,Jf,Ja,Jm],[Jj,Jc,Jo,Jb,KJ,Je,Ja],[Jj,Jc,Jo,Jb,Je,Ja,Jg],[Jj,Jc,Jo,Jb,Je,Jg],[Jj,Jc,Jo,Jb,Ja,Jm],[Jh,XH,KL,Jc,Jd,Jb,Ja],[Jh,Vj,VC,Jc,Jd,Jb,Ja],[Jh,Vj,Ji,JY,Jd,Jb,Ja],[Jh,Vj,Ql,Jc,Jd,Jb,Ja],[Jh,XI,Jc,Jo,Jb,Jf,Ja],[Jh,JN,Jn,Jc,Jb,Jf,Ja],[Jh,JN,Jc,Jo,Jb,Jf,Ja],[Jh,Qg,Jl,Jc,Jd,Jb,Ja],[Jh,Qg,VI,Jc,Jd,Jb,Ja],[Jh,Qg,Ji,Jc,Jd,Jb,Ja],[Jh,Qg,Xm,Jc,Jd,Jb,Ja],[Jh,Vk,Jn,Jc,Jb,Jf,Ja],[Jh,Jt,Ju,Jc,Jb,Jf,Ja],[Jh,Jt,Ju,Jc,Jb,Ja,Jg],[Jh,Jt,Jl,Jd,JF,Jf,Ja],[Jh,Jt,JB,Jd,Jb,Jf,Ja],[Jh,Jt,JB,Jd,Jb,Ja,Jg],[Jh,Jt,Jc,Jd,Jk,Jf,Ja],[Jh,Jt,Jc,Jd,Jk,Ja,Jg],[Jh,K0,Jc,Jd,Jk,Jf,Ja],[Jh,K0,Jc,Jd,Jk,Ja,Jg],[Jh,VC,Vq,Jc,Jd,Jb,Ja],[Jh,QO,Jc,Jd,Jb,Jf,Ja],[Jh,Q3,Jc,Jd,Jb,Ja,Jg],[Jh,XP,Jc,Jd,Jb,Jf,Ja],[Jh,JP,Jc,Jo,Jb,Jf,Ja],[Jh,Kb,Ji,Jc,Jd,Jb,Ja],[Jh,Jp,Jl,Jc,Jd,Jf,Ja],[Jh,Jp,Jl,Jc,Jd,Ja,Jg],[Jh,Jp,Ji,Jc,Jd,Jf,Ja],[Jh,Jp,Ji,Jc,Jd,Ja,Jg],[Jh,Jp,KE,Jc,Jd,Jf,Ja],[Jh,Jp,KE,Jc,Jd,Ja,Jg],[Jh,Jp,Jc,KA,Jd,Jf,Ja],[Jh,Jp,Jc,KA,Jd,Ja,Jg],[Jh,Jp,Jc,Jd,Jk,Ja],[Jh,Kx,Jc,Jd,Jb,Jf],[Jh,XR,Jc,Jd,Jb,Ja],[Jh,Qi,Jc,Jb,Jf,Ja],[Jh,0x3232323230303232,Jc,Jb,Jf,Ja],[Jh,Jn,Jl,Jb,Jf,Ja],[Jh,Jn,Ji,Jb,Jf,Ja],[Jh,Jn,Jc,JF,Jb,Jf,Ja],[Jh,Jn,Jc,Jb,Qr,Jf,Ja],[Jh,Jn,Jc,Jb,Q0,Jf,Ja],[Jh,Jn,Jc,Jb,Jf,Kj,Ja],[Jh,Jn,Jc,Jb,Jf,Ja],[Jh,Jn,Jc,Jb,Jf,Ja,Jg],[Jh,Jn,Jc,Jb,Je,Ja,Jg],[Jh,Jn,Jc,Jb,Ja,Jg],[Jh,0x3232323233333232,Jc,Jb,Jf,Ja],[Jh,Jz,Ji,Jq,Jb,Jf,Ja],[Jh,Jz,Jc,JG,Jb,Jf,Ja],[Jh,JO,Ji,Jc,Jb,Jf,Ja],[Jh,Ju,Ji,Jc,Jb,Jf,Ja],[Jh,Ju,Ji,Jc,Jb,Ja,Jg],[Jh,0x505050500000f0f0,Jc,Jd,Jb,Jf,Ja],[Jh,JL,Jc,Jd,Jk,Jf,Ja],[Jh,JL,Jc,Jd,Jk,Ja,Jg],[Jh,Jl,JZ,Jd,Jb,Jf,Ja],[Jh,Jl,Qd,Jd,Jb,Ja,Jg],[Jh,Jl,JA,Jd,Jb,Ja,Jg],[Jh,Jl,Jc,Jd,QE,Jb,Ja],[Jh,Jl,Jc,Jd,Jk,Jf,Ja],[Jh,Jl,Jc,Jd,Jk,Ja,Jg],[Jh,Jl,VM,Jd,Jb,Jf,Ja],[Jh,Jl,Jd,JW,Jf,Ja],[Jh,KK,JA,Jd,Jb,Ja,Jg],[Jh,KK,Jc,Jd,Jb,Ja,Jg],[Jh,VI,Jc,Jd,QE,Jb,Ja],[Jh,Xi,Jc,Jd,Jb,Ja,Jg],[Jh,Ky,Jc,Jd,JV,Jf,Ja],[Jh,Qj,Jc,Jd,Jb,Jf,Ja],[Jh,Q6,Jc,Jd,Jb,Ja,Jg],[Jh,JS,Ji,Jd,Jb,Jf,Ja],[Jh,JB,Ji,Jd,Jb,Jf,Ja],[Jh,JB,Ji,Jd,Jb,Ja,Jg],[Jh,JB,Ku,Jd,Jb,Jf,Ja],[Jh,JB,Ku,Jd,Jb,Ja,Jg],[Jh,JB,JA,Jd,Jb,Ja],[Jh,JB,Jd,Jb,Ve,Jf,Ja],[Jh,JB,Jd,Jb,Ve,Ja,Jg],[Jh,JZ,Jd,Jb,Jf,Ja],[Jh,Ye,Jc,Jd,Jb,Jf,Ja],[Jh,JQ,Jc,Jd,Jb,Jf,Ja],[Jh,JQ,Jc,Jd,Jb,Ja,Jg],[Jh,Yg,KL,Jc,Jd,Jb,Ja],[Jh,Kt,Jc,Jd,Jk,Jf,Ja],[Jh,Kt,Jc,Jd,Jk,Ja,Jg],[Jh,Ji,Vq,JY,Jd,Jb,Ja],[Jh,Ji,Jc,J9,Jd,Jb,Ja],[Jh,Ji,Jc,Kv,Jb,Ja,Jg],[Jh,Ji,Jc,Jd,QE,Jb,Ja],[Jh,Ji,Jc,Jd,Kn,Jb,Ja],[Jh,Ji,Jc,Jd,Jk,Jf,Ja],[Jh,Ji,Jc,Jd,Jk,Ja,Jg],[Jh,Ji,Jc,Jd,Jb,Kf,Ja],[Jh,Ji,Jc,Jd,Jb,Kp,Ja],[Jh,Ji,Jc,Jd,Jb,JX,Ja],[Jh,Ji,KG,Jd,Jb,Jf,Ja],[Jh,Ji,JY,Jd,Jb,Ja,Jg],[Jh,Ji,QC,Jd,Jb,Jf,Ja],[Jh,Ji,Jd,Jq,Jb,Ja,Jg],[Jh,Ji,Jd,JF,Jr,Jf,Ja],[Jh,Ji,Jd,Jb,QX,Jf,Ja],[Jh,Ji,Jd,Jb,J1,Jf,Ja],[Jh,Ji,Jq,Jb,Jy,Jf,Ja],[Jh,Ku,Jc,Jd,Jb,Jf,Ja],[Jh,Ku,Jc,Jd,Jb,Ja,Jg],[Jh,Xm,Jc,Jd,QE,Jb,Ja],[Jh,Q8,Jc,Jd,Jb,Jf,Ja],[Jh,0xa0a0a0a0f0f00000,Jc,Jd,Jb,Jf,Ja],[Jh,Ql,Vq,Jc,Jd,Jb,Ja],[Jh,Ql,Jc,Jd,Jb,Ja,Jg],[Jh,J4,Jc,Jd,JV,Jf,Ja],[Jh,Qm,Jc,Jd,Jb,Jf,Ja],[Jh,KL,Jc,Jd,Jb,Ja,Jg],[Jh,Yk,Jc,Jd,Jb,Ja],[Jh,JA,Jd,Jb,QZ,Ja,Jg],[Jh,JA,Jd,Jb,Jr,Ja,Jg],[Jh,Jc,Yl,Jd,Jb,Ja],[Jh,Jc,Ym,Jd,Jb,Jf,Ja],[Jh,Jc,Va,Jd,Jb,Jf,Ja],[Jh,Jc,JI,Jd,Jb,Jf,Ja],[Jh,Jc,JI,Jd,Jb,Ja,Jg],[Jh,Jc,Jd,JG,Jb,Ja,Jg],[Jh,Jc,Jd,YI,Jb,Ja],[Jh,Jc,Jd,Jk,Ki,Jf,Ja],[Jh,Jc,Jd,Jk,Ki,Ja,Jg],[Jh,Jc,Jd,Jk,Jr,Jf,Ja],[Jh,Jc,Jd,Jk,Jr,Ja,Jg],[Jh,Jc,Jd,Jb,YJ,Ja],[Jh,Jc,Jd,Jb,QW,Jf,Ja],[Jh,Jc,Jd,Jb,QW,Ja,Jg],[Jh,Jc,Jd,Jb,YP,Jf,Ja],[Jh,Jc,Jd,Jb,QY,Ja,Jg],[Jh,Jc,Jd,Jb,Qs,Jf,Ja],[Jh,Jc,Jd,Jb,JT,Jf,Ja],[Jh,Jc,Jd,Jb,JT,Ja,Jg],[Jh,Jc,JG,Jo,Jb,Jf,Ja],[Jh,Jc,JG,Jb,Jy,Jf,Ja],[Jh,Jc,VS,Jo,Jb,Jf,Ja],[Jh,Jc,0xecececec0000ecec,Jo,Jb,Jf,Ja],[Jh,Jc,0xececececccccecec,JV,Jb,Jf,Ja],[Jh,Jc,Jo,JF,Jb,Jf,Ja],[Jh,Jc,Jo,JV,Jb,Jf,Ja],[Jh,Jc,Jo,Jb,KC,Jf,Ja],[Jh,Jc,Jo,Jb,Q0,Jf,Ja],[Jh,Jc,Jo,Jb,Jf,Kj,Ja],[Jh,Jc,Jo,Jb,Jf,J2,Ja],[Jh,Jc,Jo,Jb,Jf,Ja,JE],[Jh,Jc,Jo,Jb,Jf,Ja,Jg],[Jh,Jc,Jo,Jb,Je,Ja,Jg],[Jh,Jc,Jo,Jb,Ja,Jg],[Jh,Jc,Xt,Jb,KC,Jf,Ja],[Jh,JY,Jo,Jb,Jf,Ja],[QN,Jn,Jc,Jb,Je,Ja],[QN,Jc,Jo,Jb,Je,Ja],[XH,KL,Jc,Jd,Jb,Je,Ja],[Qg,Jc,Jd,JV,Jb,Ja],[JJ,Qj,Jc,Jd,Jb,Je,Ja],[JJ,Jc,Jd,Jb,Qs,Je,Ja],[Qh,Jn,Jc,Jb,Jf,Ja],[Qh,Ji,Jc,Jd,Jb,Ja,Jg],[Qh,Jc,Jo,Jb,Jf,Ja],[XJ,Ji,Jc,Jd,Jb,Je,Ja],[XK,Ji,Jc,Jd,Jb,Jf,Ja],[Vl,Jp,Jc,Jq,Je,Ja,Jg],[XM,Jn,Jc,Jb,Je,Ja],[XN,Jn,Jc,Jb,Jf,Ja],[Q2,Ku,Jd,Jb,Je,Ja,Jg],[Q2,JI,Jd,Jb,Je,Ja,Jg],[0x0a0a0a0a0000aaaa,Jc,Jd,Jb,QV,Jf,Ja],[Jt,Xd,Jc,Jd,Jb,Jf,Ja],[Jt,Jz,Jc,Km,Jb,Jf,Ja],[Jt,Xf,Jc,Jb,Jf,Je,Ja],[Jt,Xg,Jc,Jb,Jf,Je,Ja],[Jt,Ju,Jl,Jb,Jf,Je,Ja],[Jt,Ju,Jl,Jb,Je,Ja,Jg],[Jt,Ju,Jc,Qn,Jb,Jf,Ja],[Jt,Ju,Jc,Qn,Jb,Ja,Jg],[Jt,JL,Jd,Jk,Je,Ja,Jg],[Jt,JL,Jd,Jb,Je,Ja,Jg],[Jt,Jl,Jd,JF,Je,Ja,Jg],[Jt,Jl,Jd,Jk,Je,Ja,Jg],[Jt,Jl,Jd,Jf,Je,Ja,Kw],[Jt,Jc,Qn,Jd,Jb,Ja,Jg],[Jt,Jc,Jd,Km,Jb,Ja,Jg],[Jt,Jc,Jd,Xq,Jb,Jf,Ja],[Jt,Jc,Jd,Jb,Jf,Ja,XC],[Jt,Jc,Jd,Jb,Je,J5,Jg],[Jt,JI,Jd,Jb,Je,Ja,Jg],[K0,Jp,Jc,Jd,Jk,Je,Ja],[K0,JL,Jd,Jk,Je,Ja,Jg],[K0,JL,Jd,Jb,Je,Ja,Jg],[K0,Jl,Jd,Jk,Je,Ja,Jg],[0x0a0a0a0aa0a0a0a0,Kx,Jc,Jd,Jf,Je,Ja],[QO,Jc,Jd,Jb,KJ,Je,Ja],[QO,Jc,Jd,Jb,Je,Ja,Jg],[Q3,Jc,Jd,Jb,Jf,Kj,Ja],[Q3,Jc,Jd,Jb,Je,Ja,Jg],[0x0e0e0e0e0e0c0e0c,JA,Jd,Jb,Je,Ja,Jg],[Kl,Ju,Jc,Jb,Jf,Je,Ja],[Kl,Ju,Jc,Jb,Je,Ja,Jg],[Kl,JB,Jd,Jb,Je,Ja,Jg],[Kl,JA,Jd,Jb,Je,Ja,Jg],[Kl,Jc,Jd,Jk,Je,Ja,Jg],[XQ,Jc,Jd,Jk,Je,Ja,Jg],[XQ,Jc,Jd,Jb,Je,Ja,Jg],[JP,Jc,Jo,Jb,Jf,Ja,Jm],[JP,Jc,Jo,Jb,Je,Ja,Jg],[Kb,Kx,Jc,Jd,Jb,Je],[Kb,Jn,Jc,Jb,Je,Ja],[Kb,Jc,Jo,Jb,Je,Ja],[VE,Jl,Jc,Jd,Jb,Jf,Ja],[VE,Ji,Jc,Jd,Jb,Jf,Ja],[KD,Jc,Jo,Jb,Je,Ja,Jg],[Kh,Kx,Jc,Jd,Jb,Jf],[Kh,Jn,Jc,Jb,Jf,Ja],[Kh,Ji,Jc,Jd,Jb,Ja,Jg],[Kh,Jc,Jo,Jb,Jf,Ja],[Jx,Ji,Jc,Jd,Jb,Jg,Jm],[Jx,Jc,Jd,KN,Jb,Je,Jg],[Qx,Jc,Jo,Jf,Je,Ja],[Jp,K1,Jc,Jd,Je,Ja],[Jp,Xa,Jc,Jd,Jf,Ja],[Jp,Xa,Jc,Jd,Ja,Jg],[Jp,Kr,Jc,Jd,Jf,Je,Ja],[Jp,Kr,Jc,Jd,Je,Ja,Jg],[Jp,JC,Js,Jc,Je,Ja,Jg],[Jp,JC,Jl,Jd,Je,Ja,Jg],[Jp,JC,Jc,Jd,Jk,Je,Ja],[Jp,JC,Jc,Vu,Je,Ja,Jg],[Jp,JC,KA,Jd,Je,Ja,Jg],[Jp,0x2323232323222322,Jc,Jd,Je,Ja,Jg],[Jp,0x2f2f2f2f2f222f22,Jc,Jd,Je,Ja,Jg],[Jp,Ks,Jc,Jd,Jk,Je,Ja],[Jp,Jn,Jc,Je,Ja,Jg],[Jp,JL,Jc,Jd,Jk,Je,Ja],[Jp,Jl,Jc,Jd,JM,Ja,Jg],[Jp,Jl,Jc,Jd,Jk,Je,Ja],[Jp,Jl,Jd,Jq,Jf,Je,Ja],[Jp,Jl,Jd,Jq,Je,Ja,Jg],[Jp,KT,Jc,Jd,Je,Ja,Jg],[Jp,KU,Jc,Jd,Je,Ja],[Jp,J3,Jc,Jd,Je,Jg],[Jp,Kt,Jc,Jd,Jk,Je,Ja],[Jp,Ji,Jc,Jd,JM,Ja,Jg],[Jp,Ji,Jc,Jd,Jk,Je,Ja],[Jp,Ji,Jd,Jq,Jf,Je,Ja],[Jp,Ji,Jd,Jq,Je,Ja,Jg],[Jp,KE,Jc,Jd,JM,Ja,Jg],[Jp,KE,Jc,Jd,Jk,Je,Ja],[Jp,KE,Jd,Jq,Jf,Je,Ja],[Jp,KE,Jd,Jq,Je,Ja,Jg],[Jp,Jc,Kc,Jd,Je,Ja],[Jp,Jc,0xabababababaaabaa,Jd,Je,Ja,Jg],[Jp,Jc,Kz,Jd,Je,Ja,Jg],[Jp,Jc,KA,Jd,JM,Ja,Jg],[Jp,Jc,KA,Jd,Jk,Je,Ja],[Jp,Jc,Jd,J0,Je,Jg],[Jp,Jc,Jd,K4,Je,Ja,Jg],[Jp,Jc,Jd,K5,Je,Ja,Jg],[Jp,Jc,Jd,Kd,Je,Jg],[Jp,Jc,Jd,JG,Jf,Je,Ja],[Jp,Jc,Jd,JG,Je,Ja,Jg],[Jp,Jc,Jd,Xr,Jf,Je,Ja],[Jp,Jc,Jd,Xr,Je,Ja,Jg],[Jp,Jc,Jd,Jo,Jf,Je,Ja],[Jp,Jc,Jd,Jo,Je,Ja,Jg],[Jp,Jc,Jd,KH,Jf,Je,Ja],[Jp,Jc,Jd,KH,Je,Ja,Jg],[Jp,Jc,Jd,Jq,Jk,Je,Ja],[Jp,Jc,Jd,YF,Jf,Je,Ja],[Jp,Jc,Jd,YF,Je,Ja,Jg],[Jp,Jc,Jd,JM,Jk,Ja],[Jp,Jc,Jd,Jk,Ki,Je,Ja],[Jp,Jc,Jd,Jk,Qf,Je,Ja],[Jp,Jc,Jd,Jb,J6,Jg],[Jp,Jc,Jd,K7,Je,Ja],[Jp,Jc,Jd,QW,Je,Ja],[Jp,Jc,Jd,J1,Jf,Je,Ja],[Jp,Jc,Jd,J1,Je,Ja,Jg],[Jp,Jc,Jd,JT,Je,Ja],[Jp,Jc,Jd,K8,Je,Ja],[Jp,Jc,Jd,J6,Jg],[Jp,Jc,Vc,Je,Ja,Jg],[Jp,Jc,Jo,Jb,Je,Ja,Jg],[Jp,Jc,Jo,Jf,Je,Ja],[Jp,Jc,Jo,Je,Ja,Jg],[Jp,Jc,KH,Jb,Je,Ja,Jg],[Jp,Jc,KH,Jf,Je,Ja],[Jp,Jc,KH,Je,Ja,Jg],[Jp,Jc,Jq,Jy,Je,Ja,Jg],[Jp,KA,Jd,Jq,Jf,Je,Ja],[Jp,KA,Jd,Jq,Je,Ja,Jg],[Kx,Ji,Jc,Jd,Jf,Je,Ja],[Kx,Jc,Jd,Jb,Jf,Vh],[Kx,Jc,Jd,Jb,Jf,Jm],[Kx,Jc,Jd,Jb,JX,Je],[Kx,Jc,Jd,Jb,Je,Jg],[K1,Ju,Jc,Jb,Je,Ja],[K1,JB,Jd,Jb,Je,Ja],[K1,JA,Jd,Jb,Je,Ja],[K1,Jc,Kv,Jb,Je,Ja],[K1,Jc,Jd,Jk,Jb,Je,Ja],[K1,Jc,Jd,Jk,Je,Ja],[V9,Qd,Jc,Jd,Jb,Jf,Ja],[Xa,Jc,Jd,Jb,Ja,Jg],[VF,Ji,Jc,Jd,Jb,Je,Jg],[0x1010101010001000,Jc,Jd,Jk,Je,Ja,Jg],[Kr,JA,Jd,Jb,Je,Ja,Jg],[Kr,Jc,Jd,Jk,Je,Ja,Jg],[0x1010101010301030,JA,Jd,Jb,Je,Ja,Jg],[0x1010101010f010f0,Jc,Jd,Jb,Je,Ja,Jg],[XS,Jc,Jo,Jf,Je,Ja],[XU,JO,Ji,Jb,Jf,Je,Ja],[Qy,Ju,Ji,Jb,Jf,Je,Ja],[Qy,Ju,Ji,Jb,Je,Ja,Jg],[Qy,Ji,Jd,Jb,Je,Ja,Jg],[Qy,Ku,Jd,Jb,Je,Ja,Jg],[Q5,Jl,Jb,Jf,Je,Ja],[Q5,JZ,Jd,Jb,Jf,Je,Ja],[Q5,JZ,Jb,Jf,Je,Ja],[0x13001300ff00ff00,Jc,Jo,Jb,Je,Ja],[0x13130000ffff0000,Jc,Jo,Jb,Jf,Ja],[VG,Jc,JG,Jb,Jf,Je,Ja],[VG,Jc,VS,Jb,Jf,Je,Ja],[VG,Jc,Xs,Jb,Jf,Je,Ja],[0x1313131310101010,Jc,Jb,Jf,Je,Ja],[XV,Jc,Jb,Jf,Je,Ja],[XV,Jc,Jb,Je,Ja,Jg],[VH,Jc,Jd,Jb,Jf,Je,Ja],[VH,Jc,Jd,Jb,Je,Ja,Jg],[JC,Ks,Jc,Jk,Je,Ja,Jg],[JC,Js,Jc,Jk,Je,Ja,Jg],[JC,JL,Jd,Jk,Je,Ja,Jg],[JC,Jl,Jd,Jk,Je,Ja,Jg],[JC,Jc,Qp,Jb,Jf,Je,Ja],[JC,Jc,Qp,Jb,Je,Ja,Jg],[JC,JI,Jd,Jb,Je,Ja,Jg],[0x22222222ff00ff00,Jc,Jd,Jb,Je,Jg],[XY,Jc,Jd,Jb,Je,Ja,Jg],[Ks,Jc,Jd,J0,Jk,Je,Jg],[Ks,Jc,Jd,Qp,Jk,Je,Ja],[Ks,Jc,Jk,Qf,Je,Ja,Jg],[Ks,Jc,Jk,Jy,Je,Ja,Jg],[Ks,Jc,Jb,K8,Je,Ja,Jg],[Js,JA,Jd,J0,Jb,Je,Jg],[Js,JA,Jb,Jy,Je,Ja,Jg],[Js,Jc,Jd,J0,Jk,Je,Jg],[Js,Jc,Kd,Jb,Jf,Je,Jg],[Js,Jc,Kd,Jb,Je,Jg],[Js,Jc,Yy,Jf,Je,Ja],[Js,Jc,Vv,Jb,Jf,Je,Ja],[Js,Jc,Vv,Jb,Je,Ja,Jg],[Js,Jc,Jk,Qf,Je,Ja,Jg],[Js,Jc,Jk,Jy,Je,Ja,Jg],[Js,Jc,Jb,K8,Je,Ja,Jg],[0x30303030ff00ff00,Jc,Jd,Jb,Je,Jg],[0x32003200ff00ff00,Jn,Jc,Jb,Je,Ja],[0x32320000ffff0000,Jn,Jc,Jb,Jf,Ja],[0x3232323210101010,Jl,Jb,Jf,Je,Ja],[Qi,Jc,Jb,Jf,Je,Ja,Jg],[Qi,Jc,Jb,Jf,Ja,Jm],[Qi,Jc,Jb,Je,Ja,Jg],[QQ,Jc,Jb,JT,Jf,Je,Ja],[QQ,Jc,Jb,JT,Je,Ja,Jg],[QQ,Jc,Jb,Jf,Je,Ja],[QQ,Jc,Jb,Je,Ja,Jg],[J7,Jc,Jd,Jk,Jf,Je,Ja],[J7,Jc,Jd,Jk,Je,Ja,Jg],[J7,Jc,Jk,Jb,Je,Ja,Jg],[J7,Jc,Jk,Ki,Je,Ja,Jg],[J7,Jc,Jk,Jf,Je,Ja],[J7,Jc,Jk,Je,Ja,Jg],[J7,Jc,Jb,Je,Ja,Jg],[Qz,JA,Jd,Jb,Je,Ja,Jg],[Qz,JA,Jb,QZ,Je,Ja,Jg],[Qz,JA,Jb,Je,Ja,Jg],[Qz,Jc,Jb,Je,Ja,Jg],[Jn,Jl,Jb,Jf,Je,Ja,Jg],[Jn,Jl,Jb,Jf,Ja,Jm],[Jn,Jl,Jb,Je,Ja,Jg],[Jn,JB,Jb,Je,Ja,Jg],[Jn,Ji,JF,Jf,Je,Ja],[Jn,Ji,JK,Jf,Je,Ja],[Jn,Ji,Jb,Jf,Je,Ja,Jg],[Jn,Ji,Jb,Jf,Ja,Jm],[Jn,Ji,Jb,Je,Ja,Jg],[Jn,JA,Jd,Jb,Je,Ja,Jg],[Jn,JA,Jb,Jr,Je,Ja,Jg],[Jn,JA,Jb,Je,Ja,Jg],[Jn,Jc,J9,Jb,Je,Ja],[Jn,Jc,Ka,Jb,Jf,Ja],[Jn,Jc,Jd,Jk,Jf,Je,Ja],[Jn,Jc,Jd,Jk,Je,Ja,Jg],[Jn,Jc,Km,Jb,Jf,Ja],[Jn,Jc,0xcd00cd00ff00ff00,Jb,Je,Ja],[Jn,Jc,0xcdcd0000ffff0000,Jb,Jf,Ja],[Jn,Jc,Vb,Jb,Je,Jg],[Jn,Jc,0xcdff0000cdff0000,Jb,Jf,Ja],[Jn,Jc,0xcdffcdff00000000,Jb,Jf,Je],[Jn,Jc,JF,Jb,Je,Ja,Jg],[Jn,Jc,JK,Jb,Je,Ja,Jg],[Jn,Jc,Jk,Jb,Je,Ja,Jg],[Jn,Jc,Jk,Jr,Je,Ja,Jg],[Jn,Jc,Jk,Jf,Je,Ja],[Jn,Jc,Jk,Je,Ja,Jg],[Jn,Jc,Jb,Qr,Jf,Ja,Jm],[Jn,Jc,Jb,Qr,Je,Ja,Jg],[Jn,Jc,Jb,QI,Je,Ja,Jg],[Jn,Jc,Jb,JT,Jf,Je,Ja],[Jn,Jc,Jb,JT,Je,Ja,Jg],[Jn,Jc,Jb,Qt,Jf,Ja],[Jn,Jc,Jb,Jf,Je,Ja,Qu],[Jn,Jc,Jb,Jf,Je,Ja,Kw],[Jn,Jc,Jb,Jf,Je,Ja,J5],[Jn,Jc,Jb,Jf,Je,Ja,XD],[Jn,Jc,Jb,Jf,Je,0xffffffff32003200],[Jn,Jc,Jb,0xff32ff32ff00ff00,Je,Ja],[Jn,Jc,Jb,Kp,Je,Ja],[Jn,Jc,Jb,0xffcdffcdff00ff00,Je,Ja],[Jn,Jc,Jb,JX,Je,Ja],[Jn,Jc,Jb,YY,Je,Ja],[Jn,Jc,Jb,Je,Q1,Ja],[Jn,Jc,Jb,Je,Ja,Jg],[Jn,Jc,Jb,Je,V4,Jg],[Jn,Jc,Jb,Ja,Jg,Jm],[0x3232323232fa32fa,Jc,Jb,Je,Ja,Jg],[Xd,Ji,Jc,Jd,Jb,Jf,Ja],[Jz,Ji,Jc,Km,Jb,Jf,Ja],[Jz,Ji,J9,Jq,Jb,Je,Ja],[Jz,Ji,Ka,Jq,Jb,Jf,Ja],[Jz,Ji,Jq,Jb,Jf,QL,Ja],[Jz,Ji,Jq,Jb,Jf,Ja,Jm],[Jz,Ji,Jq,Jb,Kp,Je,Ja],[Jz,Ji,Jq,Jb,Je,Ja,Jg],[Jz,Jc,J9,JG,Jb,Je,Ja],[Jz,Jc,Ka,JG,Jb,Jf,Ja],[Jz,Jc,JG,Jb,Jf,QL,Ja],[Jz,Jc,JG,Jb,Jf,Ja,Jm],[Jz,Jc,JG,Jb,Kp,Je,Ja],[Jz,Jc,JG,Jb,Je,Ja,Jg],[0x3333333320202020,Jc,JG,Jb,Jf,Je,Ja],[Xf,Ji,Jc,Jb,Jf,Je,Ja],[Xg,Ji,Jc,Jb,Jf,Je,Ja],[JO,Ji,Jc,Jb,Jf,Ja,Jm],[JO,Ji,Jc,Jb,Je,Ja,Jg],[JO,Ji,Jq,Jb,Jf,Je,Ja],[JO,Jc,JG,Jb,Jf,Je,Ja],[Ju,Ky,Jc,Jb,Jf,Je,Ja],[Ju,Ky,Jc,Jb,Je,Ja,Jg],[Ju,Jw,Ji,Jb,Jf,Je,Ja],[Ju,Jw,Ji,Jb,Je,Ja,Jg],[Ju,KU,Jc,Jb,Je,Ja],[Ju,J3,Jc,Jb,Je,Jg],[Ju,Ji,Jc,Qn,Jb,Jf,Ja],[Ju,Ji,Jc,Qn,Jb,Ja,Jg],[Ju,Ji,Jq,Jb,Jf,Je,Ja],[Ju,Ji,Jq,Jb,Je,Ja,Jg],[Ju,Ji,Jb,Jr,Jf,Je,Ja],[Ju,Ji,Jb,Jr,Je,Ja,Jg],[Ju,J4,Jc,Jb,Jf,Je,Ja],[Ju,J4,Jc,Jb,Je,Ja,Jg],[Ju,Jc,Kc,Jb,Je,Ja],[Ju,Jc,JI,Jb,Je,Ja],[Ju,Jc,J0,Jb,Jf,Je],[Ju,Jc,J0,Jb,Je,Jg],[Ju,Jc,Qp,Jb,Je,Ja],[Ju,Jc,K4,Jb,Jf,Je,Ja],[Ju,Jc,K4,Jb,Je,Ja,Jg],[Ju,Jc,Yx,Jb,Jf,Je,Ja],[Ju,Jc,Yx,Jb,Je,Ja,Jg],[Ju,Jc,Kd,Jb,Jf,Je],[Ju,Jc,Kd,Jb,Je,Jg],[Ju,Jc,Vv,Jb,Je,Ja],[Ju,Jc,JG,Jb,Jf,Je,Ja],[Ju,Jc,JG,Jb,Je,Ja,Jg],[Ju,Jc,VR,Jb,Jf,Je,Ja],[Ju,Jc,VR,Jb,Je,Ja,Jg],[Ju,Jc,KY,Jb,Je,Ja],[Ju,Jc,Jb,K7,Je,Ja],[Ju,Jc,Jb,Xx,Jf,Je,Ja],[Ju,Jc,Jb,Xx,Je,Ja,Jg],[Ju,Jc,Jb,YN,Jf,Je,Ja],[Ju,Jc,Jb,YN,Je,Ja,Jg],[Ju,Jc,Jb,Qe,Jf,Je,Ja],[Ju,Jc,Jb,Qe,Je,Ja,Jg],[Ju,Jc,Jb,JW,Jf,Je,Ja],[Ju,Jc,Jb,JW,Je,Ja,Jg],[Ju,Jc,Jb,KO,Jf,Je,Ja],[Ju,Jc,Jb,KO,Je,Ja,Jg],[Ju,Jc,Jb,K8,Je,Ja],[0x4848484848484848,JZ,Jb,Jf,Je,Ja],[QR,Jl,Jc,Jd,Jb,Ja,Jg],[QR,Jc,JI,Jd,Jb,Ja,Jg],[Xh,Jc,Jd,Jb,Jf,Kj,Ja],[0x5050505000f000f0,Jc,Jd,Jb,Je,Ja,Jg],[JL,Jw,Jd,Jk,Je,Ja,Jg],[JL,JD,Jd,Jk,Jf,Je,Ja],[JL,JD,Jd,Jk,Je,Ja,Jg],[JL,Jc,JI,Jd,Jk,Je,Ja],[JL,Jd,Jq,Jk,Je,Ja,Jg],[JL,Jd,Jk,Ki,Je,Ja,Jg],[JL,Jd,Jk,Jr,Je,Ja,Jg],[JL,Jd,Jb,Ve,Je,Ja,Jg],[JL,Jd,Jb,JT,Jf,Je,Ja],[JL,Jd,Jb,JT,Je,Ja,Jg],[Jl,X7,Jc,Jd,Jb,Ja,Jg],[Jl,0x50ff50ff50ff0000,Jc,Jd,Jb,Jf,Ja],[Jl,Jw,Jd,Jk,Je,Ja,Jg],[Jl,KU,Jd,Jb,Je,Ja],[Jl,KU,Jd,Jb,Je,Ja,Jg],[Jl,VK,Jd,Jb,Jf,Ja],[Jl,JZ,Jd,Jb,Je,Ja,Jg],[Jl,JD,Jd,Jk,Jf,Je,Ja],[Jl,JD,Jd,Jk,Je,Ja,Jg],[Jl,QB,Jd,Jb,KJ,Je,Ja],[Jl,Jc,0xaf00af00ffffaf00,Jd,Jb,Jf,Ja],[Jl,Jc,JI,Jd,Jk,Je,Ja],[Jl,Jc,Jd,JM,Jb,Ja,Jg],[Jl,Jc,Jd,Jb,KI,Ja,Jg],[Jl,Jc,Jd,Jb,VV,Jf,Ja],[Jl,Jc,Jd,Jb,Jf,Ja,Vi],[Jl,Jc,Jd,Jb,Jf,Ja,J6],[Jl,Jc,Jd,Jb,Je,J5,Jg],[Jl,Jc,Jd,Jb,JE,Jg,Jm],[Jl,Kc,Jd,Jb,Je,Ja],[Jl,Kc,Jd,Jb,Je,Ja,Jg],[Jl,VM,Jd,Jb,Jf,Ja],[Jl,JY,Jd,Jb,Jf,Kj,Ja],[Jl,Jd,Kd,Jb,Je,Jg],[Jl,Jd,Xu,Jb,Jf,Je,Ja],[Jl,Jd,KY,Jb,Jf,Je,Ja],[Jl,Jd,KY,Jb,Je,Ja,Jg],[Jl,Jd,Jq,Jk,Je,Ja,Jg],[Jl,Jd,Jk,Ki,Je,Ja,Jg],[Jl,Jd,Jk,Jr,Je,Ja,Jg],[Jl,Jd,Jb,QW,Je,Ja,Jg],[Jl,Jd,Jb,YQ,Jf,Je,Ja],[Jl,Jd,Jb,JT,Jf,Je,Ja],[Jl,Jd,Jb,JT,Je,Ja,Jg],[Jl,Jd,Jb,0xfafafafafa50fa50,Je,Ja,Jg],[Jl,Jd,JW,Jf,Je,Ja,Jg],[Jl,Jd,JW,Jf,Ja,Jm],[Jl,Jd,JW,Je,Ja,Jg],[KK,Jw,Jd,Jb,Je,Ja,Jg],[KK,Jd,VU,Jb,Je,Ja,Jg],[KK,Jd,Jq,Jb,Je,Ja,Jg],[KK,Jd,Jb,QZ,Je,Ja,Jg],[KK,Jd,Jb,Jr,Je,Ja,Jg],[X5,Jd,Jb,Jr,Je,Ja,Jg],[0x50505050a0a0a0a0,Ya,Jd,Jb,Jf,Je,Ja],[X6,Jc,Jd,Jk,Je,Ja,Jg],[X6,Jc,Jd,Jb,Je,Ja,Jg],[VJ,Jc,Jd,Jb,KJ,Je,Ja],[Ky,JB,Jd,Jb,Je,Ja,Jg],[Ky,Jc,Jd,Jk,Je,Ja,Jg],[Qj,Jc,Jd,Jb,Jf,Ja,Jm],[Qj,Jc,Jd,Jb,KJ,Je,Ja],[Qj,Jc,Jd,Jb,Je,Ja,Jg],[Q6,Jc,Jd,JV,Jb,Jf,Ja],[Q6,Jc,Jd,Jb,Je,Ja,Jg],[0x5454545454445444,Jc,Jd,Jk,Je,Ja,Jg],[KT,JA,Jd,Jb,Je,Ja,Jg],[KT,Jc,Jd,Jk,Je,Ja,Jg],[X8,JA,Jd,Jb,Je,Ja,Jg],[X8,Jc,Jd,Jb,Je,Ja,Jg],[Jw,JQ,Jd,Jb,Jf,Je,Ja],[Jw,JQ,Jd,Jb,Je,Ja,Jg],[Jw,Kt,Jd,Jk,Je,Ja,Jg],[Jw,Ji,Jd,Jk,Je,Ja,Jg],[Jw,Ku,Jd,Jb,Je,Ja,Jg],[Jw,JI,Jd,Jb,Jf,Je,Ja],[Jw,JI,Jd,Jb,Je,Ja,Jg],[Qk,Jo,Jb,Jf,Je,Ja],[JS,Ji,Jd,Jb,Je,Ja,Jg],[JS,Jo,Jb,Jf,Je,Ja],[JB,KU,Jd,Jb,Je,Ja],[JB,J3,Jd,Jb,Je,Jg],[JB,J4,Jd,Jb,Je,Ja,Jg],[JB,Kc,Jd,Jb,Je,Ja],[JB,JI,Jd,Jb,Je,Ja],[JB,Jd,J0,Jb,Je,Jg],[JB,Jd,Kd,Jb,Je,Jg],[JB,Jd,JG,Jb,Je,Ja,Jg],[JB,Jd,VR,Jb,Je,Ja,Jg],[JB,Jd,KY,Jb,Je,Ja],[JB,Jd,Jb,K7,Je,Ja],[JB,Jd,Jb,Xx,Je,Ja,Jg],[JB,Jd,Jb,JW,Je,Ja,Jg],[JB,Jd,Jb,KO,Jf,Je,Ja],[JB,Jd,Jb,KO,Je,Ja,Jg],[JB,Jd,Jb,JT,Je,Ja],[JB,Vc,Jb,Je,Ja,Jg],[JB,Jo,Jb,Jf,Je,Ja],[JB,Jo,Jb,Je,Ja,Jg],[JB,VT,Jb,Jf,Je,Ja],[JB,VT,Jb,Je,Ja,Jg],[KU,Jc,Kv,Jb,Je,Ja],[KU,Jc,Jd,Jk,Je,Ja],[VK,Jc,Jd,JV,Jb,Jf,Ja],[JZ,Jd,JF,Jf,Je,Ja],[JZ,Jd,Jb,Jf,Je,Ja,Jg],[JZ,Jd,Jb,Jf,Ja,Jm],[JZ,Jd,Jb,Je,Ja,Jg],[J3,Jc,Kv,Jb,Je,Jg],[J3,Jc,Jd,JF,Jb,Je,Jg],[J3,Jc,Jd,JK,Jb,Je,Jg],[J3,Jc,Jd,Jk,Jb,Je,Jg],[J3,Jc,Jd,Jk,Jf,Je],[J3,Jc,Jd,Jk,Je,Jg],[J3,Jc,Jd,Jb,Jf,Je,Qu],[J3,Jc,Jd,Jb,Jf,Je,Kw],[J3,Jc,Jd,Jb,Jf,Je,J5],[0x5f5f5f5f005f0000,Jc,Jd,Jb,Jf,Je,Ja],[JQ,Jc,Jd,JF,Jb,Je,Ja],[JQ,Jc,Jd,Jk,Jb,Je,Ja],[JQ,Jc,Jd,Jk,Je,Ja],[JQ,Jd,Jq,Jb,Jf,Je,Ja],[JQ,Jd,Jq,Jb,Je,Ja,Jg],[JQ,Jd,Jb,Jr,Jf,Je,Ja],[JQ,Jd,Jb,Jr,Je,Ja,Jg],[0x9a9a9a9a9a9a9a9a,Jd,Jb,Jf,Je,Ja],[Yg,KL,Jc,Jd,Jb,Je,Ja],[Kt,Jd,Jq,Jk,Je,Ja,Jg],[Kt,Jd,Jk,Ki,Je,Ja,Jg],[Kt,Jd,Jk,Jr,Je,Ja,Jg],[Kt,Jd,Jb,Ki,Je,Ja,Jg],[Ji,Jc,J9,Ka,Jd,Jb,Ja],[Ji,Jc,J9,Jd,Jb,QL,Ja],[Ji,Jc,J9,Jd,Jb,Ja,Jm],[Ji,Jc,Qn,Jd,Jb,Ja,Jg],[Ji,Jc,Ka,Jd,Jb,Kp,Ja],[Ji,Jc,Ka,Jd,Jb,Ja,Jg],[Ji,Jc,Jd,Km,Jb,Ja,Jg],[Ji,Jc,Jd,Xq,Jb,Jf,Ja],[Ji,Jc,Jd,J0,Jb,Je,Jg],[Ji,Jc,Jd,Kn,Jb,Ja,Jm],[Ji,Jc,Jd,JM,Jb,Ja,Jg],[Ji,Jc,Jd,Ko,Jb,Ja,Jg],[Ji,Jc,Jd,Jb,QV,Jf,Ja],[Ji,Jc,Jd,Jb,KI,Ja,Jg],[Ji,Jc,Jd,Jb,VV,Jf,Ja],[Ji,Jc,Jd,Jb,Jf,Ja,XC],[Ji,Jc,Jd,Jb,Jf,Ja,J6],[Ji,Jc,Jd,Jb,Je,Qv,Jg],[Ji,Jc,Jd,Jb,Je,J5,Jg],[Ji,Jc,Jd,Jb,JE,Jg,Jm],[Ji,Kc,Jd,Jb,Je,Ja,Jg],[Ji,KG,Jd,Jb,Je,Ja,Jg],[Ji,JY,Jd,Jb,Jf,Kj,Ja],[Ji,JY,Jd,Jb,Je,Ja,Jg],[Ji,Jd,KY,Jb,Je,Ja,Jg],[Ji,Jd,Jq,Jk,Je,Ja,Jg],[Ji,Jd,Jq,Jb,Kf,Je,Ja],[Ji,Jd,Jq,Jb,Ja,Jg,Jm],[Ji,Jd,JF,Ke,Jf,Je,Ja],[Ji,Jd,JF,Jr,Je,Ja,Jg],[Ji,Jd,JK,Ke,Jf,Je,Ja],[Ji,Jd,JK,Jr,Je,Ja,Jg],[Ji,Jd,Jk,Ki,Je,Ja,Jg],[Ji,Jd,Jk,Jr,Je,Ja,Jg],[Ji,Jd,Jb,QX,Je,Ja,Jg],[Ji,Jd,Jb,Vf,Je,Ja,Jg],[Ji,Jd,Jb,J1,Je,Ja,Jg],[Ji,Jd,Jb,JT,Jf,Je,Ja],[Ji,Jd,Jb,JT,Je,Ja,Jg],[Ji,Jd,Jb,Ki,Je,Ja,Jg],[Ji,Jd,J1,Jf,Je,Ja,JE],[Ji,Jd,Jr,Jf,Je,Ja,Kw],[Ji,Jd,Jr,Jf,Je,Ja,J5],[Ji,Jq,Jb,Jy,Je,Ja,Jg],[KE,Jc,Jd,JM,Jb,Ja,Jg],[Ku,Jd,Jq,Jb,Je,Ja,Jg],[Ku,Jd,Jb,Jr,Je,Ja,Jg],[0xa0a0a0a0aaaa0000,Jc,Jd,Jb,QV,Jf,Ja],[Yh,Jc,Jd,Jk,Je,Ja,Jg],[Yh,Jc,Jd,Jb,Je,Ja,Jg],[Q8,Jc,Jd,Jb,Je,Ja,Jg],[Ql,Jc,Jd,Jb,Jf,Kj,Ja],[Ql,Jc,Jd,Jb,Je,Ja,Jg],[J4,JA,Jd,Jb,Je,Ja,Jg],[J4,Jc,Jd,Jk,Je,Ja,Jg],[0xa0a0a0a0ff00ff00,Jc,Jd,Jb,Je,Jg],[Qm,Jc,Jd,Jb,Jf,Ja,Jm],[Qm,Jc,Jd,Jb,Je,Ja,Jg],[Qm,Jc,Jd,Jb,Je,Jg],[KL,Jc,Jd,JV,Jb,Jf,Ja],[KL,Jc,Jd,Jb,Jf,Kj,Ja],[KL,Jc,Jd,Jb,Je,Ja,Jg],[JD,JI,Jd,Jb,Je,Ja,Jg],[Qd,Jc,Jd,Jb,QV,Jf,Ja],[Yk,Jc,Jd,Jb,Je,Ja],[JA,Jc,Jd,J0,Jb,Je,Jg],[JA,Jc,Jd,Jb,K7,Je,Ja],[JA,VN,Jd,Jb,Ja,Jg],[JA,Yo,Jd,Jb,Je,Ja,Jg],[JA,Kz,Jd,Jb,Je,Ja,Jg],[JA,0xbababababa30ba30,Jd,Jb,Je,Ja,Jg],[JA,KB,Jd,Jb,Je,Ja,Jg],[JA,0xc8c8c8c8c8c0c8c0,Jb,QZ,Je,Ja,Jg],[JA,K3,Jb,Jr,Je,Ja,Jg],[JA,Jd,J0,Jb,Je,Jg],[JA,Jd,K5,Jb,Je,Ja,Jg],[JA,Jd,0xdcdcdcdcdcfcdcfc,Jb,Je,Ja,Jg],[JA,Jd,YB,Jb,Je,Ja,Jg],[JA,Jd,JG,Jb,Je,Ja,Jg],[JA,Jd,Jb,K7,Je,Ja],[JA,Jd,Jb,JW,Je,Ja,Jg],[JA,Jd,Jb,YR,Je,Ja,Jg],[JA,Jd,Jb,J1,Je,Ja,Jg],[JA,Jd,Jb,0xfefefefefefcfefc,Je,Ja,Jg],[JA,Jd,Jb,QJ,Je,Ja,Jg],[JA,VU,Jb,Jy,Je,Ja,Jg],[JA,Jq,Jb,Jy,Je,Ja,Jg],[Jc,Yl,Jd,Jb,Je,Ja],[Jc,Kc,Kv,Jb,Je,Ja],[Jc,Kc,Jd,Jk,Jb,Je,Ja],[Jc,Kc,Jd,Jk,Je,Ja],[Jc,VN,Jd,Jb,Ja,Jg],[Jc,0xababababab00ab00,Jd,Jb,Je,Ja,Jg],[Jc,Va,Jd,Jb,Jf,Ja,Jm],[Jc,Va,Jd,Jb,Je,Ja,Jg],[Jc,Yo,Jd,Jb,Je,Ja,Jg],[Jc,Kz,Jd,Jk,Je,Ja,Jg],[Jc,JI,Jd,Jk,Jb,Je,Ja],[Jc,JI,Jd,Jk,Je,Ja],[Jc,KA,Jd,JM,Jb,Ja,Jg],[Jc,Yp,Jd,Jb,Jf,Je,Ja],[Jc,Yp,Jd,Jb,Je,Ja,Jg],[Jc,0xbababababaaabaaa,Jd,Jk,Je,Ja,Jg],[Jc,KB,Jd,Jk,Je,Ja,Jg],[Jc,Yr,Jb,JT,Jf,Je,Ja],[Jc,Yr,Jb,JT,Je,Ja,Jg],[Jc,0xc8c8c8c8c888c888,Jk,Ki,Je,Ja,Jg],[Jc,K3,Jk,Jr,Je,Ja,Jg],[Jc,K3,Jb,JT,Jf,Je,Ja],[Jc,K3,Jb,JT,Je,Ja,Jg],[Jc,J9,Jo,Jb,Je,Ja],[Jc,Ka,Jo,Jb,Jf,Ja],[Jc,Kv,Jb,K7,Je,Ja],[Jc,Jd,Qo,Jk,Je,Ja,Jg],[Jc,Jd,0xcececececeeeceee,Jk,Je,Ja,Jg],[Jc,Jd,J0,Jk,Jb,Je,Jg],[Jc,Jd,J0,Jk,Jf,Je],[Jc,Jd,J0,Jk,Je,Jg],[Jc,Jd,0xcfcfcfcf30303030,Jb,Jf,Je],[Jc,Jd,Qp,Jk,Je,Ja],[Jc,Jd,0xd0d0d0d0d000d000,Jk,Je,Ja,Jg],[Jc,Jd,K4,Jk,Je,Ja,Jg],[Jc,Jd,0xdcdcdcdcdcccdccc,Jk,Je,Ja,Jg],[Jc,Jd,K5,Jk,Je,Ja,Jg],[Jc,Jd,Kd,Jk,Jb,Je,Jg],[Jc,Jd,Kd,Jk,Je,Jg],[Jc,Jd,YA,Jk,Je,Ja,Jg],[Jc,Jd,YA,Jb,Je,Ja,Jg],[Jc,Jd,YB,Jb,Je,Ja,Jg],[Jc,Jd,JG,YE,Jf,Je,Ja],[Jc,Jd,JG,Jk,Je,Ja,Jg],[Jc,Jd,JG,Jb,Kf,Je,Ja],[Jc,Jd,JG,Jb,0xff1fff1fff00ff00,Je,Ja],[Jc,Jd,JG,Jb,Ja,Jg,Jm],[Jc,Jd,Xr,Jb,Je,Ja,Jg],[Jc,Jd,VR,Jb,Je,Ja,Jg],[Jc,Jd,Vd,Jb,Je,Ja,Jg],[Jc,Jd,QD,Jk,Je,Ja,Jg],[Jc,Jd,Jo,Jk,Je,Ja,Jg],[Jc,Jd,YD,Jb,Jf,Je,Ja],[Jc,Jd,YE,Jb,Jf,Je,Ja],[Jc,Jd,Xv,Jb,Jf,Je,Ja],[Jc,Jd,Xv,Jb,Je,Ja,Jg],[Jc,Jd,JM,Jk,Jb,Ja],[Jc,Jd,JM,Jk,Ja],[Jc,Jd,JV,Jb,QV,Jf,Ja],[Jc,Jd,YI,Jb,Je,Ja],[Jc,Jd,Jk,Jb,KI,Ja],[Jc,Jd,Jk,K7,Je,Ja],[Jc,Jd,Jk,KI,Ja],[Jc,Jd,Jk,YM,Jf,Je,Ja],[Jc,Jd,Jk,YM,Je,Ja,Jg],[Jc,Jd,Jk,Qe,Jf,Je,Ja],[Jc,Jd,Jk,Qe,Je,Ja,Jg],[Jc,Jd,Jk,VA,Je,Ja,Jg],[Jc,Jd,Jk,JW,Je,Ja,Jg],[Jc,Jd,Jk,J1,Je,Ja,Jg],[Jc,Jd,Jk,VY,Jf,Je,Ja],[Jc,Jd,Jk,VY,Je,Ja,Jg],[Jc,Jd,Jk,KO,Jf,Je,Ja],[Jc,Jd,Jk,KO,Je,Ja,Jg],[Jc,Jd,Jk,0xfefefefefeeefeee,Je,Ja,Jg],[Jc,Jd,Jk,QJ,Je,Ja,Jg],[Jc,Jd,Jb,YJ,Je,Ja],[Jc,Jd,Jb,0xf1f1f1f1f100f100,Je,Ja,Jg],[Jc,Jd,Jb,YL,Jf,Je,Ja],[Jc,Jd,Jb,YL,Je,Ja,Jg],[Jc,Jd,Jb,VA,Je,Ja,Jg],[Jc,Jd,Jb,Ke,Jf,Je,Qu],[Jc,Jd,Jb,Ke,Jf,Je,Kw],[Jc,Jd,Jb,Ke,Jf,Je,J5],[Jc,Jd,Jb,Ke,Jf,Je,XD],[Jc,Jd,Jb,QY,Jf,Kj,Ja],[Jc,Jd,Jb,QY,Je,Ja,Jg],[Jc,Jd,Jb,0xfafafafa00fa0000,Jf,Je,Ja],[Jc,Jd,Jb,Qs,Jf,Ja,Jm],[Jc,Jd,Jb,Qs,KJ,Je,Ja],[Jc,Jd,Jb,Qs,Je,Ja,Jg],[Jc,Jd,Jb,YR,Je,Ja,Jg],[Jc,Jd,Jb,J1,Je,JE,Jg],[Jc,Jd,Jb,YS,Jf,Kj,Ja],[Jc,Jd,Jb,VY,Jf,Je,Ja],[Jc,Jd,Jb,VY,Je,Ja,Jg],[Jc,Jd,Jb,Jr,Je,J5,Jg],[Jc,Jd,Jb,YV,Jf,Je,Ja],[Jc,Jd,Jb,YV,Je,Ja,Jg],[Jc,Jd,Jb,J6,Jg],[Jc,Km,Jo,Jb,Jf,Ja],[Jc,Yw,Jb,Jf,Je,Ja],[Jc,Yw,Jb,Je,Ja,Jg],[Jc,Vc,Jb,Je,Ja,Jg],[Jc,JG,Jo,Jb,Je,Ja,Jg],[Jc,JG,Jb,0xf3f3f3f3e0e0e0e0,Jf,Je,Ja],[Jc,JG,Jb,Jy,Je,Ja,Jg],[Jc,VS,Jo,Jb,Je,Ja,Jg],[Jc,0xec00ec00ff00ff00,Jo,Jb,Je,Ja],[Jc,Xs,Jo,Jb,Je,Ja,Jg],[Jc,0xecec0000ffff0000,Jo,Jb,Jf,Ja],[Jc,Vd,Jo,Jb,Je,Ja,Jg],[Jc,Vd,Jb,Jf,Je,Ja],[Jc,Vd,Jb,Je,Ja,Jg],[Jc,YC,Jb,Je,Ja,Jg],[Jc,QD,Jk,Jb,Je,Ja,Jg],[Jc,QD,Jk,Jf,Je,Ja],[Jc,QD,Jk,Je,Ja,Jg],[Jc,Jo,0xecff0000ecff0000,Jb,Jf,Ja],[Jc,Jo,JF,Jb,Je,Ja,Jg],[Jc,Jo,Kn,Jb,Je,Ja],[Jc,Jo,YG,Jf,Je,Ja],[Jc,Jo,JK,Jb,Je,Ja,Jg],[Jc,Jo,Ko,Jb,Jf,Ja],[Jc,Jo,Xw,Jf,Je,Ja],[Jc,Jo,Jk,Jb,Je,Ja,Jg],[Jc,Jo,Jk,Jf,Je,Ja],[Jc,Jo,Jk,Je,Ja,Jg],[Jc,Jo,Jb,KI,Jf,Ja],[Jc,Jo,Jb,Qt,Jf,Ja],[Jc,Jo,Jb,Jf,Je,Ja,0xffffffff00ec00ec],[Jc,Jo,Jb,Jf,Je,Ja,Qu],[Jc,Jo,Jb,Jf,Je,Ja,V3],[Jc,Jo,Jb,Jf,Je,Ja,Y3],[Jc,Jo,Jb,Jf,Je,Ja,0xffffffffec00ec00],[Jc,Jo,Jb,Jf,Je,Ja,0xffffffffecec0000],[Jc,Jo,Jb,Jf,Je,Ja,Kw],[Jc,Jo,Jb,Jf,Je,Ja,J5],[Jc,Jo,Jb,Jf,Ja,JE,Jm],[Jc,Jo,Jb,Kf,Je,Ja],[Jc,Jo,Jb,0xff13ff13ff00ff00,Je,Ja],[Jc,Jo,Jb,Kp,Je,Ja],[Jc,Jo,Jb,0xffecffecff00ff00,Je,Ja],[Jc,Jo,Jb,JX,Je,Ja],[Jc,Jo,Jb,Je,Q1,Ja],[Jc,Jo,Jb,Je,Ja,JE,Jg],[Jc,Jo,Jb,Ja,Jg,Jm],[Jc,VT,Jb,Jf,Je,Ja],[Jc,VT,Jb,Je,Ja,Jg],[Jc,Vw,Kn,Jb,Je,Ja],[Jc,Vw,Ko,Jb,Jf,Je,Ja],[Jc,Vw,Ko,Jb,Jf,Ja],[Jc,Vw,Jb,Kf,Je,Ja],[Jc,Xu,Jy,Jf,Je,Ja],[Jc,KY,Jb,Jy,Jf,Je,Ja],[Jc,KY,Jb,Jy,Je,Ja,Jg],[Jc,Jq,Jk,Qf,Je,Ja,Jg],[Jc,Jq,Jk,Jy,Je,Ja,Jg],[Jc,Jq,Jb,K8,Jf,Je,Ja],[Jc,Jq,Jb,K8,Je,Ja,Jg],[JY,Jo,Jb,Jf,Je,Ja],[QC,Jo,Jb,Jf,Je,Ja],[Va,Jd,Jq,Jb,Jf,Je,Ja],[JI,Jd,Jq,Jb,Jf,Je,Ja],[JI,Jd,Jq,Jb,Je,Ja,Jg],[JI,Jd,Jb,Jr,Je,Ja,Jg],[KB,Jo,Jb,Jf,Je,Ja],[Jo,Jb,Vf,Jf,Je,Ja],[Jo,Jb,J1,Jf,Je,Ja],[Jq,Jb,YT,Jf,Je,Ja],[Jq,Jb,YU,Jf,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 183) (nx := stop_x_5) (decHints stop_P 1915 [0x724db5c294f611df,0x284f1b0f84fb0f24,0x1f01d40df50f081f,0x50df1750dfd40df8,0x50fa6f7150fb0f05,0x1020371246a6fed1,0xc24780f421424270,0x2cebb0f2c2472142,0xa1f0102484f212c4,0x1a1f031f2da1f02d,0xc40df214610131f0,0x101016210249b410,0xf06750df61a1f020,0x0550df1031f1750d,0xf67410c176cb0101,0x86f6a6f1a6f16450,0xb1f2c0f81b4fbb81,0x1f41f01bb13f111f,0x8b2db02032f22f20,0x7b96f0b8b196f0b2,0x6f2196f2c61f261f,0xd0f212cb0f203f19,0x0b00b28bb0f260f1,0x7f1a4f0310101010,0xf08d0df218ba4f0d,0x010101010101c40d,0x131011f51f2db0ac,0x4cf3650df71fac02,0x9f0df6c0d6f8f0df,0xf2c6f0171f6c19f0,0xf6c0d1f6cc1f0172,0xf0186f0101010171,0xc4f201217c161f11,0xd40df086f1681f10,0x186f086fd0f62f01,0xf32a4f101baf30b0,0x020ac60f03f52f42,0xfc0f72f7b2017b31,0xfc1f09f181bb1878,0xb6f1ac6ac1650f41,0x8b1fc4f50f01fd1f,0x141369c0141bb78f,0xbf0df2a2f6101010,0xf146f511df07f0df,0x1f1af82fa7fe2fd4,0xafe1fb5f7a5f91fe,0xe1f82ffaf9af0b42,0xaf3af92f4e0dfe6f,0x4daf801df60792f4,0x3710f5f101213f12,0x22c22c2030202020,0x6275fe4f75fd9f67,0x3e0fee0dfab626c2,0x28f17f2023f28f20,0xf2033fe5f202090f,0x48f2702049fe5f39,0x206206202048f27f,0xfcaf37f0e5f48f20,0x0205f0df001df207,0xb4037f320e4f217f,0x6f2a80dfcb2621df,0x7f039f27f29fa2ff,0x601df6722ceb2c23,0x90f23f41f676790f,0x76749fc01df6701f,0xf6732f49f33f22f6,0x6c070703701010a2,0xf6c0cd006f6c0310,0x1417165f010cd006,0xf494f70b472350df,0x06061616151f3bf4,0x3fb2f5cf2c43f05f,0x53f85f53ff9fb2f6,0x3f137be01dfb2f20,0xf20315f9c3767075,0x02029f216f020316,0x0263f7180f2125c7,0x72404216f080f202,0x0f21db2176cf1721,0x2c22c12ceb27cf18,0xc173f225f1f6f2c1,0x3f69f18cf6c02c12,0x2f2c42c447f007f8,0x7f6a0dfaa0df9cf4,0x2c57f7b1452f07f4,0xc79facf67f0cd041,0xc21762f2c67f80f2,0xb10b10b7477b1712,0xf12c5c2f1fd2f127,0xa3f45f0b42412cdc,0xb3f477f24261f0b4,0x3f4b0df4225f8b0b,0xb20b20bd50df742a,0xfccf80f173f280f0,0x7fbcf0cd04c3f2b3,0x2c2b0df80f2c99f8,0x127b21416c027d0f,0x412a9f35f199f212,0xf180f97fb3fa3f21,0x2c42c4f1f02f1fc3,0x293f89fa9f55f03f,0xc21470127b460f2c,0x745f218b12c22c12,0x218b97f77f213b14,0x14212c212c214147,0x187f21412c2122c2,0xc12c22c22c21255f,0x01012c22c2122c12,0x31f10bb00ca1f0bb,0x9f1201201010100c,0x5f0101010612160b,0xf06a7f73fe2f25f6,0x1d3fab682f1ab1b9,0x01016015c60eb010,0x611d0165f067b616,0x3b20601601616161,0xfc9f0aaf3ecfe3f2,0xe9f0afe7f01fcfd3,0x26f9c0df036f424f,0xf0df93f34f47f36f,0x4e3fa80df146f01b,0xf7b44d0df95fe7f0,0x34f424f0106241f7,0xfe3fc7f75fc7fecf,0x7101700c2f5f03c7,0x1df1210824d0df12,0x26f0101285f712e0,0xf9aff1f34f83f36f,0x127102146f0102fa,0xf10bf7b218b13b74,0xf67f079d0df04295,0xf13c40df2bcf2b0d,0x3f05afc40df0c40d,0x0dff3f38ff3f7aff,0x1014e7f170bf076f,0x6106f0df10619b04,0x17b10610101c9fab,0xb17b106106140106,0x2c12c12c7f0df16c,0xf46c464261614161,0xf2f11f3b4a5f0b2a,0x4f2823b74a5fe2f2,0x624b5fa7f9af04ff,0xb106266c0b6c2362,0x6366af08f0619c65,0x4271ff3f18f6c5f0,0x8f4b0dff2fc5f14f,0x1de0df6afccf04f0,0x4e0dfc5f3650df06,0x9f6af4af6a0df18f,0x1010101018cf3af8,0x01201df010101010,0x0128fd5f20601df1,0x01dfd5f420daf101,0x01d5f20eaf101208,0x21068f8af10358f1,0x8f2038fb9f25af70,0x6c5f65f14f070107,0xf8afb3fa3f08fa5f,0x3f6afb5f69f18f1a,0xe0df04f225ff2f1c,0x2af7b157f91f73fd,0x8b8af677f0b4645f,0x5f5f0df2c01df07b,0x26026c01dcf91f0e,0xf7f64ac381f61606,0x01d41031034024f1,0x1086f0ac08d0dfac,0x0cd01031b7f2c103,0x1d04031cd05f05f6,0x63632c10319d0df0,0x4d0df38f1720310c,0xc07026ce9f7af072,0x5f3b031086f0d7fa,0xbe1f34f031f5f02f,0x92f36f53f26fd4fa,0xfa4fab0fcfe7f24f,0x2c203102c48f001d,0x17b3102c2017b310,0x0206c03eb01bb120,0x15f615f2016f2b2f,0xf606263f01085f61,0x6143f6206c5cf0f9,0xb3201df7167b043f,0xf075f228f06f0217,0x043d9fe6fcafee0d,0x00af2c6462c64604,0x259f060c2f362012,0x202c47cf09b6cf08,0xb349c2095f22c616,0x0106106031cd5b08,0x02017b2c97f08af2,0x22c22c210c7f2d5f,0xbb617b712c12c22c,0xcb6f6109f60c60c1,0xd6f646e0ffbc6f60,0xb4f646171419fe0f,0xf646490f17158f61,0xafbbeaf4d1f90fc1,0x16bb646bb161614d,0x0b16bb0c170b160b,0x10b16bb58f10b141,0x161410b16161768f,0x61616168f668f12d,0x1dd7017171614161,0xf1321414a2f60616,0x41446f34f1d2f026,1098049]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 971 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[V6,Jc,Jd,J0,Jb,Jf,Je],[842150450,Jn,Jc,Jb,Jf,Je,Ja],[KS,Jq,Jb,Jy,Jf,Je,Ja],[3974950124,Jc,Jo,Jb,Jf,Je,Ja],[V7,Jz,Jc,Jq,Jb,Jf,Je],[JH,Jj,Jx,Jc,Jd,Jb,Je],[JH,Jh,Jx,Jc,Jd,Jb,Jf],[JH,Jh,Jl,Jc,Jd,Jb,Jf,Ja],[JH,Jh,Ji,Jc,Jd,Jb,Jf,Ja],[JH,Jt,Jl,Jd,Jf,Je,Ja],[JH,Jx,Ji,Jc,Jd,Jf,Je,Ja],[JH,Jx,Jc,Jd,Jb,Jf,Jm],[JH,Jx,Jc,Jd,Jb,Je,Jg],[JH,Kx,Jc,Jd,Jb,Jf,Je],[JH,JC,Js,Jc,Jf,Je,Ja],[JH,Js,Jc,Jd,J0,Jf,Je],[JH,Js,Jc,Jy,Jf,Je,Ja],[JH,Jn,Jc,Jb,Jf,Je,Ja],[JH,Jl,Jc,Jd,Jb,Je,Ja,Jg],[JH,J3,Jc,Jd,Jb,Jf,Je],[JH,Ji,Jc,Jd,Jb,Je,Ja,Jg],[JH,Ji,Jd,Jr,Jf,Je,Ja],[JH,Jc,Vs,Jd,Jb,Jf,Je],[JH,Jc,Jd,J0,Jb,Jf,Je],[JH,Jc,Jo,Jb,Jf,Je,Ja],[JH,Jc,Jq,Jy,Jf,Je,Ja],[V8,Jn,Jc,Jb,Jf,Je,Ja],[Jj,Jh,Jt,Jc,Jd,Jb,Jf,Ja],[Jj,Jh,Jt,Jc,Jd,Jb,Je,Ja],[Jj,Jh,Jt,Jc,Jd,Jb,Ja],[Jj,Jh,JC,Jc,Jd,Jb,Ja],[Jj,Jh,Js,Jc,Jd,Jb,Ja],[Jj,Jh,Jl,Jc,Jd,Jb,Jf,Ja],[Jj,Jh,Jl,Jc,Jd,Jb,Je,Ja],[Jj,Jh,Jl,Jc,Jd,Jb,Ja],[Jj,Jh,Ji,Jc,Jd,Jb,Jf,Ja],[Jj,Jh,Ji,Jc,Jd,Jb,Je,Ja],[Jj,Jh,Ji,Jc,Jd,Jb,Ja],[Jj,Jh,Qd,Jc,Jd,Jb,Ja],[Jj,Jh,QB,Jc,Jd,Jb,Ja],[Jj,Jh,Jc,KG,Jd,Jb,Ja],[Jj,Jh,Jc,JY,Jd,Jb,Ja],[Jj,Jh,Jc,Jd,Jq,Jb,Ja],[Jj,Jh,Jc,Jd,JV,Jb,Ja],[Jj,Jh,Jc,Jd,K6,Jb,Ja],[Jj,Jh,Jc,Jd,Jb,QH,Ja],[Jj,Jh,Jc,Jd,Jb,KC,Ja],[Jj,Jh,Jc,Jd,Jb,Jr,Jf,Ja],[Jj,Jh,Jc,Jd,Jb,Jr,Je,Ja],[Jj,Jh,Jc,Jd,Jb,Jr,Ja],[Jj,Jh,Jc,Jd,Jb,Jy,Ja],[Jj,Jh,Jc,Jd,Jb,Ja],[Jj,Jh,Jc,Jd,Jb,Jg],[Jj,JJ,Jt,Jc,Jd,Jb,Je,Ja],[Jj,JJ,Jl,Jc,Jd,Jb,Je,Ja],[Jj,JJ,Ji,Jc,Jd,Jb,Je,Ja],[Jj,JJ,Jc,Jd,Jb,Jr,Je,Ja],[Jj,Kk,Ji,Jc,Jd,Jb,Je,Ja],[Jj,Jt,J8,Jc,Jd,Jb,Je,Ja],[Jj,Jt,Jl,Jd,Jb,Je,Ja],[Jj,Jt,Jc,Jd,Jb,Jf,Ja,Jm],[Jj,Jt,Jc,Jd,Jb,KJ,Je,Ja],[Jj,Jt,Jc,Jd,Jb,Je,Ja,Jg],[Jj,Jt,Jc,Jd,Jb,Je,Jg],[Jj,Jt,Jc,Jd,Jb,Ja,Jm],[Jj,XO,Jc,Jd,Jb,Je,Ja],[Jj,QO,Jc,Jd,Jb,Je,Ja],[Jj,Kl,Jc,Jd,Jb,Je,Ja],[Jj,Vm,Jc,Jd,Jb,Je,Ja],[Jj,Kh,Jc,Jd,Jb,Ja],[Jj,Jx,Jc,Jd,Jb,Je,Jg],[Jj,Q4,Jc,Jd,Jb,Je,Ja],[Jj,Qx,Jc,Jd,Jb,Je,Ja],[Jj,Jp,Jc,Jd,Jb,Je,Ja],[Jj,Jp,Jc,Jd,Je,Ja],[Jj,K1,Jc,Jd,Jb,Je,Ja],[Jj,Kr,Jc,Jd,Jb,Je,Ja],[Jj,JC,Js,Jc,Jb,Je,Ja],[Jj,JC,Jl,Jd,Jb,Je,Ja],[Jj,JC,Jc,Jd,Jb,Ja,Jm],[Jj,Js,Jz,Jc,Jb,Je,Ja],[Jj,Js,Jc,Jd,Jb,Ja,Jm],[Jj,Js,Jc,Jb,Jy,Je,Ja],[Jj,Jn,Jc,Jd,Jb,Je,Ja],[Jj,Jn,Jc,Jb,Jr,Je,Ja],[Jj,Jn,Jc,Jb,Jf,Je,Ja],[Jj,Jn,Jc,Jb,Je,Ja],[Jj,J8,Ji,Jc,Jd,Jb,Je,Ja],[Jj,Jz,Ji,Jc,Jd,Jb,Je,Ja],[Jj,Jz,Jc,Jd,Jb,Jm],[Jj,Jz,Jc,Jq,Jb,Je,Ja],[Jj,JO,Jc,Jb,Je,Ja],[Jj,Ju,Jc,Jb,Je,Ja],[Jj,0x5050505000500050,Jc,Jd,Jb,Je,Ja],[Jj,Jl,Jw,Jd,Jb,Je,Ja],[Jj,Jl,JD,Jd,Jb,Je,Ja],[Jj,Jl,QB,Jd,Jb,Je,Ja],[Jj,Jl,Jc,Jd,Jb,Jf,Ja,Jm],[Jj,Jl,Jc,Jd,Jb,KJ,Je,Ja],[Jj,Jl,Jc,Jd,Jb,Je,Ja],[Jj,Jl,Jc,Jd,Jb,Je,Ja,Jg],[Jj,Jl,Jc,Jd,Jb,Je,Jg],[Jj,Jl,Jc,Jd,Jb,Ja,Jm],[Jj,Jl,KG,Jd,Jb,Je,Ja],[Jj,Jl,Jd,Jq,Jb,Je,Ja],[Jj,Jl,Jd,Jb,Jr,Je,Ja],[Jj,0x5050505055505550,Jc,Jd,Jb,Je,Ja],[Jj,VJ,Jc,Jd,Jb,Je,Ja],[Jj,Ky,Jc,Jd,Jb,Je,Ja],[Jj,Qj,Jc,Jd,Jb,Je,Ja],[Jj,Xj,Jc,Jd,Jb,Je,Ja],[Jj,KT,Jc,Jd,Jb,Je,Ja],[Jj,Vn,Jc,Jd,Jb,Je,Ja],[Jj,Xl,Jc,Jd,Jb,Ja],[Jj,Jw,Ji,Jd,Jb,Je,Ja],[Jj,Jw,Jc,Jd,Jb,Je,Jg],[Jj,Qk,Jc,Jd,Jb,Je,Ja],[Jj,JS,Jc,Jd,Jb,Je,Ja],[Jj,JS,Jd,Jb,Je,Ja],[Jj,JB,Jc,Jd,Jb,Je,Ja],[Jj,JB,Jd,Jb,Je,Ja],[Jj,KU,Jc,Jd,Jb,Je,Ja],[Jj,Ji,Jc,Jd,Jb,Jf,Ja,Jm],[Jj,Ji,Jc,Jd,Jb,K9,Je,Ja],[Jj,Ji,Jc,Jd,Jb,KJ,Je,Ja],[Jj,Ji,Jc,Jd,Jb,Je,Ja,JR],[Jj,Ji,Jc,Jd,Jb,Je,Ja,Jg],[Jj,Ji,Jc,Jd,Jb,Je,Jg],[Jj,Ji,Jc,Jd,Jb,Ja,Jm],[Jj,Ji,KG,Jd,Jb,Je,Ja],[Jj,Ji,Jd,Jq,Jb,Je,Ja],[Jj,Ji,Jd,Jb,Jr,Je,Ja],[Jj,Q8,Jc,Jd,Jb,Je,Ja],[Jj,J4,Jc,Jd,Jb,Je,Ja],[Jj,Qm,Jc,Jd,Jb,Je,Ja],[Jj,Xn,Jc,Jd,Jb,Je,Ja],[Jj,K2,Jc,Jd,Jb,Ja],[Jj,JD,Jc,Jd,Jb,Je,Jg],[Jj,QB,Jc,Jd,Jb,Ja,Jm],[Jj,KF,Jd,Jb,Je,Ja],[Jj,JA,Jd,Jb,Je,Ja],[Jj,Jc,QS,Jd,Jb,Je,Ja],[Jj,Jc,Kc,Jd,Jb,Je,Ja],[Jj,Jc,KG,Jd,Jb,Ja,Jm],[Jj,Jc,JY,Jd,Jb,Je,Ja],[Jj,Jc,QC,Jd,Jb,Je,Ja],[Jj,Jc,VP,Jd,Jb,Je,Ja],[Jj,Jc,Kz,Jd,Jb,Je,Ja],[Jj,Jc,KB,Jd,Jb,Je,Ja],[Jj,Jc,K3,Jb,Jr,Je,Ja],[Jj,Jc,Ka,Jd,Jb,Ja],[Jj,Jc,Jd,Qo,Jb,Je,Ja],[Jj,Jc,Jd,KX,Jb,Je,Ja],[Jj,Jc,Jd,K4,Jb,Je,Ja],[Jj,Jc,Jd,K5,Jb,Je,Ja],[Jj,Jc,Jd,KM,Jb,Je,Ja],[Jj,Jc,Jd,JG,Jb,Je,Ja],[Jj,Jc,Jd,Jo,Jb,Je,Ja],[Jj,Jc,Jd,QT,Jb,Je,Ja],[Jj,Jc,Jd,Jq,Jb,Ja,Jm],[Jj,Jc,Jd,QF,Jb,Je,Ja],[Jj,Jc,Jd,QG,Jb,Je,Ja],[Jj,Jc,Jd,Ko,Jb,Ja],[Jj,Jc,Jd,Jv,Jb,Je,JE],[Jj,Jc,Jd,Jv,Jb,Je,Jg],[Jj,Jc,Jd,JV,Jb,Je,Ja],[Jj,Jc,Jd,K6,Jb,Ja,Jm],[Jj,Jc,Jd,QU,Jb,Je,Ja],[Jj,Jc,Jd,KN,Jb,Je,Ja],[Jj,Jc,Jd,Qq,Jb,Je,Ja],[Jj,Jc,Jd,Jk,Jb,Je,Ja],[Jj,Jc,Jd,Jk,Je,Ja],[Jj,Jc,Jd,Jb,Vy,Je,Ja],[Jj,Jc,Jd,Jb,K7,Je,Ja],[Jj,Jc,Jd,Jb,QH,Ja,Jm],[Jj,Jc,Jd,Jb,KC,Je,Ja],[Jj,Jc,Jd,Jb,Vz,Je,Ja],[Jj,Jc,Jd,Jb,Qe,Je,Ja],[Jj,Jc,Jd,Jb,Xy,Je,Ja],[Jj,Jc,Jd,Jb,JW,Je,Ja],[Jj,Jc,Jd,Jb,QI,Jr,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 971) (nx := stop_x_6) (decHints stop_P 1315 [0x142c121e93df266f,0x6fb10c0824df722c,0x85f2db729f2010c1,0x0b0f20202021c0db,0x1ad1df241ba1f472,0xd1df50201cd1df20,0x10147b02420207be,0x9b0250f422c421fb,0x2031f2020263b202,0xeb2150f2a1f4247b,0xb431f14170bfb40f,0x12c4210bfb71b0f3,0xf0320b7f21212c8b,0x0f2b1f074f0324c0,0x10212ed74f2041fc,0xaf017b1017bed7b2,0x03071752f0301c19,0x3f52f42f1d0f012f,0xf021ed112f51f100,0x030b4f511df8521d,0x0f030c1f7469f60f,0x0ac60f11fed09f07,0x1f1ed70f71fedb6f,0x0212ed81f1010edd,0x051fed061f2ed0ed,0x042fed062f2ed0ed,0xdf10124cf111f0ed,0x12a4f171f0ed0721,0x0202012c6f081f10,0xed1ed020201ed1ed,0x31df2012ed020201,0x1df1012ed02029c0,0xa0df172f0301f0a3,0xf19f1002f0322f0a,0xf2012102fd6f1072,0x2f60f012ed021032,0xdf05b403b52fc0f7,0x4f5b05b064708251,0xf30c4f5b1351df0d,0xb430125f70f01098,0xdf60323b24759f49,0x402406c8f0430771,0xeb64c0f62482f247,0x74f2f0f62e6f0646,0x2402474f274f2f0f,0x8f771df4e1f21203,0x02b1fe6f40103ebc,0x7040243432120324,0x10492f04050370eb,0x074037020577b070,0x0713f037d8f13f04,0x7b10341404070702,0xb717b717424e0f14,0x0101f0f107b21017,0xf0101f6f0710100d,0x7b3071eb2fb014f6,0xf39fe4f4014184f2,0xf45c2c8b2c4eb284,0x27f290f23f4c4f84,0xf23f37f84f4eb01f,0x7f7284f127b54f90,0x84f284f4184fe4f1,0xd01403032f22f33f,0x4f017cf70f471012,0xf6f012a2f43fa2ff,0x0105f0f4f1014b0d,0x082f1b2f0743f00c,0x012b2df41034140a,0xdf4212c2df715f24,0x042f53f25c79b8b2,0xe2dfab030811e2df,0x112f714738b2df02,0x015049b103e2df14,0xc1452fab7417b747,0x3f163f0ab4fbab65,0x12f2112f170f1ab5,0xe1f4fb701412f17b,0xf23c241417340141,0xed2df414103414e4,0xf5cf747010345c9b,0x2df712fb23fb7262,0x3f10103fb3e2df2e,0x410341407070d0f6,0x49b49b4070143731,0x3c047034045c23c2,0x0109b07040704040,0x45f2dfc2f0404104,0x4504045c0101c2f0,0x503079f63b063df0,0x0acf940dfed03016,0xdf073f7b20210303,0x504035fd33df6163,0x67b2ffb47466cf04,0xf0c9b40263df460f,0xf8cf06eb0c65c093,0xf0ff1f1f0f647ff0,0x83f70f5f0f0f0f10,0xda2f73f70f212f0f,0x7f4740d33df470fe,0x4ffb0c34049b11f4,0xb59f7281f83f40cf,0x034a53df0c217f4f,0xfb4244cf6a0df101,0x63df0c850df42423,0xf8cf101034263df1,0x7403706040104009,0x05cf2f0f0f0fc2f0,0x203c03c07053ff0f,0x0f0707057070c010,0xf10126a0df147f0f,0x403414354340863d,0xe0f2141371414040,0xcf0130e0f2424230,0x7b401eb132140127,0x0215c13fb177b034,0x010305ffb3c0c2d4,0x1a6ffb10cc6f57f1,0x01083f10210c13fb,0x070343731257f43f,0x13f0470340429f24,0x0f1f0f0202030fb4,0x404045404040401f,0x92f04cb3df92f040,0x0204050404020407,0x0ab3df2012f0f1d2,0xf23c23c273435207,0x2015f454070230e0,12677218864]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Jj,Jc,Jd,Jb,Vf,Je,Ja],[Jj,Jc,Jd,Jb,XA,Je,Ja],[Jj,Jc,Jd,Jb,Qs,Je,Ja],[Jj,Jc,Jd,Jb,J1,Je,Ja],[Jj,Jc,Jd,Jb,0xfafafafaaafaaafa,Je,Ja],[Jj,Jc,Jd,Jb,KO,Je,Ja],[Jj,Jc,Jd,Jb,0xfafafafaf0faf0fa,Je,Ja],[Jj,Jc,Jd,Jb,Jr,Jf,Ja,Jm],[Jj,Jc,Jd,Jb,Jr,KJ,Je,Ja],[Jj,Jc,Jd,Jb,Jr,Je,Ja],[Jj,Jc,Jd,Jb,Jr,Je,Ja,Jg],[Jj,Jc,Jd,Jb,Jr,Je,Jg],[Jj,Jc,Jd,Jb,Jr,Ja,Jm],[Jj,Jc,Jd,Jb,0xfafafafafffafffa,Je,Ja],[Jj,Jc,Jd,Jb,KZ,Je,Ja],[Jj,Jc,Jd,Jb,Jy,Ja,Jm],[Jj,Jc,Jd,Jb,QJ,Je,Ja],[Jj,Jc,Jd,Jb,Qt,Ja],[Jj,Jc,Jd,Jb,JR,Jm],[Jj,Jc,KW,Jb,Je,Ja],[Jj,Jc,Jo,Jb,Jf,Je,Ja],[Jj,Jc,Jo,Jb,Je,Ja],[Jj,Jc,Jq,Jb,Jy,Je,Ja],[Jh,Vj,Jc,JY,Jd,Jb,Ja],[Jh,Vj,Jc,Jd,Jb,Ja],[Jh,JN,Jt,Jc,Jd,Jb,Jf,Ja],[Jh,JN,JP,Jc,Jd,Jb,Ja],[Jh,JN,Jl,Jc,Jd,Jb,Jf,Ja],[Jh,JN,Ji,Jc,Jd,Jb,Jf,Ja],[Jh,JN,Jc,Jd,Jb,Jr,Jf,Ja],[Jh,Qg,Jc,Jd,Jb,KC,Ja],[Jh,Qg,Jc,Jd,Jb,Ja],[Jh,Vk,Jc,Jd,Jb,Jr,Jf,Ja],[Jh,Kk,Ji,Jc,Jd,Jb,Jf,Ja],[Jh,Jt,JU,Jc,Jd,Jb,Jf,Ja],[Jh,Jt,Jl,Jd,Jb,Jf,Ja],[Jh,Jt,Jc,Jd,JF,Jb,Jf,Ja],[Jh,Jt,Jc,Jd,Jb,Q0,Jf,Ja],[Jh,Jt,Jc,Jd,Jb,Jf,Kj,Ja],[Jh,Jt,Jc,Jd,Jb,Jf,Kq,Ja],[Jh,Jt,Jc,Jd,Jb,Jf,Ja,Jg],[Jh,Jt,Jc,Jd,Jb,Je,Ja,Jg],[Jh,Jt,Jc,Jd,Jb,Ja,Jg],[Jh,VC,Jc,JY,Jd,Jb,Jf,Ja],[Jh,VC,Jc,Jd,Jb,Jf,Ja],[Jh,Q3,Jc,Jd,Jb,Jf,Ja],[Jh,Kl,Jc,Jd,Jq,Jb,Jf,Ja],[Jh,Kl,Jc,Jd,Jb,Jf,Ja],[Jh,JP,Jl,Jc,Jd,Jb,Jf,Ja],[Jh,JP,Ji,Jc,Jd,Jb,Jf,Ja],[Jh,Kb,Jc,Jd,Jb,Ja],[Jh,Vm,Jc,Jd,Jb,Jf,Ja],[Jh,Jx,Ji,Jc,Jd,Jb,Jf,Ja],[Jh,Jx,Qd,Jc,Jd,Jb,Jf,Ja],[Jh,Q4,Jc,Jd,Jb,Jf,Ja],[Jh,Qx,Jc,Jd,Jb,Jf,Ja],[Jh,Jp,Jc,Jd,Jb,Jf,Ja],[Jh,Jp,Jc,Jd,Jb,Ja,Jg],[Jh,Jp,Jc,Jd,Jf,Ja],[Jh,Jp,Jc,Jd,Ja,Jg],[Jh,V9,Jc,Jd,Jb,Jf,Ja],[Jh,Kr,Jc,Jd,Jb,Jf,Ja],[Jh,JC,Js,Jc,Jb,Jf,Ja],[Jh,JC,Jl,Jd,Jb,Jf,Ja],[Jh,JC,Jc,Jd,Jb,Ja,Jg],[Jh,Js,Jz,Jc,Jb,Jf,Ja],[Jh,Js,Ji,Jc,Jd,Jb,Jf,Ja],[Jh,Js,Jc,Jd,Jb,Ja,Jg],[Jh,Js,Jc,Jb,Jy,Jf,Ja],[Jh,Jn,Jc,Jd,Jb,Jf,Ja],[Jh,Jn,Jc,Jb,Jr,Jf,Ja],[Jh,Jn,Jc,Jb,Jf,Je,Ja],[Jh,Jn,Jc,Jb,Jf,Ja],[Jh,JU,Ji,Jc,Jd,Jb,Jf,Ja],[Jh,Jz,Ji,Jc,Jd,Jb,Jf,Ja],[Jh,Jz,Jc,Jq,Jb,Jf,Ja],[Jh,JO,Jc,Jb,Jf,Ja],[Jh,Ju,Jc,Jb,Jf,Ja],[Jh,Ju,Jc,Jb,Ja,Jg],[Jh,Xh,Jc,Jd,JV,Jb,Jf,Ja],[Jh,Xh,Jc,Jd,Jb,Jf,Ja],[Jh,Jl,Jw,Jd,Jb,Jf,Ja],[Jh,Jl,JD,Jd,Jb,Jf,Je,Ja],[Jh,Jl,JD,Jd,Jb,Jf,Ja],[Jh,Jl,Qd,Jd,Jb,Jf,Ja],[Jh,Jl,Jc,VO,Jd,Jb,Jf,Ja],[Jh,Jl,Jc,Jd,JF,Jb,Jf,Ja],[Jh,Jl,Jc,Jd,JV,Jb,Jf,Ja],[Jh,Jl,Jc,Jd,Jb,KC,Jf,Ja],[Jh,Jl,Jc,Jd,Jb,Q0,Jf,Ja],[Jh,Jl,Jc,Jd,Jb,Jf,Kj,Ja],[Jh,Jl,Jc,Jd,Jb,Jf,YX,Ja],[Jh,Jl,Jc,Jd,Jb,Jf,J2,Ja],[Jh,Jl,Jc,Jd,Jb,Jf,Ja],[Jh,Jl,Jc,Jd,Jb,Jf,Ja,JE],[Jh,Jl,Jc,Jd,Jb,Jf,Ja,Jg],[Jh,Jl,Jc,Jd,Jb,Je,Ja,Jg],[Jh,Jl,Jc,Jd,Jb,Ja,Jg],[Jh,Jl,JY,Jd,Jb,Jf,Ja],[Jh,Jl,Jd,Jq,Jb,Jf,Ja],[Jh,Jl,Jd,Jb,Jr,Jf,Ja],[Jh,VI,Jc,Jd,Jb,KC,Jf,Ja],[Jh,VI,Jc,Jd,Jb,Jf,Ja],[Jh,Xi,Jc,Jd,Jb,Jf,Ja],[Jh,Ky,Jc,Jd,Jb,Jf,Je,Ja],[Jh,Ky,Jc,Jd,Jb,Jf,Ja],[Jh,Q6,Jc,Jd,Jb,Jf,Ja],[Jh,Q7,Jc,Jd,Jb,Jf,Ja],[Jh,KT,Jc,Jd,Jb,Jf,Ja],[Jh,Xk,Jc,Jd,Jb,Ja],[Jh,Vn,Jc,Jd,Jb,Jf,Ja],[Jh,Jw,Ji,Jd,Jb,Jf,Je,Ja],[Jh,Jw,Ji,Jd,Jb,Jf,Ja],[Jh,Jw,Jc,Jd,JV,Jb,Jf,Ja],[Jh,Qk,Jc,Jd,Jb,Jf,Ja],[Jh,JS,Jc,Jd,Jb,Jf,Ja],[Jh,JS,Jd,Jb,Jf,Ja],[Jh,JB,Jc,Jd,Jb,Jf,Ja],[Jh,JB,Jc,Jd,Jb,Ja,Jg],[Jh,JB,Jd,Jb,Jf,Ja],[Jh,JB,Jd,Jb,Ja,Jg],[Jh,VK,Jc,Jd,Jb,Jf,Ja],[Jh,0xa0a0a0a00000a0a0,Jc,Jd,JV,Jb,Jf,Ja],[Jh,Ji,Jc,Jd,JF,Jb,Jf,Ja],[Jh,Ji,Jc,Jd,Jv,Jb,Jf,Ja],[Jh,Ji,Jc,Jd,JV,Jb,Jf,Ja],[Jh,Ji,Jc,Jd,Jb,KC,Jf,Ja],[Jh,Ji,Jc,Jd,Jb,Jy,Jf,Ja],[Jh,Ji,Jc,Jd,Jb,KQ,Jf,Ja],[Jh,Ji,Jc,Jd,Jb,Q0,Jf,Ja],[Jh,Ji,Jc,Jd,Jb,Jf,Kj,Ja],[Jh,Ji,Jc,Jd,Jb,Jf,Kq,Ja],[Jh,Ji,Jc,Jd,Jb,Jf,J2,Ja],[Jh,Ji,Jc,Jd,Jb,Jf,Ja,JR],[Jh,Ji,Jc,Jd,Jb,Jf,Ja,JE],[Jh,Ji,Jc,Jd,Jb,Jf,Ja,Jg],[Jh,Ji,Jc,Jd,Jb,Je,Ja,Jg],[Jh,Ji,Jc,Jd,Jb,Ja,Jg],[Jh,Ji,JY,Jd,Jb,Jf,Ja],[Jh,Ji,Jd,Jq,Jb,Jf,Ja],[Jh,Ji,Jd,Jb,Jr,Jf,Ja],[Jh,Xm,Jc,Jd,Jb,KC,Jf,Ja],[Jh,Ql,Jc,JY,Jd,Jb,Jf,Ja],[Jh,Ql,Jc,Jd,Jb,Jf,Ja],[Jh,J4,Jc,Jd,Jb,Jf,Je,Ja],[Jh,J4,Jc,Jd,Jb,Jf,Ja],[Jh,KL,Jc,Jd,Jb,Jf,Ja],[Jh,Q9,Jc,Jd,Jb,Jf,Ja],[Jh,Vq,Jc,JY,Jd,Jb,Ja],[Jh,Vq,Jc,Jd,Jb,Ja],[Jh,KV,Jc,Jd,Jb,Ja],[Jh,JD,Jc,Jd,JV,Jb,Jf,Ja],[Jh,Qd,Jc,Jd,Jv,Jb,Jf,Ja],[Jh,Qd,Jc,Jd,Jb,Ja,Jg],[Jh,KF,Jd,Jb,Jf,Ja],[Jh,JA,Jc,Jd,Jb,Ja,Jg],[Jh,JA,Jd,Jb,Jf,Ja],[Jh,JA,Jd,Jb,Ja,Jg],[Jh,Jc,QS,Jd,Jb,Jf,Ja],[Jh,Jc,KG,Jd,Jb,Jf,Ja],[Jh,Jc,VM,Jd,Jb,Jf,Ja],[Jh,Jc,JY,Jd,Jb,Ja,Jg],[Jh,Jc,QC,Jd,Jb,Jf,Ja],[Jh,Jc,Vr,Jd,Jb,Jf,Ja],[Jh,Jc,Kz,Jd,Jb,Jf,Ja],[Jh,Jc,KB,Jd,Jb,Jf,Ja],[Jh,Jc,K3,Jb,Jr,Jf,Ja],[Jh,Jc,J9,Jd,Jb,Ja],[Jh,Jc,Kv,Jb,Ja,Jg],[Jh,Jc,Jd,Qo,Jb,Jf,Ja],[Jh,Jc,Jd,KX,Jb,Jf,Ja],[Jh,Jc,Jd,K4,Jb,Jf,Ja],[Jh,Jc,Jd,K5,Jb,Jf,Ja],[Jh,Jc,Jd,KM,Jb,Jf,Ja],[Jh,Jc,Jd,JG,Jq,Jb,Jf,Ja],[Jh,Jc,Jd,JG,Jb,Jf,Ja],[Jh,Jc,Jd,Jo,Jb,Jf,Ja],[Jh,Jc,Jd,QT,Jb,Jf,Ja],[Jh,Jc,Jd,Jq,Jb,Ja,Jg],[Jh,Jc,Jd,JF,Jb,Jr,Jf,Ja],[Jh,Jc,Jd,JF,Jb,J2,Ja],[Jh,Jc,Jd,QE,Jb,KC,Ja],[Jh,Jc,Jd,QE,Jb,Ja],[Jh,Jc,Jd,Kn,Jb,Ja],[Jh,Jc,Jd,QF,Jb,Jf,Ja],[Jh,Jc,Jd,QG,Jb,Jf,Ja],[Jh,Jc,Jd,Jv,JV,Jb,Jf,Ja],[Jh,Jc,Jd,Jv,Jb,Jf,JE],[Jh,Jc,Jd,JV,Jb,Ja,Jg],[Jh,Jc,Jd,K6,Jb,Jf,Ja],[Jh,Jc,Jd,QU,Jb,Jf,Ja],[Jh,Jc,Jd,KN,Jb,Jf,Ja],[Jh,Jc,Jd,Qq,Jb,Jf,Ja],[Jh,Jc,Jd,Jk,Jb,Jf,Ja],[Jh,Jc,Jd,Jk,Jb,Ja,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 971) (nx := stop_x_6) (decHints stop_P 1535 [0x8d3df4070404066f,0x9cf401030eb9d3df,0x41eb14130414119f,0x07f2023c23c27130,0x0df2023c23c24230,0x27f07d3df10230a8,0x337f8d3df0cb0503,0x102fe0f201fb14a0,0x41223f0179d3df10,0x1472fcb1067f5052,0x10cb6cb90feb05c7,0x52133f20121cb9cf,0xf2012402f102f101,0x124021041fb23049,0x3f01225f01304e0f,0x40c6bb640c070127,0x9f193f35f4d4fa6f,0x35facfa6f40cb4f7,0x6f41a6ffb3c9b93f,0xfc1ff1fa6f14717a,0x18b3143c143714d1,0xdf3bcfccf4b0df10,0x2ecf38bd40df1d40,0x103031c11c395f03,0x831df03b3f711df8,0xfdbdcf023bfdba3f,0x03c3fdb77f3bf345,0xf101ac10a8f199f3,0xde0df2db03dbf51d,0x55f831df255f8caf,0xf02030103971df03,0xfd3f87f297f8631d,0x0df060320a71dfc0,0x2ac731df02ac629c,0xbc0fe2fa9f2d2fac,0x328202dbbcf65f1b,0x1c3b971dfdb82120,0xc0dfdb1c803db00f,0x8202db1bb1bb41f9,0x16f8b881df212032,0xc9fb21dfbb981df2,0x8b3802db012fcf02,0x126ffaf2c21df0b3,0x120388b88b5e1df2,0x29cec207b07b0108,0xf230d9fdbf9f0381,0x20af02ac129c6e1d,0xdb391dfd7f020e9f,0xdf2491df0375fc7f,0x1df1dbd7f0e3f4d0,0x5db00b08180db05e,0xb158b08b030bb18b,0x10196f01291f12b7,0x07b21017b0817b7c,0x0104c0101ac105ac,0x01096f0121bb0db1,0x9d201012b0101051,0x1018b12127b301c1,0x299f1f2f96ff3f12,0xdbdc12c142cdb8b1,0xdc22fb5f8bdcdbdc,0xbdc04f1afdb8b121,0x3f12e7f96f212127,0xa3f2f7f196f196ff,0x62df32f01f2afa5f,0x201010b013030bb0,0x2b3af4c1c01df46f,0xf07b014af03af101,0xc5f087f114f0125a,0xdb03bb4e2df0a9f1,0xb10131bb13a2df8b,0x5f28b021014b2df8,0x2184c2df18af83be,0x0df21087c8b88b20,0x03138b9b2df51fee,0x87c4e2df55f1c103,0xdf030c3f28f2bbdb,0x21df01035c2df3a2,0x21df1db1030818bb,0xd21df010317b1c2c,0xcf52fd9fd5f17b1c,0xbf0df0ab0309b100,0x1df01ac1abee0df1,0xe9f38f17b7af21e2,0x01c7c15c2df8b52f,0x1db7b101c018b121,0x7f0df28f3f21c28b,0xb1db1030bb18b45f,0x8b7c10103087c288,0x8030424261f8f0df,0x2302189f0df08f20,0x7cdb3cf4e2df8b28,0x3fbf0df7c1010308,0x1030bb18b0801c00,0x83238018b21c01db,0xdbc03df2011c21c2,0x21020203421dfdb8,0x21024f2101224f08,0x13097ff5f1ac388f,0xaf0d2faaf1a11bf2,0x06f10348f201df1b,0x03df208baf0001df,0x3df0608b80828b0c,0x241dfdb8b141df36,0x911df8a11df03030,0xb11df101021433df,0xdfbb363dffcf0bf8,0xdf27c441dfdb1341,0x62c11df7c177fe01,0x03030541dfed0301,0x3641dfe33df463df,0x116f741df0101030,0x4f8210841df7b202,0x85030941df5afbb2,0xf14fbbf5f8601df0,0xf6563df060ff9f36,0xf065030a41dff33d,0xf1ac6611dfac621d,0xac5ac0ac10acb41d,0xac212ac811dfdaf0,0xd0af34fc5f78faaf,0xdb8bbe33df8060fe,0x8f2bb01d41dfbb1c,0xbb71f611df4b0df6,0xfbbc11df801201c8,0x1c2db81f811df23a,0xf911dfe7fcaf21c1,0x12bbdcf2bf21c41d,0xbb53dfbbccf221df,0x1bb1010301bb8bb0,0x03042420a4f321df,0x2080b421df28200b,0xdf363dfbb828b230,0x30801df1bb1c8463,0x621dfbb1c802b0df,0x9c086f0108180b6f,0x86f065f221df68f1,0x13b08b2ed08b86f1,0x63df039f0df08fdb,0x2ac0ac0388b88b17,0x1c0ee0dfac08f0df,0xf0df2ac0383dfac0,0x07af921dfac0ac06,0xb63df01c01cbaf01,0xbaf05f0df821dfac,0x021df31511df0202,0x8af1c03b201c3512,0x03b008f2121df050,0x2321df01611df0ac,0x2031711dfa21df31,0x81db18b013802031,0xb23091f218b13010,0x1df013091f27c218,0x100f07b278f012c0,0x7b03017b7c010132,0x2021013017c17b7c,0xbbb121a50df011c0,0x1df1c7b00fa50df0,0x03014afe31dfbbd3,0xb1bbc6ff21df7b01,0x301bb1bb1bb1bb1b,0x10811df102011c01,0x7f911df312f21df0,0xf2bf2db95f20ecff,0xfdbe01df09c07f0d,0x20831c301226f028,0x5f2db5db09b3df31,0x3181801ac1ac0208,0x1807b0181801c030,0xd5fd3f331df36f18,0x1df34f1ac1ac0203,0xd7f0202038fe2f43]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jh,Jc,Jd,Jk,Jf,Ja],[Jh,Jc,Jd,Jk,Ja,Jg],[Jh,Jc,Jd,Jb,Vy,Jf,Ja],[Jh,Jc,Jd,Jb,QH,Jf,Ja],[Jh,Jc,Jd,Jb,QV,Jf,Ja],[Jh,Jc,Jd,Jb,KC,Ja,Jg],[Jh,Jc,Jd,Jb,Vz,Jf,Ja],[Jh,Jc,Jd,Jb,Qe,Jf,Ja],[Jh,Jc,Jd,Jb,VW,Jf,Ja],[Jh,Jc,Jd,Jb,JW,Jf,Ja],[Jh,Jc,Jd,Jb,Qr,Jr,Jf,Ja],[Jh,Jc,Jd,Jb,QX,Jf,Ja],[Jh,Jc,Jd,Jb,VX,Jf,Ja],[Jh,Jc,Jd,Jb,QY,Jf,Ja],[Jh,Jc,Jd,Jb,J1,Jf,Ja],[Jh,Jc,Jd,Jb,YS,Jf,Ja],[Jh,Jc,Jd,Jb,KO,Jf,Ja],[Jh,Jc,Jd,Jb,0xfafafafaf0f0fafa,Jf,Ja],[Jh,Jc,Jd,Jb,Jr,Q0,Jf,Ja],[Jh,Jc,Jd,Jb,Jr,Jf,Kj,Ja],[Jh,Jc,Jd,Jb,Jr,Jf,Ja],[Jh,Jc,Jd,Jb,Jr,Jf,Ja,Jg],[Jh,Jc,Jd,Jb,Jr,Je,Ja,Jg],[Jh,Jc,Jd,Jb,Jr,Ja,Jg],[Jh,Jc,Jd,Jb,0xfafafafafffffafa,Jf,Ja],[Jh,Jc,Jd,Jb,KZ,Jf,Ja],[Jh,Jc,Jd,Jb,Jy,Ja,Jg],[Jh,Jc,Jd,Jb,QJ,Jf,Ja],[Jh,Jc,Jd,Jb,Kf,Ja],[Jh,Jc,Jd,Jb,Kp,Ja],[Jh,Jc,Jd,Jb,KR,Ja],[Jh,Jc,Jd,Jb,V0,Ja],[Jh,Jc,Jd,Jb,JX,Ja],[Jh,Jc,Jd,Jb,Ja,Jg],[Jh,Jc,KW,Jb,Jf,Ja],[Jh,Jc,Jo,Jb,Jf,Je,Ja],[Jh,Jc,Jo,Jb,Jf,Ja],[Jh,Jc,Jq,Jb,Jy,Jf,Ja],[QN,Jt,Jc,Jd,Jb,Je,Ja],[QN,Jl,Jc,Jd,Jb,Je,Ja],[QN,Ji,Jc,Jd,Jb,Je,Ja],[QN,Jc,Jd,Jb,Jr,Je,Ja],[0x0032003200320032,Jn,Jc,Jb,Jf,Je,Ja],[XI,Jc,Jo,Jb,Jf,Je,Ja],[JN,Jn,Jc,Jb,Jf,Je,Ja],[JN,J3,Jc,Jd,Jb,Jf,Je,Ja],[JN,Jc,Jd,Jb,KI,Ja],[JN,Jc,Jd,Jb,Ke,Jf,Je,Ja],[JN,Jc,Jo,Jb,Jf,Je,Ja],[Vk,Jn,Jc,Jb,Jf,Je,Ja],[Vk,Jc,Jd,Jb,Ke,Jf,Je,Ja],[JJ,Jn,Jc,Jb,Jf,Je,Ja],[JJ,Jl,JD,Jd,Jb,Jf,Je,Ja],[JJ,Ky,Jc,Jd,Jb,Jf,Je,Ja],[JJ,Q7,Jc,Jd,Jb,Je,Ja],[JJ,Jw,Ji,Jd,Jb,Jf,Je,Ja],[JJ,J3,Jc,Jd,Jb,Jf,Je,Ja],[JJ,J4,Jc,Jd,Jb,Jf,Je,Ja],[JJ,Jc,Vs,Jd,Jb,Jf,Je,Ja],[JJ,Jc,Jd,K6,Jb,Je,Ja],[JJ,Jc,Jd,Jb,Xz,Jf,Je,Ja],[JJ,Jc,Jd,Jb,Ke,Jf,Je,Ja],[JJ,Jc,Jo,Jb,Jf,Je,Ja],[Qh,Jt,Jc,Jd,Jb,Jf,Ja],[Qh,Jl,Jc,Jd,Jb,Jf,Ja],[Qh,Ji,Jc,Jd,Jb,Jf,Ja],[Qh,Jc,Jd,Jb,Jr,Jf,Ja],[Qh,Jc,Jd,Jb,Ja,Jg],[Kk,Jn,Jc,Jb,Jf,Je,Ja],[Kk,Ji,Jd,Jq,Jb,Jf,Je,Ja],[Kk,Jc,Jd,JG,Jb,Jf,Je,Ja],[Kk,Jc,Jo,Jb,Jf,Je,Ja],[XJ,Jc,Jd,Jb,Je,Ja],[XK,Jc,Jd,Jb,Jf,Ja],[XL,Jc,Jq,Jb,Jf,Je,Ja],[Vl,Jp,Jc,Jd,Je,Ja,Jg],[Vl,Ju,Jc,Jb,Jf,Je,Ja],[Vl,Ju,Jc,Jb,Je,Ja,Jg],[Vl,Jc,Jd,Jb,Je,Ja,Jg],[XM,Jc,Jd,Jb,Jr,Je,Ja],[XN,Jc,Jd,Jb,Jr,Jf,Ja],[Q2,Jp,Jc,Jd,Je,Ja,Jg],[Q2,JB,Jd,Jb,Je,Ja,Jg],[Q2,Jc,Jd,Jb,Je,Ja,Jg],[0x0a0a0a0a0a000a00,Jp,Jc,Jd,Je,Ja,Jg],[Jt,Kb,Jc,Jd,Jb,Je,Ja],[Jt,Kh,Jc,Jd,Jb,Jf,Ja],[Jt,Jp,Jc,Jd,Je,Ja,Jg],[Jt,JU,Jz,Jc,Jb,Jf,Je,Ja],[Jt,JU,Jc,Jd,Jb,Jf,Ja,Jm],[Jt,JU,Jc,Jd,Jb,Je,Ja,Jg],[Jt,J8,Jz,Jc,Jb,Jf,Je,Ja],[Jt,J8,Jc,Jd,Jb,Je,Ja,Jg],[Jt,Ju,Jc,Jd,Jb,Jf,Je,Ja],[Jt,Ju,Jc,Jd,Jb,Je,Ja,Jg],[Jt,Ju,Jc,Jb,Jf,Je,Ja],[Jt,Ju,Jc,Jb,Je,Ja,Jg],[Jt,Jl,Jd,JF,Jf,Je,Ja],[Jt,Jl,Jd,Jb,Jf,Je,Ja,Jg],[Jt,Jl,Jd,Jb,Jf,Ja,Jm],[Jt,Jl,Jd,Jb,Je,Ja,Jg],[Jt,JB,Jd,Jb,Jf,Je,Ja],[Jt,JB,Jd,Jb,Je,Ja,Jg],[Jt,Jc,J9,Jd,Jb,Je,Ja],[Jt,Jc,Ka,Jd,Jb,Jf,Ja],[Jt,Jc,Kv,Jb,Je,Ja,Jg],[Jt,Jc,Jd,Km,Jb,Jf,Ja],[Jt,Jc,Jd,JF,Jb,Je,Ja,Jg],[Jt,Jc,Jd,JK,Jb,Je,Ja,Jg],[Jt,Jc,Jd,Qq,Jf,Je,Ja],[Jt,Jc,Jd,Jk,Jb,Je,Ja,Jg],[Jt,Jc,Jd,Jk,Jf,Je,Ja],[Jt,Jc,Jd,Jk,Je,Ja,Jg],[Jt,Jc,Jd,Jb,Qt,Jf,Ja],[Jt,Jc,Jd,Jb,Jf,Je,Ja,Qu],[Jt,Jc,Jd,Jb,Jf,Je,Ja,VB],[Jt,Jc,Jd,Jb,Jf,Je,Ja,Kw],[Jt,Jc,Jd,Jb,Jf,Je,Ja,J5],[Jt,Jc,Jd,Jb,Kp,Je,Ja],[Jt,Jc,Jd,Jb,JX,Je,Ja],[Jt,Jc,Jd,Jb,Je,Q1,Ja],[Jt,Jc,Jd,Jb,Ja,Jg,Jm],[K0,Jc,Jd,Jk,Jb,Je,Ja,Jg],[K0,Jc,Jd,Jk,Jf,Je,Ja],[K0,Jc,Jd,Jk,Je,Ja,Jg],[VD,Kb,Jc,Jd,Jb,Je,Ja],[VD,Kh,Jc,Jd,Jb,Jf,Ja],[VD,Jc,Jd,Jb,JX,Je,Ja],[0x0a0a0a0afafafafa,Jc,Jd,Jb,Jf,Je,Ja],[QO,Jc,Jd,Jb,Jf,Je,Ja],[Q3,Jc,Jd,Jb,Jf,Je,Ja],[XP,Jc,Jd,Jb,Jf,Je,Ja],[Kl,Jz,Jc,Jq,Jb,Jf,Je,Ja],[Kl,Jc,Jd,Jq,Jb,Je,Ja,Jg],[Kl,Jc,Jd,Jv,Jf,Je,Ja],[Kl,Jc,Jd,Jb,Jf,Je,Ja,Jg],[Kl,Jc,Jd,Jb,Jf,Ja,Jm],[Kl,Jc,Jd,Jb,Je,Ja,Jg],[Kl,Jc,Jq,Jy,Jf,Je,Ja],[0x0e0e0e0eeeeeeeee,Jc,Jd,Jb,Jf,Je,Ja],[JP,Jl,Jc,Jd,Jb,Jf,Ja,Jm],[JP,Jl,Jc,Jd,Jb,Je,Ja,Jg],[JP,Ji,Jc,Jd,Jb,Jf,Ja,Jm],[JP,Ji,Jc,Jd,Jb,Je,Ja,Jg],[JP,Jc,Jd,Jv,JX,Je,Ja],[JP,Jc,Jd,Jk,Jb,Je,Ja],[JP,Jc,Jd,Jk,Je,Ja],[JP,Jc,Jo,Jb,Jf,Je,Ja],[Kb,Kh,Jc,Jd,Jb,Ja],[Kb,Jl,Jc,Jd,Jb,Je,Ja],[Kb,Ji,Jc,Jd,Jb,Je,Ja],[Kb,Jc,Jd,Jv,Jb,Je,JE],[Kb,Jc,Jd,Jb,J1,Je,Ja],[Kb,Jc,Jd,Jb,Jr,Je,Ja],[Kb,Jc,Jd,Jb,KZ,Je,Ja],[Kb,Jc,Jd,Jb,JX,Je,Ja],[Kb,Jc,Jd,Jb,Vh,Ja],[Kb,Jc,Jd,Jb,Ja,Jm],[VE,Jc,Jd,Jb,Jf,Ja],[Vm,Js,Jc,Jd,Jf,Je,Ja],[Vm,Jc,Jd,Jv,Jf,Je,Ja],[0x0f0a0f0affaaffaa,Jc,Jd,Jb,Jf,Je,Ja],[KD,Jl,Jc,Jd,Jb,Je,Ja,Jg],[KD,Ji,Jc,Jd,Jb,Je,Ja,Jg],[KD,Jc,Jo,Jb,Jf,Je,Ja],[Kh,Jl,Jc,Jd,Jb,Jf,Ja],[Kh,Ji,Jc,Jd,Jb,Jf,Ja],[Kh,Jc,Jd,Jv,Jb,Jf,JE],[Kh,Jc,Jd,Jb,J1,Jf,Ja],[Kh,Jc,Jd,Jb,Jr,Jf,Ja],[Kh,Jc,Jd,Jb,KZ,Jf,Ja],[Kh,Jc,Jd,Jb,JX,Ja],[Kh,Jc,Jd,Jb,Ja,Jg],[Jx,Jp,Jc,Jd,Je,Ja,Jg],[Jx,Ju,Jc,Jb,Jf,Je,Ja],[Jx,Ju,Jc,Jb,Je,Ja,Jg],[Jx,JB,Jd,Jb,Jf,Je,Ja],[Jx,JB,Jd,Jb,Je,Ja,Jg],[Jx,VL,Jc,Jd,Jb,Jf,Ja],[Jx,Ji,Jc,Jd,JK,Jf,Je,Ja],[Jx,Ji,Jc,Jd,Jb,Jf,Ja,Jm],[Jx,Ji,Jc,Jd,Jb,Je,Ja,Jg],[Jx,Ji,Jd,Jq,Jb,Jf,Je,Ja],[Jx,JA,Jc,Jd,Jb,Je,Ja,Jg],[Jx,JA,Jd,Jb,Jf,Je,Ja],[Jx,JA,Jd,Jb,Je,Ja,Jg],[Jx,Jc,Kv,Jb,Je,Ja,Jg],[Jx,Jc,Jd,Km,Jb,Jf,Ja],[Jx,Jc,Jd,JG,Jb,Jf,Je,Ja],[Jx,Jc,Jd,JG,Jf,Je,Ja],[Jx,Jc,Jd,JF,Jv,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 971) (nx := stop_x_6) (decHints stop_P 1517 [0xfa7f131dfeaf366f,0xafb9f231df58f018,0xf1352012801cd7f6,0x181809b3df20763d,0x012ac1d2020db050,0x21c2db31c531df32,0xb01281023091f21c,0x230202028e5f212d,0x130a11df18b3f2f0,0x2cf4d3dfdb101c02,0xdf8b0103029d8bdb,0x0210b11df1d6f931,0x0db1db1cd3df8b13,0x0df2021c21c2db13,0x2021c21c28b2308d,0xdf0304f02309d0df,0xf2011c28b31af4d3,0xdf12a5f011c13091,0x72f1b31df0302331,0x0cb03b5f05d3df10,0x921df121cb931df1,0x31df431df212af20,0xe0df20128b72f10c,0x8b0101017b023104,0x12faf313091f27c2,0xf31c312ac31246f3,0x8bb01c012ac3120b,0x8146470b10bf14df,0xa41dfbb8bb8bb8bb,0xdf1bbd41df1c8c1f,0xf341df441dfbb041,0x31df1c8541df641d,0x1df89ff31df1bb1d,0x1dfc9fb3f741df24,0xfb41df941dfb0f84,0xf10c11df12bd1fb4,0x2db0c641011ce31d,0xdf0c641417c71421,0x70f474101bb10f41,0x1e41dfdb9d49b4bb,0xc80bcc0b1eb12ceb,0x104df68f3df0bcc0,0x2c3beb89f60c60b1,0x68140a3f2c42c747,0x29c44ba0a4b7605b,0x405b37070325b020,0xf64674760b8024df,0xc42c422c42c4ebb3,0xb1219c34343499f2,0xbdb2c1152df2cdb8,0x0b205b8bc4f2cdb8,0x105b05b03b5b3b04,0xb040b2605b3713df,0x3b05b25b2b5b3105,0xf105b05b3105b303,0xf6470b1605b30d3d,0xf6bb0b0c0b61204d,0x18b21240c8dbbbd4,0x40651df0c8bb1417,0x9d428b551df47410,0x012551df01451df4,0x052df2cdc54f2c21,0xb2d0103bb89b0142,0x04df6819b1471bb0,0x12a8f01298f01410,0x2b1df21713710870,0x1df02ec1df020326,0xdf010310105b3195,0x1431010103101f92,0x8b15b0a51df201fb,0xab29c0b51df20121,0xdfcb202cb30d1df2,0x503df172cb262dc1,0xf1403dfcb101cb60,0x206e3df141cbc51d,0x326241cb21cb1013,0x1726262ac1df6202,0x20212400f3b2123b,0x626212ac1df62626,0xe61df3b3061df603,0x0136032d61df6030,0xdf6010102db60101,0xf626106161012c61,0x087f82f361df561d,0x8f62661df6106161,0xf47d03df482fa9fb,0x5f0b4961df0bb61d,0xf361df2742e03df5,0x0b1f03df3b74961d,0x2df013df5b2df282,0xfb8f256f861df6dc,0xf6464063b104a61d,0x2f861df61067b197,0x2032dbbb2120324d,0x0f0c262626262621,0x61df061df00f4070,0xb2961dfcb4d61dff,0x1df6cb7b47b24bfc,0x4063b6462a61df86,0x6cb60993dfd3f646,0x64e2f62761df66c0,0xdb4640205b321262,0xdf4014db64610102,0x13b24161df246b61,0x26db4bf261dfdd40,0x2626240624262126,0x6cb6262626262621,0x71df571df471df60,0xdfa7f6464063b642,0x71df66c06cb60a93,0x6453b14b9f271df3,0x3b41410b5413b10c,0x3c3b0c23b41460b1,0xfb7f3b4c8f3b013b,0x5cdb8a71df480400,0xccc7ecf3b464063b,0x4020301412d12d10,0x323b0274c71df247,0x62023b23b1dd3b20,0x1df212cc3df02032,0x81dfd71dfe71dff7,0x10c13b41740c40c0,0xcb2dfab62db2df86,0x0381df633df6ab42,0x20481df533df6ab2,0x04bb3df03405b404,0xbb4840c04db3df03,0xf7471304df4ff3df,0x4040c9f381df481d,0x0781df0c641410b1,0x1df20fcf3b74100b,0x1010b1413b141458,0x134041fb23b681df,0x81df03b5b45b5040,0x343431eb0881df29,0x20a81dfab61303b1,0xa81df0b70bbb70b8,0xb48bb141418bbb87,0x1df240b104e81dfb,0x41418bb81df204d8,0x0b2c81df49d428b1,0x059c0fb14139c041,0x363b1df2012d81df,0x101d02029c1df020,0xf010311d010105b3,0x05b3101d0101492d,0xff2df010311d0401,0x070aeb705b1d0101,0x33df62583df13b04,0x83df5bf201433df1,0xdf5bf2014333df66,0xdf2bb84243df7124,0x3df06cdd63df6783,0x05b371d1cd0103a6,0xcd036c63dfcd07cd,0x1d0cd01cd0773df3,0xd202893df02037b0,0x4b3df7071035b701,0xa3df17bb0b4ba3df,1194424249]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[Jx,Jc,Jd,JF,Kf,Je,Ja],[Jx,Jc,Jd,QF,Jf,Je,Ja],[Jx,Jc,Jd,QG,Jf,Je,Ja],[Jx,Jc,Jd,KN,Jb,Jf,Je,Ja],[Jx,Jc,Jd,Jk,Jb,Jf,Je,Ja],[Jx,Jc,Jd,Jk,Jb,Je,Ja,Jg],[Jx,Jc,Jd,Jk,Jf,Je,Ja],[Jx,Jc,Jd,Jk,Je,Ja,Jg],[Jx,Jc,Jd,Jb,Jf,Je,VB],[Jx,Jc,Jd,Jb,Jf,Je,Y1],[Jx,Jc,Jd,Jb,Jf,Je,Y2],[Jx,Jc,Jd,Jb,Jf,Kg,Jm],[Jx,Jc,Jd,Jb,Jf,JR,Jm],[Jx,Jc,Jd,Jb,Je,Kg,Jg],[Jx,Jc,Jd,Jb,Jg,Jm],[Jx,Jc,KW,Jb,Jf,Je,Ja],[Jx,Jc,Jo,Jb,Jf,Je,Ja],[Jx,Jc,Vw,Jb,Jf,Je,Ja],[Q4,Jc,Jd,Jb,Jf,Ja,Jm],[Q4,Jc,Jd,Jb,Je,Ja,Jg],[Qx,Ji,Jc,Jd,Jf,Je,Ja],[Qx,Jc,Jd,Jb,Jf,Ja,Jm],[Qx,Jc,Jd,Jb,Je,Ja,Jg],[0x0f0f0f0f0e0e0e0e,Jc,Jd,Jf,Je,Ja],[Jp,JC,Jc,Jd,Jb,Je,Ja,Jg],[Jp,JC,Jc,Jd,Jf,Je,Ja],[Jp,JC,Jc,Jd,Je,Ja,Jg],[Jp,Js,Jc,Jd,Jf,Je,Ja],[Jp,Js,Jc,Jd,Je,Ja,Jg],[Jp,Jl,Jc,Jd,Jb,Je,Ja,Jg],[Jp,Jl,Jc,Jd,Jf,Je,Ja],[Jp,Jl,Jc,Jd,Je,Ja,Jg],[Jp,Jw,Jc,Jd,Jf,Je,Ja],[Jp,Jw,Jc,Jd,Je,Ja,Jg],[Jp,Ji,Jc,Jd,Jb,Je,Ja,Jg],[Jp,Ji,Jc,Jd,Jf,Je,Ja],[Jp,Ji,Jc,Jd,Je,Ja,Jg],[Jp,KE,Jc,Jd,Jb,Je,Ja,Jg],[Jp,KE,Jc,Jd,Jf,Je,Ja],[Jp,KE,Jc,Jd,Je,Ja,Jg],[Jp,JD,Jc,Jd,Jf,Je,Ja],[Jp,JD,Jc,Jd,Je,Ja,Jg],[Jp,Jc,KA,Jd,Jb,Je,Ja,Jg],[Jp,Jc,KA,Jd,Jf,Je,Ja],[Jp,Jc,KA,Jd,Je,Ja,Jg],[Jp,Jc,Jd,Vu,Jf,Je,Ja],[Jp,Jc,Jd,Vu,Je,Ja,Jg],[Jp,Jc,Jd,Jq,Jb,Jf,Je,Ja],[Jp,Jc,Jd,Jq,Jb,Je,Ja,Jg],[Jp,Jc,Jd,Jq,Jf,Je,Ja],[Jp,Jc,Jd,Jq,Je,Ja,Jg],[Jp,Jc,Jd,JF,Je,Ja],[Jp,Jc,Jd,JM,Jb,Ja,Jg],[Jp,Jc,Jd,JM,Jf,Ja],[Jp,Jc,Jd,JM,Ja,Jg],[Jp,Jc,Jd,Jv,Jf,Je,Ja],[Jp,Jc,Jd,Jv,Je,Ja,Jg],[Jp,Jc,Jd,Jk,Jb,Je,Ja],[Jp,Jc,Jd,Jk,Je,Ja],[Jp,Jc,Jd,Jr,Je,Ja,Jg],[Jp,Jc,Jd,Jy,Je,Ja,Jg],[0x0f0f0f0faaaaaaaa,Jc,Jd,Jb,Jf,Je,Ja],[Kx,Jc,Jd,Jv,Jb,Jf,Je],[Kx,Jc,Jd,Jb,Jf,Je],[Kx,Jc,Jd,Jb,Jf,Je,Ja],[Kx,Jc,Jd,Jf,Je,Ja],[K1,Jc,Jd,Jb,Jf,Je,Ja],[K1,Jc,Jd,Jb,Je,Ja],[K1,Jc,Jd,Jb,Je,Ja,Jg],[V9,Jc,Jd,Jb,Jf,Ja],[VF,Ji,Jc,Jd,Jb,Jf,Je,Ja],[VF,Jc,Jd,Jb,Je,Jg],[0x0f5f0f5f00000000,Jc,Jd,QG,Jb,Jf,Je,Ja],[0x0faf0faf00aa00aa,Jc,Jd,Jb,Jf,Je,Ja],[XR,Jc,Jd,Jb,Je,Ja],[Xb,Ji,Jc,Jd,Jb,Jf,Je,Ja],[Xb,Jc,Jd,Jb,Jf,Jm],[Kr,Jz,Jc,Jb,Jf,Je,Ja],[Kr,Yf,Jd,Jb,Jf,Je,Ja],[Kr,Jc,Jd,Jb,Jf,Je,Ja,JE],[Kr,Jc,Jd,Jb,Jf,Je,Ja,Jg],[Kr,Jc,Jd,Jb,Jf,Ja,Jm],[Kr,Jc,Jd,Jb,Je,Ja,Jg],[Kr,Jc,Jo,Jb,Jf,Je,Ja],[Kr,Jc,Jb,Jy,Jf,Je,Ja],[0x1010101030303030,Jc,Jd,Jb,Jf,Je,Ja],[XS,Jc,Jd,Jb,Jf,Je,Ja],[XT,Ji,Jd,Jb,Jf,Je,Ja],[XU,JO,Jc,Jb,Jf,Je,Ja],[Qy,Ju,Jc,Jb,Jf,Je,Ja],[Qy,Ju,Jc,Jb,Je,Ja,Jg],[Qy,JB,Jd,Jb,Je,Ja,Jg],[Qy,Jc,Jd,Jb,Je,Ja,Jg],[0x1300130013001300,Jc,Jo,Jb,Jf,Je,Ja],[0x1313000013130000,Jc,Jo,Jb,Jf,Je,Ja],[VG,Jc,Jo,Jb,Jf,Je,Ja],[0x1f1f1f1f00000000,Jc,Jd,JG,Jb,Jf,Je,Ja],[XW,KB,Jd,Jb,Jf,Je,Ja],[0x2020202030303030,Jc,Jd,Jb,Jf,Je,Ja],[0x20202020f0f0f0f0,Jc,Jd,Jb,Jf,Je,Ja],[0x2222222220202020,JO,Jc,Jb,Jf,Je,Ja],[XX,Ju,Jc,Jb,Jf,Je,Ja],[XX,Ju,Jc,Jb,Je,Ja,Jg],[JC,Js,Jl,Jb,Jf,Je,Ja],[JC,Js,Jc,Jb,Jf,Je,Ja,Jg],[JC,Js,Jc,Jb,Jf,Ja,Jm],[JC,Js,Jc,Jb,Je,Ja,Jg],[JC,Js,Jc,Jf,Je,Ja,JE],[JC,Js,KB,Jb,Jf,Je,Ja],[JC,Js,Jb,Jf,Je,Ja,Kg],[JC,X1,Jc,Jb,Jf,Je,Ja],[JC,JO,Jc,Jb,Jf,Je,Ja],[JC,Ju,Jc,Jb,Jf,Je,Ja],[JC,Ju,Jc,Jb,Je,Ja,Jg],[JC,Jl,Jd,Jb,Jf,Je,Ja,Jg],[JC,Jl,Jd,Jb,Jf,Ja,Jm],[JC,Jl,Jd,Jb,Je,Ja,Jg],[JC,Vn,Jd,Jb,Jf,Je,Ja],[JC,JS,Jd,Jb,Jf,Je,Ja],[JC,JB,Jd,Jb,Jf,Je,Ja],[JC,JB,Jd,Jb,Je,Ja,Jg],[JC,Jc,Jd,Jk,Jb,Jf,Je,Ja],[JC,Jc,Jd,Jk,Jb,Je,Ja,Jg],[JC,Jc,Jd,Jk,Jf,Je,Ja],[JC,Jc,Jd,Jk,Je,Ja,Jg],[JC,Jc,Jd,Jb,Kf,Je,Ja],[JC,Jc,Jd,Jb,JX,Je,Ja],[JC,Jc,Jd,Jb,Ja,Jg,Jm],[JC,Jc,KX,Jb,Jf,Je,Ja],[JC,QC,Jd,Jb,Jf,Je,Ja],[JC,Kz,Jd,Jb,Jf,Je,Ja],[JC,Jd,KN,Jb,Jf,Je,Ja],[JC,Jd,Jb,J1,Jf,Je,Ja],[0x2222222232323232,Jc,Jd,Jb,Jf,Je,Ja],[0x22222222f2f2f2f2,Jc,Jd,Jb,Jf,Je,Ja],[0x2232223222322232,Jc,Jd,Jb,Jf,Je,Ja],[0x22f222f222f222f2,Jc,Jd,Jb,Jf,Je,Ja],[0x2323232322222222,Jc,Jd,Jb,Jf,Je,Ja],[0x2f2f2f2f22222222,Jc,Jd,Jb,Jf,Je,Ja],[0x3010301030103010,Jc,Jd,Jb,Jf,Je,Ja],[0x3020302030203020,Jc,Jd,Jb,Jf,Je,Ja],[Xc,Jc,Jd,Jb,Jf,Je,Qv],[XZ,Jc,Jd,Jb,Jf,Je,Ja],[XZ,Jc,KW,Jb,Jf,Je,Ja],[0x3030303020202020,Jc,Jd,Jb,Jf,Je,Ja],[Ks,Ju,Jc,Jb,Jf,Je,Ja],[Ks,Ju,Jc,Jb,Je,Ja,Jg],[Ks,Jc,Jd,Jk,Jb,Je,Ja,Jg],[Ks,Jc,Jd,Jk,Jf,Je,Ja],[Ks,Jc,Jd,Jk,Je,Ja,Jg],[Ks,Jc,Jd,Jb,Jf,Je,Ja],[Ks,Jc,Jd,Jb,Je,Ja,Jg],[Js,Jn,Jc,Jb,Jf,Je,Ja],[Js,Xe,Jc,Jb,Jf,Je,Ja],[Js,Jz,Ji,Jc,Jb,Jf,Je,Ja],[Js,Jz,Jc,J9,Jb,Je,Ja],[Js,Jz,Jc,Ka,Jb,Jf,Ja],[Js,Jz,Jc,J0,Jb,Jf,Je],[Js,Jz,Jc,Jb,Jf,Je,Qv],[Js,Jz,Jc,Jb,Jf,QL,Ja],[Js,Jz,Jc,Jb,Jf,Ja,Jm]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 971) (nx := stop_x_6) (decHints stop_P 1446 [0x3736026c03eb766f,0x05b36bf0b05b3734,0x41d206c014030b42,0xd92f0403405b3646,0xdf06c036883df6c1,0x92f01d206c06ccb3,0x0704037036071034,0x1030b013b103b037,0x6bf01410607b03b0,0x1d125bf11d51d501,0x04df717105b371d2,0x1af3dfbb187f3dfa,0xf18414df714df717,0x0103b17614df514d,0x7b7191df17010612,0x17b10407b07b07b0,0xdf6207b1df260316,0x0607e8f791df0891,0x91dfb91df6d91df2,0x69b1df2606e8f03a,0x60270591df260eb0,0xf6b1df0eb0691df2,0xf26bb2dfab26791d,0x02ab591df7072a1d,0x6d9fab7ab23a1df7,0x2a1df1a1dfab6262,0x202ab691df8b1df2,0xfab2891df4a1dfab,0x2032620205b327e9,0x33df62ab061b1df0,0xf77bf20ab01d1df2,0x1df20632d1dfeb1d,0xf626abf9f67626ba,0xd1dffb1df7bf9a1d,0xa1df67a1df260633,0xf453df62170af62c,0x7ea1df20ab604d1d,0xdf20635d1df0c1df,0x626ab75f67626fa1,0xf1c1dfea1dfda1df,0xf67a1df260636d1d,0x6205b37e3f620b1d,0xab62026a1df62032,0xf75b1dfab62b83df,0x02ab373c1df28d1d,0xfab6262c7fab7ab2,0xf9d1df25b1df4b1d,0x91df4c1df3abb91d,0xeb74d0dfab202abc,0x91df020eb3c1df70,0xdf0eb02024c1df6a,0xba1df030c17816b1,0x591dfab1df73a1df,0xf03ea3df12109b10,0xdf7d1df4a1dfca1d,0xdf2c1df691df2bb1,0xdf3c1df7fa1df8d1,0x9d1df060605b3cb1,0x4c1df2951df0b1df,0x06062c1df03db1df,0x3453dfb83df20a1b,0x1df29a1df7b3df02,0xb5c1df028c1df01a,0x03da1df4b1df20a1,0x3fc1df8b3df5c1df,0x24205b326bc1df20,0xf32032cc1df6013f,0x7bf27b3dfa213fd8,0x1df5b1df2302a1df,0x2028b3df5c1dfaea,0x1df8a1dfe8f2c1df,0x202a0a1df271df6c,0xa202a3e91df7c1df,0x2cb2abcb2cb62d7f,0xc1dfcb2cbf91df20,0xdf267d1df020272d,0x104ec1df020205a1,0xf0b581dfdd1dffb4,0x3030247b81dfbd1d,0x061601b31b3b4740,0x1df0204021ad1df2,0x1df85fcd1df29fed,0x0170303030702167,0x503021371503d8f7,0x011e1df071070616,0x5fd1df2e1df0e1df,0xd8f024e1df03e1df,0x021303b150300b3b,0xdf20176464610503,0xc3430127e1df07e1,0x4a4b7311d545c0b9,0x95fa1b32023b4b20,0xb00b201bb6464610,0x223df1710cc10103,0x50310b18c4b3df14,0x1df417b8c5b3df01,0x10b17b3b1030b259,0x6b3df0151010302d,0xdfae1df17b9e1df1,0x7b10bfb524df4691,0xb4210b41fb8c0b14,0xdf2124220f20b23f,0xdf10ee1df1070472,0xf10605b3192df592,0x292df692df10fe1d,0x1df0106392df0103,0x3df2df003df1010f,0x102f1df1ef2df010,0xf10103fa3df21010,0x5f3dfbb18410108b,0x10b71610b610b141,0x181be3df41b04df6,0x9f1df44f1de3dfbb,0xca3df1044f7af1df,0xdf223df10b1bb0b4,0xbfb40f10b41eb524,0xf792df1070712450,0x60c82df105b3a82d,0x103b82df892df161,0x01601e82df6d82df,0x1112df2c14171791,0x740170402df412df,0x4f12b103b23b1dc1,0xf10512df212df125,0x2df180f3180f502d,0x1312df014791df10,0x137273403b143410,0x0882df992df10707,0xa92df10160c82df1,0x2df6d82df10982df,0xb7105c15c01601e8,0x7b810b00b2170b10,0x602df7b67b6c2df1,0xb7891df302df17b1,0xb17b107077bfb61f,0xdf7b07b17b106163,0x7b17b10101616bf2,0xb17b10140b0c3df6,0x3df01a3df1c3df67,0x2df010302df6164a,0x400b6eb3df4e8f10,0xdffb3df60603400b,0xf6065a3df6c600a3,0x77be8f002df0202d,0x130b430b2175b716,0x101016065607b216,0xb45b17b173711b70,0x4140407b417b6717,0xfb40202fb1027b5b,0x377b7373eb16eb32,0xf134314347b3717b,0xb31040101010e93d,0xf1031010582df105,0xf03101782df0682d,0x91dfc02df012b93d,0x34c93df6c405b34e,0x02df8e1dfe83df60,0x2dfd93df902df03b,0x02df002dff93dfa0,0x0310105b34e91dfb,0x4213beb8c0101251,0x1071027d732141b1,0x107b0db020107020,0xb1021010210104d0,258932994]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[Js,Jz,Jc,Jb,Kp,Je,Ja],[Js,Jz,Jc,Jb,Je,Ja,Jg],[Js,X3,Jc,Jb,Jf,Je,Ja],[Js,JO,Jc,Jb,Jf,Je,Ja],[Js,Ju,Jc,Jb,Jf,Je,Ja],[Js,Ju,Jc,Jb,Je,Ja,Jg],[Js,Ky,Jc,Jd,Jf,Je,Ja],[Js,JS,Jd,Jb,Jf,Je,Ja],[Js,JB,Jd,Jb,Jf,Je,Ja],[Js,JB,Jd,Jb,Je,Ja,Jg],[Js,Ji,Jc,Jd,Jb,Je,Ja,Jg],[Js,Ji,Jc,Jd,Jf,Je,Ja,JE],[Js,J4,Jc,Jd,Jf,Je,Ja],[Js,KF,Jd,Jb,Jf,Je,Ja],[Js,JA,Jc,Jd,Jb,Je,Ja,Jg],[Js,JA,Jd,Jb,Jf,Je,Ja],[Js,JA,Jd,Jb,Je,Ja,Jg],[Js,Jc,Jd,J0,Jb,Je,Jg],[Js,Jc,Jd,QF,Jf,Je,Ja],[Js,Jc,Jd,QG,Jf,Je,Ja],[Js,Jc,Jd,Jk,Jb,Je,Ja,Jg],[Js,Jc,Jd,Jk,Jf,Je,Ja],[Js,Jc,Jd,Jk,Je,Ja,Jg],[Js,Jc,Jd,Jb,Kf,Je,Ja],[Js,Jc,Jd,Jb,0xff30ff30ff00ff00,Je,Ja],[Js,Jc,Jd,Jb,KR,Je,Ja],[Js,Jc,Jd,Jb,V0,Je,Ja],[Js,Jc,Jd,Jb,0xffcfffcfff00ff00,Je,Ja],[Js,Jc,Jd,Jb,JX,Je,Ja],[Js,Jc,Jd,Jb,Je,Qv,Jg],[Js,Jc,Jd,Jb,Ja,Jg,Jm],[Js,Jc,Jd,Vz,Jf,Je,Ja],[Js,Jc,Jd,JW,Jf,Je,Ja],[Js,Jc,Jd,KO,Jf,Je,Ja],[Js,Jc,KW,Jb,Jf,Je,Ja],[Js,Jc,Xo,Jb,Jf,Je,Ja],[Js,Jc,Xp,Jb,Jf,Je,Ja],[Js,Jc,K5,Jb,Jf,Je,Ja],[Js,Jc,Kd,Jb,Jf,Je,Ja],[Js,Jc,KM,Jb,Jf,Je,Ja],[Js,Jc,Jo,Jb,Jf,Je,Ja],[Js,Jc,Jb,VZ,Jf,Je,Ja],[Js,Jc,Jb,KZ,Jf,Je,Ja],[Js,Jc,Jb,Jy,Jf,Je,Ja,Jg],[Js,Jc,Jb,Jy,Jf,Ja,Jm],[Js,Jc,Jb,Jy,Je,Ja,Jg],[0x3030303032323232,Jc,Jd,Jb,Jf,Je,Ja],[0x30303030babababa,Jc,Jd,Jb,Jf,Je,Ja],[0x3032303230323032,Jc,Jd,Jb,Jf,Je,Ja],[0x30ba30ba30ba30ba,Jc,Jd,Jb,Jf,Je,Ja],[0x3131313130303030,Jc,Jd,Jb,Jf,Je,Ja],[0x3200320032003200,Jn,Jc,Jb,Jf,Je,Ja],[0x3232000032320000,Jn,Jc,Jb,Jf,Je,Ja],[0x3232323200000000,Jn,Jc,Jb,Jf,Je,Ja],[0x3232323222222222,Jc,Jd,Jb,Jf,Je,Ja],[Qi,Jc,Jd,Jb,Jf,Je,Ja],[Qi,Jc,Jb,Jf,Je,Ja],[Jn,JU,Jc,Jb,Jf,Je,Ja],[Jn,J8,Jc,Jb,Jf,Je,Ja],[Jn,Jz,Jc,Jb,Jf,Je,Ja],[Jn,Jl,Jd,Jb,Jf,Je,Ja],[Jn,Jl,Jb,Jf,Je,Ja],[Jn,Ji,Jd,Jb,Jf,Je,Ja],[Jn,Ji,Jb,Jf,Je,Ja],[Jn,Jc,Jd,Jb,Jf,Je,Ja,Jg],[Jn,Jc,Jd,Jb,Jf,Ja,Jm],[Jn,Jc,Jd,Jb,Je,Ja,Jg],[Jn,Jc,0xcd00cd00cd00cd00,Jb,Jf,Je,Ja],[Jn,Jc,0xcdcd0000cdcd0000,Jb,Jf,Je,Ja],[Jn,Jc,Vb,Jb,Jf,Je,Ja],[Jn,Jc,JF,Jb,Jf,Je,Ja],[Jn,Jc,JK,Jb,Jf,Je,Ja],[Jn,Jc,Jv,Jb,Jf,Je,Ja],[Jn,Jc,Jb,Qr,Jf,Je,Ja],[Jn,Jc,Jb,QI,Jf,Je,Ja],[Jn,Jc,Jb,Ke,Jf,Je,Ja],[Jn,Jc,Jb,Jr,Jf,Je,Ja,Jg],[Jn,Jc,Jb,Jr,Jf,Ja,Jm],[Jn,Jc,Jb,Jr,Je,Ja,Jg],[Jn,Jc,Jb,KP,Jf,Je,Ja],[Jn,Jc,Jb,KQ,Jf,Je,Ja],[Jn,Jc,Jb,Jf,0xff32ff32ff32ff32,Je,Ja],[Jn,Jc,Jb,Jf,Kq,Je,Ja],[Jn,Jc,Jb,Jf,K9,Je,Ja],[Jn,Jc,Jb,Jf,Je,Ja],[Jn,Jc,Jb,Jf,Je,Ja,V4],[Jn,Jc,Jb,Jf,Je,Ja,JR],[Jn,Jc,Jb,Jf,Je,Ja,Jg],[Jn,Jc,Jb,Jf,Ja,Jm],[Jn,Jc,Jb,Je,Ja,Jg],[JU,Jz,Ji,Jc,Jb,Jf,Je,Ja],[JU,Ji,Jc,Jd,Jb,Jf,Ja,Jm],[JU,Ji,Jc,Jd,Jb,Je,Ja,Jg],[JU,Jc,Jo,Jb,Jf,Je,Ja],[Xd,Jc,Jd,Jb,Jf,Ja],[J8,Jz,Ji,Jc,Jb,Jf,Je,Ja],[J8,Jw,Ji,Jd,Jb,Jf,Je,Ja],[J8,Ji,Jc,Jd,Jb,Je,Ja,Jg],[J8,Jc,Jo,Jb,Jf,Je,Ja],[Jz,Jl,Jq,Jb,Jf,Je,Ja],[Jz,Qk,Jc,Jb,Jf,Je,Ja],[Jz,Ji,Jc,J9,Jd,Jb,Je,Ja],[Jz,Ji,Jc,Ka,Jd,Jb,Jf,Ja],[Jz,Ji,Jc,Jd,Jb,Jf,QL,Ja],[Jz,Ji,Jc,Jd,Jb,Jf,Ja,Jm],[Jz,Ji,Jc,Jd,Jb,Kp,Je,Ja],[Jz,Ji,Jc,Jd,Jb,Je,Ja,Jg],[Jz,Ji,Jc,Jb,Jf,Je,Ja,JR],[Jz,Ji,Jq,Jb,Jf,Je,Ja],[Jz,Jc,KB,Jb,Jf,Je,Ja],[Jz,Jc,J9,Jq,Jb,Je,Ja],[Jz,Jc,Ka,Jq,Jb,Jf,Ja],[Jz,Jc,Km,Jb,Jf,Ja],[Jz,Jc,Qo,Jb,Jf,Je,Ja],[Jz,Jc,JG,Jq,Jb,Jf,Je,Ja],[Jz,Jc,JG,Jb,Jf,Je,Ja],[Jz,Jc,Jo,Jb,Jf,Je,Ja],[Jz,Jc,Vx,Jq,Jb,Jf,Je],[Jz,Jc,Jq,Jb,Jf,QL,Ja],[Jz,Jc,Jq,Jb,Jf,Ja,Jm],[Jz,Jc,Jq,Jb,Kp,Je,Ja],[Jz,Jc,Jq,Jb,Je,Ja,Jg],[Jz,Jc,Qq,Jb,Jf,Je,Ja],[X2,Jl,Jc,Jb,Jf,Je,Ja],[X2,Jc,Jb,Jf,Je,Ja],[0x3333333311001100,Jc,Jb,Jf,Je,Ja],[0x3333333311110000,Jc,Jb,Jf,Je,Ja],[Xf,Jc,Jb,Jf,Je,Ja],[Xg,Jc,Jb,Jf,Je,Ja],[JO,Jl,Jc,Jb,Jf,Je,Ja],[JO,Jw,Jc,Jb,Jf,Je,Ja],[JO,JS,Jc,Jb,Jf,Je,Ja],[JO,JS,Jb,Jf,Je,Ja],[JO,Ji,Jc,Jd,Jb,Jf,Je,Ja],[JO,Ji,Jc,Jb,Jf,Je,Ja],[JO,JD,Jc,Jb,Jf,Je,Ja],[JO,KF,Jc,Jb,Jf,Je,Ja],[JO,KF,Jb,Jf,Je,Ja],[JO,Jc,Jq,Jb,Jf,Je,Ja],[JO,Jc,Jv,Jb,Jf,Je,Ja],[JO,Jc,Jb,Jf,Je,Ja],[JO,Jc,Jb,Jf,Ja,Jm],[JO,Jc,Jb,Je,Ja,Jg],[0x3333333332323232,Jc,Jb,Jf,Je,Ja],[Ju,Jl,Jc,Jb,Jf,Je,Ja],[Ju,Jl,Jc,Jb,Je,Ja,Jg],[Ju,Jw,Jc,Jb,Jf,Je,Ja],[Ju,Jw,Jc,Jb,Je,Ja,Jg],[Ju,Ji,Jc,Jd,Jb,Jf,Je,Ja],[Ju,Ji,Jc,Jd,Jb,Je,Ja,Jg],[Ju,Ji,Jc,Jb,Jf,Je,Ja],[Ju,Ji,Jc,Jb,Je,Ja,Jg],[Ju,JD,Jc,Jb,Jf,Je,Ja],[Ju,JD,Jc,Jb,Je,Ja,Jg],[Ju,Jc,Qn,Jb,Jf,Ja],[Ju,Jc,Qn,Jb,Ja,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 971) (nx := stop_x_6) (decHints stop_P 1450 [0xb10210102101066f,0x031071010218b404,0x682df10102582df1,0x1fb18021782df010,0x0af2df1010404040,0x3df933df212d0101,0x0b1717b280f10103,0x210eb8c078c1fb10,0x3df09e1dff63df61,0x08c078c180f03196,0xf09bff8fe63df607,0x010380f273dfe02d,0xe02df120103019bf,0x43434342012df412,0x0342abf012b93df3,0x83df6034c93df6c4,0xf012df0abfae1dff,0x102dff93df02d93d,0x45434313102612df,0x43131318c3134343,0x0101010510134543,0x1b13434010101051,0x40101410211b1421,0x8c01417d43137040,0xf112df15c11b18c1,0x524df14247b5212d,0xd1fb1b1014210b40,0x70b240172101fb13,0x121012b10b1014c1,0x07b4812dfabf29bf,0x434341735c310101,0xdf8b1dc42c213beb,0x2c442df552df1342,0x1db12c1eb2cdb141,0x1042df41652df2c2,0x12127b142df8b1dc,0xb17b40b7b305c212,0x1eb1450dfeb1030e,0x0df71b8c1b2450df,0xff12dfd12df7db45,0xfdbe12df450df107,0xf8b1dc41eb318d0d,0xb2cdb1313141f32d,0x2df2c2107b010b1e,0xf8b1dc1b32df4175,0xeb7b0beb17b2c32d,0xf48b0b41b98c20b1,0x8bcbf0b1e4fdbfbb,0xb150df0b21b0bf3f,0xeb150df8c2fb20be,0xf332df1b8c920bdb,0x2df4db0b450f432d,0x2df0b217f732df53,0xc20150302e7fdb63,0xbd32df12c212c7b8,0x1dc12c21dc23081e,0x7b015eb02309b1dc,0xf12c212c21832df2,0x8b28b2c42eb2e32d,0x7beb2dceb8c8b97b,0xbad11b28c197b1eb,0x8b1dca12df852dfe,0xeb242df2eb1b12df,0xb41252df3b332df4,0x12f7f3b4542df3b1,0x1b1352df8b432df4,0x52df428b3b642df4,0x1c81df3bdc681df9,0x452df48b2c4eb23b,0x2fb42df4c42df8b1,0xb8b3b142c43b2dcf,0x28b3b39fd42df8b3,0xa51df41a52df2c29,0xf2101b51df9d1dc1,0x2df12cc42df747bb,0x42dfcbf3b0142ce4,0x127b1018b13b12cb,0xdf842df2932dfdbf,0x5c12cf42df12cd42,0xf418b2c42c42c8b4,0xb12c451df8b1dce0,0x211b2ad297b8c7be,0x12c1eb2ceb0eb22c,0x1df14b52df12c212,0x8c1dceb7b91fdce4,0xce0f454f2c12c1b9,0x52df1eb7b291fdc2,0xc12c12121251212d,0xf2c2222df2c1eb22,0xc80fbbf532df4e3d,0x2df92c12c8c2c712,0x2c2942df2c422c54,0xa5f90f23f2c12c1b,0x32df3bdc22c127b4,0x2c3b12cd50dfcbf6,0x3f27fe52df2c13b2,0x2df22c127b91fdc3,0x22c322df1242dfd5,0xf12732df80f5e3df,0xa32df80f12c80fdb,0x22c642df232df12c,0x1df22ca42df742df,0xf2afb5fe52df2cf9,0x162df03690fe0f23,0xf603101f23df6031,0xfbb18430c101e23d,0xdf1062df01413e3d,0xb310130310360f51,0x5bcc17101310b610,0x923df64710102021,0x2010262df21823df,0x2df21823dfc23df6,0x21bb923df6201036,0xba23df62010462df,0x642010a2febf101b,0x2010662df21c23df,0x10fbf1010cd23df6,0xdf720f020f07b204,0x2df462df262df662,0xf4ffbf0c5b120b36,0x0701027d273afebf,0x01862df01262df07,0x1362df010e50df01,0x162df07b01962df0,0x1010211b10061df1,0xf8e3df00c120f10c,0x862dfc62df717144,0xf1010b962dfa62df,0x04afb62df05fd62d,0x3df41c04df610b71,0x01cc793dfbb18169,0xf01010c10c5b10c1,0x10101a62df01462d,0xdd01b62df01ebf2b,0x62df14b10143f010,0x4b1010101c62df06,0x7b0101d62df01fbf,0x1616070171030710,0xf0161df1f62df080,0x030710261df1072d,0xb01b10205b3211b1,0x2df0104610101b01,0x1dfbf1df71070737,0xf7272df2720103ee,0x70205b3205af172d,0x2df10101b01b01b0,0x05b31012472df037,0xf012172df01b0701,0xb1ab6101b012272d,0x1ab61ab361df1ab4,0x1abb8f1482dfab10,0x5b3182dfb92df1ab,0xc92df1210772df10,0xdf382df0103282df,0x0bb6461010101872,0xbf61012d6d72df01,0xd6e72df101b23df8,0xe1dfcf1df6106012,0x2df1061b72df62df,0x6014fb2f772df6f7,0x2df0f1dfdf1df610,0x6a72df1606162dc7,0xb2fc5f872df082df,0x105b3572dfd92df1,0x3672dfe92df61616,0x1b72df01972df610,0x61df1c72df0561df,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[Ju,Jc,Jq,Jb,Jf,Je,Ja],[Ju,Jc,Jq,Jb,Je,Ja,Jg],[Ju,Jc,Jv,Jb,Jf,Je,Ja],[Ju,Jc,Jv,Jb,Je,Ja,Jg],[Ju,Jc,Jb,Jr,Jf,Je,Ja],[Ju,Jc,Jb,Jr,Je,Ja,Jg],[Ju,Jc,Jb,Jy,Jf,Je,Ja],[Ju,Jc,Jb,Jy,Je,Ja,Jg],[0x50005000ff00ff00,Jl,Jc,Jd,Jb,Je,Ja],[0x50500000ffff0000,Jl,Jc,Jd,Jb,Jf,Ja],[JL,JB,Jd,Jb,Je,Ja,Jg],[JL,Jc,Jd,Jk,Jb,Je,Ja,Jg],[JL,Jc,Jd,Jk,Jf,Je,Ja],[JL,Jc,Jd,Jk,Je,Ja,Jg],[JL,Jc,Jd,Jb,Je,Ja,Jg],[Jl,X7,Jc,Jd,Jb,Jf,Ja],[Jl,Jw,Jd,Jb,Jf,Je,Ja,Jg],[Jl,Jw,Jd,Jb,Jf,Ja,Jm],[Jl,Jw,Jd,Jb,Je,Ja,Jg],[Jl,JB,Jd,Jb,Je,Ja,Jg],[Jl,JZ,Jd,Jb,Jf,Je,Ja],[Jl,0x7272727272727272,Jd,Jb,Jf,Je,Ja],[Jl,JD,Jd,JK,Jb,Jf,Je,Ja],[Jl,JD,Jd,Jb,Jf,Je,Ja,Jg],[Jl,JD,Jd,Jb,Jf,Ja,Jm],[Jl,JD,Jd,Jb,Je,Ja,Jg],[Jl,JA,Jd,Jb,Je,Ja,Jg],[Jl,Jc,VO,Jd,Jb,Jf,Ja,Jm],[Jl,Jc,VO,Jd,Jb,Je,Ja,Jg],[Jl,Jc,Yn,Jd,Jb,Je,Ja,Jg],[Jl,Jc,JI,Jd,Jb,Je,Ja,Jg],[Jl,Jc,J9,Jd,Jb,Je,Ja],[Jl,Jc,Ka,Jd,Jb,Jf,Ja],[Jl,Jc,Kv,Jb,Je,Ja,Jg],[Jl,Jc,Jd,Km,Jb,Jf,Ja],[Jl,Jc,Jd,JF,Jb,Je,Ja,Jg],[Jl,Jc,Jd,Kn,Jb,Je,Ja],[Jl,Jc,Jd,JK,Jb,Je,Ja,Jg],[Jl,Jc,Jd,Ko,Jb,Jf,Ja],[Jl,Jc,Jd,Jk,Jb,Je,Ja,Jg],[Jl,Jc,Jd,Jk,Jf,Je,Ja],[Jl,Jc,Jd,Jk,Je,Ja,Jg],[Jl,Jc,Jd,Jb,KI,Jf,Ja],[Jl,Jc,Jd,Jb,Qt,Jf,Ja],[Jl,Jc,Jd,Jb,Jf,Je,Ja,Qu],[Jl,Jc,Jd,Jb,Jf,Je,Ja,V3],[Jl,Jc,Jd,Jb,Jf,Je,Ja,0xffffffffaf00af00],[Jl,Jc,Jd,Jb,Jf,Je,Ja,Kw],[Jl,Jc,Jd,Jb,Jf,Je,Ja,J5],[Jl,Jc,Jd,Jb,Jf,Ja,JE,Jm],[Jl,Jc,Jd,Jb,Kf,Je,Ja],[Jl,Jc,Jd,Jb,Kp,Je,Ja],[Jl,Jc,Jd,Jb,0xffafffafff00ff00,Je,Ja],[Jl,Jc,Jd,Jb,JX,Je,Ja],[Jl,Jc,Jd,Jb,Je,Q1,Ja],[Jl,Jc,Jd,Jb,Je,Ja,JE,Jg],[Jl,Jc,Jd,Jb,Je,Ja,Jg],[Jl,Jc,Jd,Jb,Ja,Jg,Jm],[Jl,Jd,Qo,Jb,Jf,Je,Ja],[Jl,Jd,Kd,Jb,Jf,Je,Ja],[Jl,Jd,KM,Jb,Jf,Je,Ja],[Jl,Jd,Vx,Jb,Jf,Je,Ja],[Jl,Jd,QT,Jb,Jf,Je,Ja],[Jl,Jd,Jq,Jb,Jf,Je,Ja,JE],[Jl,Jd,Jq,Jb,Jf,Je,Ja,Jg],[Jl,Jd,Jq,Jb,Jf,Ja,Jm],[Jl,Jd,Jq,Jb,Je,Ja,Jg],[Jl,Jd,Jb,Xz,Jf,Je,Ja],[Jl,Jd,Jb,Ke,Jf,Je,Ja],[Jl,Jd,Jb,0xfafafafa50505050,Jf,Je,Ja],[Jl,Jd,Jb,Jr,Jf,Je,Ja,Jg],[Jl,Jd,Jb,Jr,Jf,Ja,Jm],[Jl,Jd,Jb,Jr,Je,Ja,Jg],[Jl,Jd,JW,Jf,Je,Ja],[Jl,Jq,Jb,Jy,Jf,Je,Ja],[KK,JA,Jd,Jb,Je,Ja,Jg],[KK,Jc,Jd,Jb,Je,Ja,Jg],[Ky,Jc,Jd,Jb,Jf,Je,Ja,Jg],[Ky,Jc,Jd,Jb,Jf,Ja,Jm],[Ky,Jc,Jd,Jb,Je,Ja,Jg],[Ky,Jc,Jd,Jy,Jf,Je,Ja],[Qj,Jc,Jd,Jb,Jf,Je,Ja],[Q6,Jc,Jd,Jb,Jf,Je,Ja],[Xj,Jc,Jd,Jb,Je,Ja,Jg],[Q7,Jw,Jd,Jb,Jf,Je,Ja],[Q7,Jc,Jd,Jb,Jf,Ja,Jm],[Q7,Jc,Jd,Jb,Je,Ja,Jg],[0x5151515150505050,Jd,Jb,Jf,Je,Ja],[KT,JD,Jd,Jb,Jf,Je,Ja],[KT,Jc,Jd,Jb,Jf,Je,Ja,Jg],[KT,Jc,Jd,Jb,Jf,Ja,Jm],[KT,Jc,Jd,Jb,Je,Ja,Jg],[KT,Jq,Jb,Jy,Jf,Je,Ja],[0x54545454fcfcfcfc,Jc,Jd,Jb,Jf,Je,Ja],[Xk,Jc,Jd,Jb,Ja,Jm],[Vn,JD,Jd,Jb,Jf,Je,Ja],[0x55505550fff0fff0,Jc,Jd,Jb,Jf,Je,Ja],[X9,JA,Jd,Jb,Ja,Jg],[X9,Jc,Jd,Jb,Ja,Jg],[Xl,Jc,Jd,Jb,Ja,Jg],[Jw,JB,Jd,Jb,Je,Ja,Jg],[Jw,Ji,KV,Jd,Jb,Je,Ja],[Jw,Ji,K2,Jd,Jb,Jf,Ja],[Jw,Ji,Jd,Jb,Jf,Kq,Je,Ja],[Jw,Ji,Jd,Jb,Jf,Je,Ja,Jg],[Jw,Ji,Jd,Jb,Jf,Vg,Ja],[Jw,Ji,Jd,Jb,Jf,Ja,Jm],[Jw,Ji,Jd,Jb,KR,Je,Ja],[Jw,Ji,Jd,Jb,Je,Ja,Jg],[Jw,Q9,Jd,Jb,Jf,Je,Ja],[Jw,Qb,Jd,Jb,KR,Je,Ja],[Jw,JA,Jd,Jb,Je,Ja,Jg],[Jw,Jc,Kv,Jb,Je,Ja,Jg],[Jw,Jc,Jd,Km,Jb,Jf,Ja],[Jw,Jc,Jd,Jk,Jb,Je,Ja,Jg],[Jw,Jc,Jd,Jk,Jf,Je,Ja],[Jw,Jc,Jd,Jk,Je,Ja,Jg],[Jw,Jc,Jd,Jb,KI,Jf,Ja],[Jw,Jc,Jd,Jb,Jf,Je,VB],[Jw,Jc,Jd,Jb,Jf,Je,Kw],[Jw,Jc,Jd,Jb,Jf,Je,J5],[Jw,Jc,Jd,Jb,Jf,JE,Jm],[Jw,Jc,Jd,Jb,Je,JE,Jg],[Jw,Jd,QU,Jb,Jf,Je,Ja],[Jw,Jd,KN,Jb,Jf,Je,Ja],[Jw,Jd,Jb,0xf5f5f5f5a0a0a0a0,Jf,Je,Ja],[Qk,Ji,Jd,Jb,Jf,Je,Ja],[Qk,Jc,Jd,Jb,Jf,Ja,Jm],[Qk,Jc,Jd,Jb,Je,Ja,Jg],[0x5555555550005000,Jd,Jb,Jf,Je,Ja],[JS,Ji,Jd,Jb,Jf,Je,Ja],[JS,JD,Jd,Jb,Jf,Je,Ja],[JS,KF,Jd,Jb,Jf,Je,Ja],[JS,Jc,Vt,Jb,Jf,Je,Ja],[JS,Jc,Jd,Jb,Jf,Ja,Jm],[JS,Jc,Jd,Jb,Je,Ja,Jg],[JS,Vt,Jb,Jf,Je,Ja],[JS,Jd,Yz,Jb,Jf,Je,Ja],[JS,Jd,Jv,Jb,Jf,Je,Ja],[JS,Jd,Jb,Jf,Je,Ja],[JS,Jd,Jb,Jf,Ja,Jm],[JS,Jd,Jb,Je,Ja,Jg],[0x5555555554545454,Jd,Jb,Jf,Je,Ja],[JB,Ji,Jd,Jb,Jf,Je,Ja],[JB,Ji,Jd,Jb,Je,Ja,Jg],[JB,Ku,Jd,Jb,Jf,Je,Ja],[JB,Ku,Jd,Jb,Je,Ja,Jg],[JB,Qb,Jd,Jb,Je,Ja],[JB,JD,Jd,Jb,Jf,Je,Ja],[JB,JD,Jd,Jb,Je,Ja,Jg],[JB,JA,Jd,Jb,Je,Ja],[JB,Jd,VQ,Jb,Jf,Je,Ja],[JB,Jd,VQ,Jb,Je,Ja,Jg],[JB,Jd,Jq,Jb,Je,Ja,Jg],[JB,Jd,Jv,Jb,Jf,Je,Ja],[JB,Jd,Jv,Jb,Je,Ja,Jg],[JB,Jd,Jb,Ve,Jf,Je,Ja],[JB,Jd,Jb,Ve,Je,Ja,Jg],[JB,Jd,Jb,Jr,Je,Ja,Jg],[JB,Jd,Jb,Jy,Jf,Je,Ja],[JB,Jd,Jb,Jy,Je,Ja,Jg],[Ya,Jd,Jb,Jf,Je,Ja],[0x55555555f0f0f0f0,Jc,Jd,Jb,Jf,Je,Ja],[KU,Jc,Jd,Jb,Jf,Je,Ja],[KU,Jc,Jd,Jb,Je,Ja],[KU,Jc,Jd,Jb,Je,Ja,Jg],[VK,Jc,Jd,Jb,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 971) (nx := stop_x_6) (decHints stop_P 1431 [0x82df0d72df10166f,0xf17b10130c71df1f,0xd71df1092df0e72d,0x10105b31392df010,0xdf101fd1df010310,0xdf1cb6f72df10222,0xb6cb082df1210322,0x01301a141cb1cb1c,0x5b414f92df310101,0x1ab61db1718b1410,0x1abca2df19f2dfab,0x2df471df1983df64,0x30b40a1df761dfba,0xa2df40b6c00b5b0b,0xcbaa2df18f0b4ab6,0x6cab68e1df2a3df0,0xfa83dfab8a2df6c0,0xfaa2df6202df9a2d,0xab5a2df7a2df371d,0xab1ab6146af0a1df,0x0fb8bab1ab861df1,0x0fa2df478beb2df7,0x241272d2df0f2df1,0x3b3d2df23b03b014,0x2df121018b14c2df,0x2df3c2df4d2df21f,0xab61ab41b2df212c,0x1ab1219f2dfab101,0x43f1df0b7470bfb4,0x1de0df3b5b2df471,0xdf124710ec2df298,0x814b2df8202176b2,0xdf3b2df2663df161,0x1d2df727b2df12b2,0xab69e1df373df09b,0xfab19b261abcd0cd,0xfab130b2df0b377a,0xb16424df1341fa2d,0xab2df11a2dfab619,0xe50df7c14fb103fb,0x7bab67bdb18b1030,0xc5c7bab7bab27bab,0xf9b1769b14101347,0x030314103fb7961d,0xb1717fc10c2df9b1,0xcc2df9b1983df069,0xb480b42a1dfa61df,0xab6b2df40b6c00b5,0xdf0cbcc2dfd5f0b4,0x06cab6abae1df3a3,0xdfa83dfab2dfab6c,0xdfbc2df6302dfac2,0xfab1b2df7b2df571,0x42047cfb438f2a1d,0x14cb2df8bfb2df47,0xab17013031db1ab6,0x1718bab7201718b1,0x1df704038bab7470,0x704030b1417b84b6,0xdf0b8b0c2df17b84,0xab61c2df17b82583,0xab1ab21ab6171eb1,0x1421ab617171ab61,0xb2683df021db1ab6,0x1ab1ab61c2df17b9,0xb21ab51016141ab2,0x1ab1ab1ab11c2dfa,0xf15c11b25c210142,0x20c720c125c26c2d,0x17c2df210b1124df,0xf48c2df1224df0b0,0xb13b7b10800b3a1d,0xb324df139b010b10,0xdfac2df19c2df217,0xdf181712149244a1,0xf7412bbf71017c12,0xb10b10bcbf18fc2d,0xf21dbf424df7b9b0,0xeb91b970d2dfcc2d,0x2d2df48b3b41b13b,0x3d2df3b115f4d2df,0xdf1fb17cc3be5f8b,0xb6f8f473df09b8d2,0xf9b6d2dfabcd0cda,0x5f0dfab5d2df8d2d,0x01ab60109d2df9b7,0xf9d2df9b7d2dfab2,0x403046f0dfab5d2d,0x230b87572df0b470,0x2df23029b82810b8,0x72df2fd2df9b20dd,0xb34045c1fb0e2df6,0xdf3e2df251df7108,0xb3cf17c77c9af1e2,0x30609b8b3cf0cf78,0x701b0609b0608040,0x30b27417b7010302,0x0302d10b10b10b10,0x7b7e2df21483df01,0xb17fb5a1df8e2df1,0x026132708013fb1f,0xdf109b09b09b0a26,0xf2df01037f2df103,0x3b2424010fe2df18,0x2df2be2df4070242,0x1c82824018242477,0xb042423b23b0803b,0xb19b3cc33df29b23,0xf872df2ce2df9b09,0x03b603430404ee2d,0xcd03d53df873dfcd,0xd09bcd5d2df9b3c0,0x2083df0203203c0c,0xdf6c040403405b20,0x3df3c3df953dffc3,0xe2df19b183df03e5,0x33b026c0101b2dfe,0xf2c3df6c0404605b,0xdf283df06c03853d,0xb4026c065a2dfde2,0x3b0410402470a205,0x405b30b03804045b,0xb280603b230b0340,0x50df09b062023203,0x4242484204040100,0x3b02023b242f2df1,0x4f2df17470902020,0xf3b43f2df103b404,0x01b01b0105b32724,0x2103b03b01b01b04,0x70701b0123f2df06,0x103b01b14105b340,0xdf164601b03f2df2,0xff5f646106104603,0x606106703df1628b,0xf16464aaf66f2df1,0x48f646106104803d,0x1fe2dfc51df2f1df,0xf2df1606106903df,0xdf16109a4001df66,0x6c2f14105b33b203,0x03fd2df303df1ac0,0x1a6161c2f5f2df01,0xfa101a31017b09b0,0x7b606167b14061ba,0x06bf2df067b17b01,0x2df17b19b0553df1,0x4ef2df010e71dfcf,0x0e1df010314105b3,0x201df64603b46401,0xf6016cb6160ca2df,0x7b019b0653df1406,0x03dfcb1cb61232df,0xd2df01010141cb14,0x309b40540264012b,0x2df9b5625f2df5c0,0x62dd2df05030202b,0x5f2df09b03b2df60,0x03df04972dfa03df,0x4b2df8086a1df02b,84083280]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[0x55f555f500f000f0,Jc,Jd,Jb,Jf,Je,Ja],[VL,Jc,Jd,Jv,Jb,Jf,Ja],[VL,Jc,Jd,Jb,Ja,Jg],[0x55ff55ff55ff0000,Jc,Jd,Jb,Jf,Ja],[JZ,Jd,Jb,Jf,Je,Ja],[0x5f0f5f0f55005500,Jc,Jd,Jb,Jf,Je,Ja],[Ye,Jc,Jd,Jb,Jf,Je,Ja],[0x5f555f550f000f00,Jc,Jd,Jb,Jf,Je,Ja],[0x5f5f55550f0f0000,Jc,Jd,Jb,Jf,Je,Ja],[J3,Jc,Jd,JF,Jb,Jf,Je,Ja],[J3,Jc,Jd,JK,Jb,Jf,Je,Ja],[J3,Jc,Jd,Jb,KP,Jf,Je,Ja],[J3,Jc,Jd,Jb,Jf,Je,Jg],[J3,Jc,Jd,Jb,Jf,Jm],[J3,Jc,Jd,Jb,Je,Jg],[0x5f5f5f5f4c4c4c4c,Jc,Jd,Jb,Jf,Je,Ja],[0x5f5f5f5f50505050,Jc,Jd,Jb,Jf,Je,Ja],[JQ,Jc,Jd,Jb,Jf,Je,Ja],[JQ,Jc,Jd,Jb,Je,Ja,Jg],[0x7575757530303030,Jc,Jd,Jb,Jf,Je,Ja],[Kt,Jc,Jd,Jk,Jb,Je,Ja,Jg],[Kt,Jc,Jd,Jk,Jf,Je,Ja],[Kt,Jc,Jd,Jk,Je,Ja,Jg],[Ji,Jc,J9,Jd,Jb,Je,Ja],[Ji,Jc,Ka,Jd,Jb,Jf,Ja],[Ji,Jc,Kv,Jb,Je,Ja,Jg],[Ji,Jc,Jd,Km,Jb,Jf,Ja],[Ji,Jc,Jd,Yt,Jb,Jf,Je,Ja],[Ji,Jc,Jd,Yu,Jb,Jf,Je,Ja],[Ji,Jc,Jd,J0,Jb,Jf,Je,Ja],[Ji,Jc,Jd,KX,Jb,Jf,Je,Ja],[Ji,Jc,Jd,JF,Jb,Je,Ja,Jg],[Ji,Jc,Jd,Kn,Jb,Je,Ja],[Ji,Jc,Jd,JK,Jb,Je,Ja,Jg],[Ji,Jc,Jd,Ko,Jb,Jf,Ja],[Ji,Jc,Jd,Jv,Jb,Je,Ja,Jg],[Ji,Jc,Jd,Jv,Jf,Je,Ja,JE],[Ji,Jc,Jd,Qq,Jf,Je,Ja],[Ji,Jc,Jd,Jk,Jb,Je,Ja,Jg],[Ji,Jc,Jd,Jk,Jf,Je,Ja],[Ji,Jc,Jd,Jk,Je,Ja,Jg],[Ji,Jc,Jd,Jb,KI,Jf,Ja],[Ji,Jc,Jd,Jb,YK,Jf,Je,Ja],[Ji,Jc,Jd,Jb,Jy,Je,Ja,Jg],[Ji,Jc,Jd,Jb,Qt,Jf,Ja],[Ji,Jc,Jd,Jb,KQ,Jf,Ja,Jm],[Ji,Jc,Jd,Jb,KQ,Je,Ja,Jg],[Ji,Jc,Jd,Jb,Jf,YW,Je,Ja],[Ji,Jc,Jd,Jb,Jf,Je,Ja,Qu],[Ji,Jc,Jd,Jb,Jf,Je,Ja,V3],[Ji,Jc,Jd,Jb,Jf,Je,Ja,Qv],[Ji,Jc,Jd,Jb,Jf,Je,Ja,VB],[Ji,Jc,Jd,Jb,Jf,Je,Ja,Kw],[Ji,Jc,Jd,Jb,Jf,Je,Ja,J5],[Ji,Jc,Jd,Jb,Jf,Ja,JR,Jm],[Ji,Jc,Jd,Jb,Jf,Ja,JE,Jm],[Ji,Jc,Jd,Jb,Kf,Je,Ja],[Ji,Jc,Jd,Jb,Kp,Je,Ja],[Ji,Jc,Jd,Jb,JX,Je,Ja],[Ji,Jc,Jd,Jb,K9,Je,Ja,Jg],[Ji,Jc,Jd,Jb,Je,Q1,Ja],[Ji,Jc,Jd,Jb,Je,Ja,JR,Jg],[Ji,Jc,Jd,Jb,Je,Ja,JE,Jg],[Ji,Jc,Jd,Jb,Ja,Jg,Jm],[Ji,QS,Jd,Jb,Jf,Je,Ja],[Ji,KG,Jd,Jb,Jf,Je,Ja],[Ji,JY,Jd,Jb,Jf,Je,Ja],[Ji,QC,Jd,Jb,Jf,Je,Ja],[Ji,KB,Jd,Jb,Jf,Je,Ja],[Ji,Jd,KM,Jb,Jf,Je,Ja],[Ji,Jd,Vx,Jb,Jf,Je,Ja],[Ji,Jd,Jq,Jb,Jf,Je,Ja,JE],[Ji,Jd,Jq,Jb,Jf,Je,Ja,Jg],[Ji,Jd,Jq,Jb,Jf,Ja,Jm],[Ji,Jd,Jq,Jb,Je,Ja,Jg],[Ji,Jd,JF,Jr,Jf,Je,Ja],[Ji,Jd,JK,Jr,Jf,Je,Ja],[Ji,Jd,Jb,QX,Jf,Je,Ja],[Ji,Jd,Jb,Vf,Jf,Je,Ja],[Ji,Jd,Jb,Ke,Jf,Je,Ja],[Ji,Jd,Jb,J1,Jf,Je,Ja],[Ji,Jd,Jb,Jr,Jf,Je,Ja,Jg],[Ji,Jd,Jb,Jr,Jf,Ja,Jm],[Ji,Jd,Jb,Jr,Je,Ja,Jg],[Ji,Jq,Jb,Jy,Jf,Je,Ja],[Ku,Jc,Jd,Jb,Jf,Je,Ja],[Ku,Jc,Jd,Jb,Je,Ja,Jg],[Vp,Jc,Jd,Kn,Jb,Je,Ja],[Vp,Jc,Jd,Ko,Jb,Jf,Je,Ja],[Vp,Jc,Jd,Ko,Jb,Jf,Ja],[Vp,Jc,Jd,Jb,Kf,Je,Ja],[0xa0a0a0a0b0b0b0b0,Jc,Jd,Jb,Jf,Je,Ja],[Q8,Jc,Jd,Jb,Jf,Je,Ja],[Ql,Jc,Jd,Jb,Jf,Je,Ja],[J4,KV,Jc,Jd,Jb,Je,Ja],[J4,K2,Jc,Jd,Jb,Jf,Ja],[J4,Jc,Jd,Jb,Jf,Je,Ja],[J4,Jc,Jd,Jb,Jf,Je,Ja,Jg],[J4,Jc,Jd,Jb,Jf,Vg,Ja],[J4,Jc,Jd,Jb,Jf,Ja,Jm],[J4,Jc,Jd,Jb,KR,Je,Ja],[J4,Jc,Jd,Jb,Je,Ja,Jg],[J4,Jc,Jd,Jy,Jf,Je,Ja],[Qm,Jc,Jd,Jb,Jf,Je,Ja],[KL,Jc,Jd,Jb,Jf,Je,Ja],[Xn,Jc,Jd,Jb,Je,Ja,Jg],[0xa0f0a0a0a0f0a0a0,Jc,Jd,Jb,Jf,Je,Ja],[0xa0f0a0f0a0a0a0a0,Jc,Jd,Jb,Jf,Je,Ja],[Q9,JD,Jd,Jb,Jf,Je,Ja],[Q9,Jc,Jd,Jb,Jf,Ja,Jm],[Q9,Jc,Jd,Jb,Je,Ja,Jg],[Yj,Jq,Jb,Jy,Jf,Je,Ja],[0xa8a8a8a8fcfcfcfc,Jc,Jd,Jb,Jf,Je,Ja],[KV,K2,Jc,Jd,Jb,Ja],[KV,Jc,Jd,KM,Jb,Je,Ja],[KV,Jc,Jd,Jb,JW,Je,Ja],[KV,Jc,Jd,Jb,KR,Je,Ja],[KV,Jc,Jd,Jb,Vg,Ja],[KV,Jc,Jd,Jb,Ja,Jm],[0xaa00aa00ffffaa00,Jc,Jd,Jb,Jf,Ja],[0xaaa0aaa0fff0fff0,Jc,Jd,Jb,Jf,Je,Ja],[K2,Jc,Jd,KM,Jb,Jf,Ja],[K2,Jc,Jd,Jb,JW,Jf,Ja],[K2,Jc,Jd,Jb,KR,Ja],[K2,Jc,Jd,Jb,Ja,Jg],[JD,Jc,Kv,Jb,Je,Ja,Jg],[JD,Jc,Jd,Km,Jb,Jf,Ja],[JD,Jc,Jd,JV,Jb,Jf,Je,Ja],[JD,Jc,Jd,Jk,Jb,Jf,Je,Ja],[JD,Jc,Jd,Jk,Jb,Je,Ja,Jg],[JD,Jc,Jd,Jk,Jf,Je,Ja],[JD,Jc,Jd,Jk,Je,Ja,Jg],[JD,Jc,Jd,Jb,KI,Jf,Ja],[JD,QC,Jd,Jb,Jf,Je,Ja],[JD,Vr,Jd,Jb,Jf,Je,Ja],[JD,VP,Jd,Jb,Jf,Je,Ja],[JD,Jd,KN,Jb,Jf,Je,Ja],[QB,Jc,Jd,Jb,KJ,Je,Ja],[KF,Jc,Vt,Jb,Jf,Je,Ja],[KF,Vt,Jb,Jf,Je,Ja],[KF,Jd,Jv,Jb,Jf,Je,Ja],[KF,Jd,Jb,Jf,Ja,Jm],[KF,Jd,Jb,Je,Ja,Jg],[JA,Jc,Jd,Jv,Jb,Je,Ja,Jg],[JA,Jc,Jd,Jb,Jy,Je,Ja,Jg],[JA,Jd,VU,Jb,Je,Ja,Jg],[JA,Jd,Jq,Jb,Je,Ja,Jg],[JA,Jd,Jv,Jb,Jf,Je,Ja],[JA,Jd,Jv,Jb,Je,Ja,Jg],[JA,Jd,Jb,QZ,Je,Ja,Jg],[JA,Jd,Jb,Jr,Je,Ja,Jg],[JA,Jd,Jb,Jy,Jf,Je,Ja],[JA,Jd,Jb,Jy,Je,Ja,Jg],[Jc,0xaaaaaaaaf0f0f0f0,Jd,Jb,Jf,Je,Ja],[Jc,QS,Jd,Jb,Jf,Ja,Jm],[Jc,QS,Jd,Jb,Je,Ja,Jg],[Jc,Kc,Jd,Jb,Jf,Je,Ja],[Jc,Kc,Jd,Jb,Je,Ja],[Jc,Kc,Jd,Jb,Je,Ja,Jg],[Jc,KG,Jd,Jb,Jf,Ja,Jm],[Jc,KG,Jd,Jb,Je,Ja,Jg],[Jc,VM,Jd,Jb,Jf,Ja],[Jc,JY,Jd,Jb,Jf,Kj,Ja],[Jc,JY,Jd,Jb,Je,Ja,Jg],[Jc,0xaafaaafa00f000f0,Jd,Jb,Jf,Je,Ja],[Jc,0xaf0faf0faa00aa00,Jd,Jb,Jf,Je,Ja],[Jc,Ym,Jd,Jb,Jf,Je,Ja],[Jc,0xafaaafaa0f000f00,Jd,Jb,Jf,Je,Ja],[Jc,Vr,Jd,Jb,Jf,Ja,Jm]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 971) (nx := stop_x_6) (decHints stop_P 1671 [0xfbbc05b34354366f,0xa2df20809b04040a,0x723b5f1df4f1df40,0xfd03df1b20beb94f,0x13dfe03df4db84a1,0xcafdbf03df8259f0,0xc101605c0603710b,0x5b9b2416f6465c65,0x05b343243200b120,0x9c3213df0b1813df,0x08313df1913df05b,0x162686505605b9c3,0x85513df642213df6,0xbf53df58260b8162,0x6113df21626f2df9,0x3df26313dfa72df1,0xf67a1df26613df41,0x1df10707b03032a0,0x16060614210307bf,0x60169b90616cf1df,0xfbe2df023dfe13df,0x6060601df6cfb13d,0x9b06560616df1df1,0x6ce2df123dff13df,0x6cfdafd13dfc13df,0x3df0ab02f3df2341,0x3df6723dfc13df41,0xb03f3df0b8a1df62,0xf6c40404345b0b30,0xfeaf6464640b513d,0x636ab604f3df1b3d,0x13df6613df6c6060,0xde2df523df423dfd,0x93df0cfb58f8a1df,0x3df4647410103406,0xbe50dfbb2c01dfa2,0x1bb1010301793dfb,0xf2d67cfd23df8212,0x6113df26067b1f3d,0x0c78f62d627b262d,0xfbb474104bb3e3df,0x14e23df733df162d,0xf013031bb62d2303,0x33dfbb6464243b3d,0x0306f3df74701010,0x6a43dfb13df213df,0x407f3df0c1b543df,0xf133df4647410103,0x313df0ab09f3df26,0xa33df743df6b43df,0x107af3dfbb77e1df,0x010217333df827bb,0xb017d81df6c43df1,0x490b2ad1df053df7,0x13df0ab60cf3df7b,0x43df6f43dfc13df4,0xb4940df3df0b7bf9,0x4640b513df6c4065,0xef3df2b3df36f646,0x613df6c606ab1060,0x843df143dfd13df6,0xdfbb434f7bfee2df,0x471bbb204bb5cff3,0x4533dfbb833df7fb,0x07b01bb0b6101021,0x61004dfbb6353df2,0x30125f682121bb10,0xdf610301a8f70f10,0x470f15b02198f551,0xf04713df030204df,0x304df6bb4646a13d,0x74610101bb672020,0x64646410101933df,0x04813df03704dfbb,0xf62dffb464153df1,0x4913df03804df0b6,0x72df0b464253df10,0x7b202016bba33df0,0xb3b62120904df73f,0x4df16b33df172df0,0x627243df106136a0,0x1061c04df2dfaf64,0xdf0b46f64626212d,0x646240b543613e04,0xbb670fac103010bf,0x62121bb1061f04df,0x014df7b2020146bb,0x72df2d3f2df62120,0x106114df16b33df2,0xdf6212343df65606,0xb246ac670f5bfb33,0x1df3bd33df3cfb03,0x464bb01f14dfbb51,0x024dffb4bb8f33df,0xf0b711df3b462eb1,0xb25ca0f2428c524d,0xb7121b20c1200c21,0x3df0c040c2372df0,0xb08ba1df4d72dfe1,0x43df82ebf0b80803,0xb09b31209bbb83f3,0xfbf2d353dff13df9,0xdf8bf043df2e72df,0x1df343dfca1df143,0xb332dfebd03df481,0x543df443df153df3,0x432df40b911df3b4,0x43df643df4253df2,0xdf0ba43df4748b87,0x3df42bb9624dfa11,0x3df282bc1bcbb8b4,0xb2724df0b643df44,0x43df4bc053df0b40,0x3dfe03dfb11df3bc,0x3dff72df2532df02,0xf03df3bd43df7454,0xb828282632df3b0b,0x23df9b013df29b19,0x43df082df732df21,0x5b7d4e43df943df7,0xdf0b353df70b74dd,0x0610214df0b40c11,0xf16088f6464690b1,0x53df65606106314d,0x141bffe2df653df5,0x514df171370414df,0x0fc0614df1613030,0x1eb1373714df1717,0x00b40c2123402917,0xfb021df3b4a53df1,0xb0bc53df410b100b,0x42423b245453b24b,0x460302450bfb9245,0x242182df0b440f20,0xb3b8230b3b20b234,0x3b1453b423b20b10,0xb20953df52302062,0x82df27f2dfd53df7,0x303c40c1fbe53df2,0x163df4850df43c60,0x8521df063df263df,0x0051df30323df1bb,0x563dfbb8bb8bb8bb,0x5b15b901061c869f,0x0606010606030109,0x040213fb10c34101,0x404323b204924021,0x2401c03b5b45b409,0x0492db025c210230,0x059c3219c959c242,0xba03df62032012ac,0x4db4db17103705b7,0xdf65cdd3df12b5b3,0x6b2df61605b347c3,0xc3dfdd2dfed3df60,0xb2df6164030e2df8,0x405b30b5c3df6027,0x6c3df6c06c6a2df6,0xfb03df66c03cd2df,0x0a205b23206c7a2d,0x2020202171343274,0x43ed2df940df0bc0,0xb30308b2df940df0,0x0205b3bc01b01b01,0x6031ad3df609b082,0xf16017031cda73df,0xfc73df6e73df031c,0x36d2df9b09b17e2d,0xdf573df0d73df610,0xf9b06f8fb71dfb73,0xdf0e73df61037d2d,0x1dff71dfc73df673,0x3df6070705b3bc9e,0xe1df0cd03103cd97,0x8d2df8d2df9b0cd1,0x2dfb73df073df0cb,0xb6cbd22dfc22dfb2,0x9b7821dfcbcd0cdc,0x73df01ad2df9d2df,0x932df832dfc73df1,0xbcd0cdcb6cba32df,0x3df07070c7921dfc,0x1039e2dfb73df6d7,0xb020202029bf9bf0,0x03c703c701020203,0x70c52c2df3c03c03,0xdfc33df050302503,0xf2df0103c07063c2,0xc0704a2df2953df8,0x3df5382df083df03,0xb1b1df02283df018,0x3df01d33df353b33,0xdf1c01051a1012a5,0x30250303b10504c2,0xf085c2dfe33df050,0x33df3033a2dfb53d,0xf31ac012c53df31f,0x3701073238ebf73d,0xb0c101ab0c20c05b,0x705b327b21dfab4a,241696]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[Jc,Vr,Jd,Jb,Je,Ja,Jg],[Jc,0xafaf0f0faaaa0000,Jd,Jb,Jf,Je,Ja],[Jc,0xafafaaaa0f0f0000,Jd,Jb,Jf,Je,Ja],[Jc,VP,Jd,Jb,Je,Ja,Jg],[Jc,Vs,Jd,JK,Jb,Jf,Je,Ja],[Jc,0xafafafaf8c8c8c8c,Jd,Jb,Jf,Je,Ja],[Jc,Va,Jd,Jb,Jf,Je,Ja],[Jc,Kz,Jd,Kn,Jb,Je,Ja],[Jc,Kz,Jd,Ko,Jb,Jf,Ja],[Jc,Kz,Jd,Jb,Jf,Je,Ja,Jg],[Jc,Kz,Jd,Jb,Jf,V1,Ja],[Jc,Kz,Jd,Jb,Jf,Ja,Jm],[Jc,Kz,Jd,Jb,Kf,Je,Ja],[Jc,Kz,Jd,Jb,Je,Ja,Jg],[Jc,JI,Jd,Jb,Jf,Je,Ja],[Jc,JI,Jd,Jb,Je,Ja,Jg],[Jc,KA,Jd,Jb,Je,Ja,Jg],[Jc,0xb0a0b0a0b0a0b0a0,Jd,Jb,Jf,Je,Ja],[Jc,0xb0b0b0b0a0a0a0a0,Jd,Jb,Jf,Je,Ja],[Jc,0xbabababa30303030,Jd,Jb,Jf,Je,Ja],[Jc,KB,Jd,Jb,Jf,Je,Ja,Jg],[Jc,KB,Jd,Jb,Jf,Ja,Jm],[Jc,KB,Jd,Jb,Je,Ja,Jg],[Jc,KB,Jb,Jy,Jf,Je,Ja],[Jc,K3,Jb,Ke,Jf,Je,Ja],[Jc,K3,Jb,Jr,Jf,Je,Ja,Jg],[Jc,K3,Jb,Jr,Jf,Ja,Jm],[Jc,K3,Jb,Jr,Je,Ja,Jg],[Jc,J9,Ka,Jd,Jb,Ja],[Jc,J9,Jd,Jb,Jr,Je,Ja],[Jc,J9,Jd,Jb,QL,Ja],[Jc,J9,Jd,Jb,Ja,Jm],[Jc,Qn,Jd,Jb,Ja,Jg],[Jc,Ka,Jd,Jb,Jr,Jf,Ja],[Jc,Ka,Jd,Jb,Kp,Ja],[Jc,Ka,Jd,Jb,Ja,Jg],[Jc,Kv,Jv,Jb,Je,Ja,Jg],[Jc,Kv,Jb,Jr,Je,Ja,Jg],[Jc,Jd,Km,Jv,Jb,Jf,Ja],[Jc,Jd,Km,Jb,Jr,Jf,Ja],[Jc,Jd,Km,Jb,Ja,Jg],[Jc,Jd,Xq,Jb,Jf,Ja],[Jc,Jd,Yv,Jb,Jf,Je,Ja],[Jc,Jd,Qo,Jb,Jf,Je,Ja,Jg],[Jc,Jd,Qo,Jb,Jf,Ja,Jm],[Jc,Jd,Qo,Jb,Je,Ja,Jg],[Jc,Jd,0xcf8acf8acf8acf8a,Jb,Jf,Je,Ja],[Jc,Jd,0xcfcecfcecfcecfce,Jb,Jf,Je,Ja],[Jc,Jd,J0,Jb,Jf,Je,Jg],[Jc,Jd,J0,Jb,Je,Jg],[Jc,Jd,0xcfcfcfcf8a8a8a8a,Jb,Jf,Je,Ja],[Jc,Jd,KX,Kn,Jb,Je,Ja],[Jc,Jd,KX,Ko,Jb,Jf,Ja],[Jc,Jd,KX,Jb,Jf,V1,Ja],[Jc,Jd,KX,Jb,Jf,Ja,Jm],[Jc,Jd,KX,Jb,Kf,Je,Ja],[Jc,Jd,KX,Jb,Je,Ja,Jg],[Jc,Jd,0xcfcfcfcfcececece,Jb,Jf,Je,Ja],[Jc,Jd,Qp,Jb,Jf,Je,Ja],[Jc,Jd,Qp,Jb,Je,Ja,Jg],[Jc,Jd,Vu,Jb,Jf,Je,Ja],[Jc,Jd,Vu,Jb,Je,Ja,Jg],[Jc,Jd,0xd0d0d0d0c0c0c0c0,Jb,Jf,Je,Ja],[Jc,Jd,K4,Jb,Jf,Je,Ja,Jg],[Jc,Jd,K4,Jb,Jf,Ja,Jm],[Jc,Jd,K4,Jb,Je,Ja,Jg],[Jc,Jd,0xdcdcdcdccccccccc,Jb,Jf,Je,Ja],[Jc,Jd,K5,Jb,Jf,Je,Ja,Jg],[Jc,Jd,K5,Jb,Jf,Ja,Jm],[Jc,Jd,K5,Jb,Je,Ja,Jg],[Jc,Jd,0xdcdcdcdcfcfcfcfc,Jb,Jf,Je,Ja],[Jc,Jd,0xddd0ddd0ddd0ddd0,Jb,Jf,Je,Ja],[Jc,Jd,0xdddcdddcdddcdddc,Jb,Jf,Je,Ja],[Jc,Jd,Kd,Jb,Jf,Je,Jg],[Jc,Jd,Kd,Jb,Je,Jg],[Jc,Jd,KM,Jb,Jf,Vg,Ja],[Jc,Jd,KM,Jb,Jf,Ja,Jm],[Jc,Jd,KM,Jb,KR,Je,Ja],[Jc,Jd,KM,Jb,Je,Ja,Jg],[Jc,Jd,Yy,Jb,Jf,Je,Ja],[Jc,Jd,Yz,Jb,Jf,Je,Ja],[Jc,Jd,Vv,Jb,Jf,Je,Ja],[Jc,Jd,Vv,Jb,Je,Ja,Jg],[Jc,Jd,VQ,Jb,Jf,Je,Ja],[Jc,Jd,VQ,Jb,Je,Ja,Jg],[Jc,Jd,0xdfdfdfdfcccccccc,Jb,Jf,Je,Ja],[Jc,Jd,0xe0e0e0e0c0c0c0c0,Jb,Jf,Je,Ja],[Jc,Jd,JG,Jq,Jb,Je,Ja,Jg],[Jc,Jd,JG,Jv,Jf,Je,Ja],[Jc,Jd,JG,Jb,Jf,Je,Ja,Y3],[Jc,Jd,JG,Jb,Jf,Je,Ja,JE],[Jc,Jd,JG,Jb,Jf,Je,Ja,Jg],[Jc,Jd,JG,Jb,Jf,Ja,Jm],[Jc,Jd,JG,Jb,Je,Ja,Jg],[Jc,Jd,0xe0e0e0e0eeeeeeee,Jb,Jf,Je,Ja],[Jc,Jd,0xe0e0e0e0f0f0f0f0,Jb,Jf,Je,Ja],[Jc,Jd,Jo,Jb,Jf,Je,Ja,JE],[Jc,Jd,Jo,Jb,Jf,Je,Ja,Jg],[Jc,Jd,Jo,Jb,Jf,Ja,Jm],[Jc,Jd,Jo,Jb,Je,Ja,Jg],[Jc,Jd,0xececececfcfcfcfc,Jb,Jf,Je,Ja],[Jc,Jd,0xee0eee0eee0eee0e,Jb,Jf,Je,Ja],[Jc,Jd,0xeee0eee0eee0eee0,Jb,Jf,Je,Ja],[Jc,Jd,0xeeeeeeee0e0e0e0e,Jb,Jf,Je,Ja],[Jc,Jd,QT,Jb,Jf,Ja,Jm],[Jc,Jd,QT,Jb,Je,Ja,Jg],[Jc,Jd,Xu,Jb,Jf,Je,Ja],[Jc,Jd,KY,Jq,Jb,Je,Ja,Jg],[Jc,Jd,KY,Jb,Jf,Je,Ja],[Jc,Jd,KY,Jb,Je,Ja,Jg],[Jc,Jd,VU,Jb,Je,Ja,Jg],[Jc,Jd,Jq,Jk,Jb,Je,Ja,Jg],[Jc,Jd,Jq,Jk,Jf,Je,Ja],[Jc,Jd,Jq,Jk,Je,Ja,Jg],[Jc,Jd,Jq,Jb,0xfefefefef0f0f0f0,Jf,Je,Ja],[Jc,Jd,Jq,Jb,Kf,Je,Ja],[Jc,Jd,Jq,Jb,0xffeeffeeff00ff00,Je,Ja],[Jc,Jd,Jq,Jb,JX,Je,Ja],[Jc,Jd,Jq,Jb,Ja,Jg,Jm],[Jc,Jd,0xefefefefcccccccc,Jb,Jf,Je,Ja],[Jc,Jd,JF,Jv,JX,Je,Ja],[Jc,Jd,JF,Jb,Ke,Jf,Je,Ja],[Jc,Jd,JF,Jb,Jr,Je,Ja,Jg],[Jc,Jd,Kn,Ko,Jb,Ja],[Jc,Jd,Kn,Jb,Kf,Je,Ja],[Jc,Jd,Kn,Jb,V1,Ja],[Jc,Jd,Kn,Jb,Ja,Jm],[Jc,Jd,QF,Jv,Jf,Je,Ja],[Jc,Jd,QF,Jy,Jf,Je,Ja],[Jc,Jd,0xf0a0f0a0a0a0a0a0,Jb,Jf,Je,Ja],[Jc,Jd,QG,Jv,Jf,Je,Ja],[Jc,Jd,QG,Jy,Jf,Je,Ja],[Jc,Jd,0xf0a0f0a0ffaaffaa,Jb,Jf,Je,Ja],[Jc,Jd,JK,Jb,Ke,Jf,Je,Ja],[Jc,Jd,JK,Jb,Jr,Je,Ja,Jg],[Jc,Jd,JM,Jb,Ja,Jg],[Jc,Jd,Ko,Jb,Kf,Ja],[Jc,Jd,Ko,Jb,Ja,Jg],[Jc,Jd,0xf0f0a0a0a0a0a0a0,Jb,Jf,Je,Ja],[Jc,Jd,Jv,Jk,Jb,Je,Ja,Jg],[Jc,Jd,Jv,Jk,Jf,Je,Ja],[Jc,Jd,Jv,Jk,JX,Je,Ja],[Jc,Jd,Jv,Jk,Je,Ja,Jg],[Jc,Jd,Jv,Jb,KI,Jf,Ja],[Jc,Jd,Jv,Jb,Jf,Je,YZ],[Jc,Jd,Jv,Jb,Jf,Je,Qv],[Jc,Jd,Jv,Jb,Jf,Je,XB],[Jc,Jd,Jv,Jb,Jf,Je,V5],[Jc,Jd,Jv,Jb,Jf,Je,Kw],[Jc,Jd,Jv,Jb,Jf,Je,J5],[Jc,Jd,Jv,Jb,Jf,Vh,JE],[Jc,Jd,Jv,Jb,Jf,JE,Jm],[Jc,Jd,Jv,Jb,JX,Je,JE],[Jc,Jd,Jv,Jb,Je,JE,Jg],[Jc,Jd,Jv,Vz,Jf,Je,Ja],[Jc,Jd,JV,Jb,KC,Jf,Ja],[Jc,Jd,JV,Jb,Jf,Kj,Ja],[Jc,Jd,JV,Jb,Je,Ja,Jg],[Jc,Jd,0xf0f0f0f000500050,Jb,Jf,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 971) (nx := stop_x_6) (decHints stop_P 1265 [0x3703b0ab9b02066f,0x9c30ab9b02080370,0x7124df1b13712b5b,0xf683df7bc1037012,0x7137141c21df583d,0x417b0703017178b1,0x303b13b2137173b7,0x2171371eb18b13b1,0x83df1301061d63df,0x73b1df883df17b07,0xb6010f2df224df70,0xdfab7ab71010737a,0xdf324dfd51df1d21,0x63df56f424df6602,0x9f2dfab1ab1f2df6,0xb10102a2dfab6010,0xdf983df482dfab1a,0x9b1ab217e21dfa83,0xc0401043741ab1ab,0x302c18c230eb1b18,0xdc23beb412c83df0,0x63df218b123b1302,0x20d83df130254f1f,0x172b48c142f83df1,0xc17101314b13291b,0x3b4493df03024122,0xb218b13b1303bdc1,0x393df2154f173df7,0x23df0410593df130,0x130b32df20140128,0x12a23df012923df0,0xb210c61df1b23df0,0x3df0130c32df2018,0x37b012d23df012c2,0xcb7b26022e1df020,0x2cb2cb21f52df202,0xdf19d4141035b4cb,0xf1e23df01418bf32,0xe61df1f23df0d61d,0x0121813eb13beb10,0x181303b21eb40203,0xf1020321219b19b8,0x82df03031342993d,0xf1c93df040305035,0xdf963df03012033d,0xdf950dfaf2df1273,0x93df030912df5682,0xb3406b1df2d93dfb,0x13101310eb15beb7,0x2612402df0105010,0x20161502df203eba,0x3df02105eb782df0,0xb47b05eb010101f9,0x470403882df7b820,0x7b9b87b87b030b87,0x02df07b0301982df,0x15c7b7b1df1a3df8,0xb100b03017b713fb,0xdf7b0b10b130b170,0x7b0302d9b17b1373,0x3fb78b1df3a3df10,0x09b05c65c3713731,0x030503c82df112df,0xfbf2df6c2df9b09b,0xf5d82df212df050d,0xa3df4a3df030702d,0x328b402109b1df25,0x324321010203b021,0x77b0707050202021,0xb6060707040312df,0x9b0b2412df7b09b7,0x12df0609b07b6060,0x407b05627be82df5,0x017b016016240160,0xdf13032a0f05627b,0x50df019b20b42350,0xdf40c1494149121b,0x4dd141e62df0b404,0xf0b640c1472df0b7,0xf4ef1df04030f82d,0x03b62df0b8ddab1d,0xda3df0b1dd50b00b,0xdf7b60b50dfbb57f,0xd7e3df9bcf2df673,0x092dfd62df9e3df2,0x1df07a3df1010301,0x3dfbb1dfaa3df1ff,0xc1041780cf21dfda,0x0b170b1823fb9130,0xb030160b162d1810,0xb160b1eb1dffb100,0xd12d12d19b818130,0x3df13012d162d162,0x0cfb1df2b3df100b,0x40c33b3413fb1fb1,0x9b020181802fb343,0xc2dfdd80c02019b1,0xb01240814df70c07,0x08c2dfdd80c16167,0xf06030b240914df6,0xef2df019c2df043d,0xa3df392df0a14df6,0x019b06010ce1df27,0x3df19b0128a3df01,0x3dfc14df0ac2df14,0x3dfaa3df281df17a,0xc1dfae1df081dfac,0x3df06033b0403b02,0xdf0b14df69a2df42,0x1df181df9c3df6a3,0x120c1010c2c1df8e,0x312ba3df313243df,0x1433b3120c31310c,0xa3df010343df133b,0x303130327b01012d,0xdf6cdd3df443df04,0x42df543df05b31d3,0xb5b4013701b01b65,0xc3434012133df5b1,0xdf30713143434345,0xf05b32d3df108643,0x1fd3df6642df743d,0x3df0bb2df2233df0,0x79c18b3df7b3df2e,0x3df059ca9c1eb9c1,0x013e1df034301233,0x3406c46c05b3426c,0x3df636c46c9c435b,0x6c4e1df06c036c4c,0x37432040a235b402,0x05b34045b3407412,0x0b3402db05b34047,0xbcd1df233bbd1df2,0xbd3dfdd1df232400,0x203434010ed1df23,0x3a2dfcd3df23bf9c,0x039c316160303db0,183]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[Jc,Jd,0xf0f0f0f000a000a0,Jb,Jf,Je,Ja],[Jc,Jd,0xf0f0f0f000f00000,Jb,Jf,Je,Ja],[Jc,Jd,K6,Jb,QH,Je,Ja],[Jc,Jd,K6,Jb,Jf,Ja,Jm],[Jc,Jd,K6,Jb,J2,Je,Ja],[Jc,Jd,K6,Jb,KJ,Je,Ja],[Jc,Jd,K6,Jb,Je,Ja,Jg],[Jc,Jd,0xf0f0f0f010101010,Jb,Jf,Je,Ja],[Jc,Jd,0xf0f0f0f020202020,Jb,Jf,Je,Ja],[Jc,Jd,0xf0f0f0f030003000,Jb,Jf,Je,Ja],[Jc,Jd,0xf0f0f0f050005000,Jb,Jf,Je,Ja],[Jc,Jd,0xf0f0f0f050500000,Jb,Jf,Je,Ja],[Jc,Jd,QU,Jb,Jf,Ja,Jm],[Jc,Jd,QU,Jb,Je,Ja,Jg],[Jc,Jd,0xf0f0f0f0a000a000,Jb,Jf,Je,Ja],[Jc,Jd,0xf0f0f0f0a0a00000,Jb,Jf,Je,Ja],[Jc,Jd,KN,Jb,Jf,Je,Ja],[Jc,Jd,KN,Jb,Jf,Ja,Jm],[Jc,Jd,KN,Jb,Je,Ja,Jg],[Jc,Jd,0xf0f0f0f0aaaaaaaa,Jb,Jf,Je,Ja],[Jc,Jd,Qq,Jb,Jf,Ja,Jm],[Jc,Jd,Qq,Jb,Je,Ja,Jg],[Jc,Jd,Xw,Jb,Jf,Je,Ja],[Jc,Jd,Xw,Jf,Je,Ja],[Jc,Jd,Jk,Jb,Ki,Je,Ja,Jg],[Jc,Jd,Jk,Jb,Jr,Je,Ja,Jg],[Jc,Jd,Jk,Jb,Qf,Je,Ja,Jg],[Jc,Jd,Jk,Jb,Jy,Je,Ja,Jg],[Jc,Jd,Jk,Ki,Jf,Je,Ja],[Jc,Jd,Jk,Ki,Je,Ja,Jg],[Jc,Jd,Jk,Jr,Jf,Je,Ja],[Jc,Jd,Jk,Jr,Je,Ja,Jg],[Jc,Jd,Jk,Qf,Jf,Je,Ja],[Jc,Jd,Jk,Qf,Je,Ja,Jg],[Jc,Jd,Jk,Jy,Jf,Je,Ja],[Jc,Jd,Jk,Jy,Je,Ja,Jg],[Jc,Jd,Jb,Vy,Jf,Ja,Jm],[Jc,Jd,Jb,Vy,Je,Ja,Jg],[Jc,Jd,Jb,K7,Jf,Je,Ja],[Jc,Jd,Jb,K7,Je,Ja],[Jc,Jd,Jb,K7,Je,Ja,Jg],[Jc,Jd,Jb,QH,Jf,Ja,Jm],[Jc,Jd,Jb,QH,Je,Ja,Jg],[Jc,Jd,Jb,QV,Jf,Ja],[Jc,Jd,Jb,KC,Je,Ja,Jg],[Jc,Jd,Jb,0xf0faf0fa00aa00aa,Jf,Je,Ja],[Jc,Jd,Jb,KI,Ja,Jg],[Jc,Jd,Jb,VV,Jf,Ja],[Jc,Jd,Jb,0xf2f2f2f222222222,Jf,Je,Ja],[Jc,Jd,Jb,Qe,Jf,Je,Ja,Jg],[Jc,Jd,Jb,Qe,Jf,Ja,Jm],[Jc,Jd,Jb,Qe,Je,Ja,Jg],[Jc,Jd,Jb,0xf555f555f000f000,Jf,Je,Ja],[Jc,Jd,Jb,0xf5f0f5f055005500,Jf,Je,Ja],[Jc,Jd,Jb,VW,Jf,Ja,Jm],[Jc,Jd,Jb,VW,Je,Ja,Jg],[Jc,Jd,Jb,0xf5f55555f0f00000,Jf,Je,Ja],[Jc,Jd,Jb,Xy,Je,Ja,Jg],[Jc,Jd,Jb,0xf5f5f5f5c4c4c4c4,Jf,Je,Ja],[Jc,Jd,Jb,JW,Jf,Je,Ja,Jg],[Jc,Jd,Jb,JW,Jf,Vg,Ja],[Jc,Jd,Jb,JW,Jf,Ja,Jm],[Jc,Jd,Jb,JW,KR,Je,Ja],[Jc,Jd,Jb,JW,Je,Ja,Jg],[Jc,Jd,Jb,QW,Jf,Je,Ja],[Jc,Jd,Jb,QW,Je,Ja,Jg],[Jc,Jd,Jb,Ve,Je,Ja,Jg],[Jc,Jd,Jb,Qr,Ke,Jf,Je,Ja],[Jc,Jd,Jb,Qr,Jr,Jf,Ja,Jm],[Jc,Jd,Jb,Qr,Jr,Je,Ja,Jg],[Jc,Jd,Jb,YP,Jf,Je,Ja],[Jc,Jd,Jb,0xfaaafaaaf000f000,Jf,Je,Ja],[Jc,Jd,Jb,QX,Jf,Ja,Jm],[Jc,Jd,Jb,QX,Je,Ja,Jg],[Jc,Jd,Jb,0xfaf0faf0aa00aa00,Jf,Je,Ja],[Jc,Jd,Jb,VX,Jf,Ja,Jm],[Jc,Jd,Jb,VX,Je,Ja,Jg],[Jc,Jd,Jb,QI,Ke,Jf,Je,Ja],[Jc,Jd,Jb,QI,Jr,Je,Ja,Jg],[Jc,Jd,Jb,YQ,Jf,Je,Ja],[Jc,Jd,Jb,Vf,Je,Ja,Jg],[Jc,Jd,Jb,0xfafaf0f0aaaa0000,Jf,Je,Ja],[Jc,Jd,Jb,XA,Je,Ja,Jg],[Jc,Jd,Jb,Ke,KP,Jf,Je,Ja],[Jc,Jd,Jb,QY,Jf,Je,Ja],[Jc,Jd,Jb,Qs,Jf,Je,Ja],[Jc,Jd,Jb,0xfafafafa0a0a0a0a,Jf,Je,Ja],[Jc,Jd,Jb,J1,Jf,Je,Ja,JE],[Jc,Jd,Jb,J1,Jf,Je,Ja,Jg],[Jc,Jd,Jb,J1,Jf,Vh,Ja],[Jc,Jd,Jb,J1,Jf,Ja,Jm],[Jc,Jd,Jb,J1,JX,Je,Ja],[Jc,Jd,Jb,J1,Je,Ja,Jg],[Jc,Jd,Jb,0xfafafafac8c8c8c8,Jf,Je,Ja],[Jc,Jd,Jb,KO,Jf,Je,Ja,Jg],[Jc,Jd,Jb,KO,Jf,Ja,Jm],[Jc,Jd,Jb,KO,Je,Ja,Jg],[Jc,Jd,Jb,JT,Jr,Jf,Je,Ja],[Jc,Jd,Jb,JT,Jr,Je,Ja,Jg],[Jc,Jd,Jb,JT,Jf,Je,Ja],[Jc,Jd,Jb,JT,Je,Ja,Jg],[Jc,Jd,Jb,Ki,Je,Ja,Jg],[Jc,Jd,Jb,QZ,Je,Ja,Jg],[Jc,Jd,Jb,Jr,Qt,Jf,Ja],[Jc,Jd,Jb,Jr,Jf,Je,Ja,Qu],[Jc,Jd,Jb,Jr,Jf,Je,Ja,Kw],[Jc,Jd,Jb,Jr,Jf,Je,Ja,J5],[Jc,Jd,Jb,Jr,Jf,Je,Ja,XD],[Jc,Jd,Jb,Jr,Kp,Je,Ja],[Jc,Jd,Jb,Jr,JX,Je,Ja],[Jc,Jd,Jb,Jr,YY,Je,Ja],[Jc,Jd,Jb,Jr,Je,Q1,Ja],[Jc,Jd,Jb,Jr,Je,Ja,Jg],[Jc,Jd,Jb,Jr,Ja,Jg,Jm],[Jc,Jd,Jb,0xfc54fc54fc54fc54,Jf,Je,Ja],[Jc,Jd,Jb,0xfca8fca8fca8fca8,Jf,Je,Ja],[Jc,Jd,Jb,0xfcdcfcdcfcdcfcdc,Jf,Je,Ja],[Jc,Jd,Jb,0xfcecfcecfcecfcec,Jf,Je,Ja],[Jc,Jd,Jb,YT,Jf,Je,Ja],[Jc,Jd,Jb,YU,Jf,Je,Ja],[Jc,Jd,Jb,KZ,Jf,Vh,Ja],[Jc,Jd,Jb,KZ,Jf,Ja,Jm],[Jc,Jd,Jb,KZ,JX,Je,Ja],[Jc,Jd,Jb,KZ,Je,Ja,Jg],[Jc,Jd,Jb,0xfcfcfcfcdcdcdcdc,Jf,Je,Ja],[Jc,Jd,Jb,0xfcfcfcfcecececec,Jf,Je,Ja],[Jc,Jd,Jb,K8,Jy,Je,Ja,Jg],[Jc,Jd,Jb,K8,Jf,Je,Ja],[Jc,Jd,Jb,K8,Je,Ja,Jg],[Jc,Jd,Jb,Qf,Jf,Je,Ja],[Jc,Jd,Jb,Qf,Je,Ja,Jg],[Jc,Jd,Jb,Jy,KR,Je,Ja],[Jc,Jd,Jb,Jy,V0,Je,Ja],[Jc,Jd,Jb,Jy,JX,Je,Ja],[Jc,Jd,Jb,Jy,0xfffcfffcff00ff00,Je,Ja],[Jc,Jd,Jb,Jy,Ja,Jg,Jm],[Jc,Jd,Jb,0xfdfdfdfdcccccccc,Jf,Je,Ja],[Jc,Jd,Jb,0xfefefefecccccccc,Jf,Je,Ja],[Jc,Jd,Jb,QJ,Jf,Je,Ja,Jg],[Jc,Jd,Jb,QJ,Jf,Ja,Jm],[Jc,Jd,Jb,QJ,Je,Ja,Jg],[Jc,Jd,Jb,Jf,Ja,0xffffffff55ff0000],[Jc,Jd,Jb,Jf,Ja,XC],[Jc,Jd,Jb,Jf,Ja,J6],[Jc,Jd,Jb,Jf,V5,Jm],[Jc,Jd,Jb,Jf,Kw,Jm],[Jc,Jd,Jb,Je,Y0,Jg],[Jc,Jd,Jb,Je,Qv,Jg],[Jc,Jd,Jb,Je,V5,Jg],[Jc,Jd,Jb,Je,J5,Jg],[Jc,Jd,Jb,JE,Jg,Jm],[Jc,KW,Jv,Jb,Jf,Je,Ja],[Jc,KW,Jb,Jy,Jf,Je,Ja],[Jc,KW,Jb,0xfcfcfcfcfefefefe,Jf,Je,Ja],[Jc,KW,Jb,Jf,Ja,Jm]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 971) (nx := stop_x_6) (decHints stop_P 1214 [0xb205b0b400bbc66f,0x734940df35b300b3,0x0705707016163020,0x314105b340bc0402,0x405b3409b03b0380,0xb04040405b3bc070,0x6bf0161600b00b03,0xb00b00b03b0bc6bf,0x3df1723df03b0907,0xcb6622df0bc2df84,0xdf943df19b6c1df6,0xdf01026742df0cc2,0x042abf017c1df612,0xcb822df422df3b04,0x6131dfcb4cb6c06c,0xa2dfabaa2df523df,0xdf9c3df293df0cba,0x6cb922df722df522,0xdfcb6c06ccb6c1df,0xdfd32df3b0404231,0xfcb4cb6c06ccb942,0xbba2df623df6331d,0xdf393df0cbcc2dfa,0x2df842dfe32dfac3,0xfcb6c06ccb26cba4,0xb14df00b6464431d,0x02df06e2df9c3df6,0xb64647c1dfb02dfb,0x2dfac3df6c14df00,0x10802abfc02df08e,0x40fb130410303040,0x61650305030cb3df,0xf01773df0a63df41,0x04492df893dfff2d,0x049c1df02cb3df04,0x2601d352012601d1,0x3df101d540402041,0x30e51df753df1243,0x50305030fc010121,0xc3df1d21d01d0126,0xdf2533df03545c3b,0xdfdb3dfbb3df0cb2,0xa0db2df2633df2e3,0xb7b305c40f17bbc0,0x0c3df992df22c7b9,0x8dc28287dc3df030,0x7b9b29b29b828230,0x301c3dfa92df54f2,0x3b6c404720ec3df2,0x034040606034109b,0x2d2df23b47ba0f06,0x0403024b92df2470,0xf3b53b418b234927,0x23b233b13b203d2d,0xf2123415c243493b,0xdf873df020264d2d,0x303c3dfc92df2103,0x3b04640420fc3df2,0x2df631df6460169b,0x616060616069b0dc,0x4731df601ac1df62,0xcb42626cb6260626,0x42df05bcb3d3df10,0xcbeb432c42df013b,0xc37831dfcb4cb101,0x3df03b00b0376c70,0x805b340402cb01a4,0x2df080cb3b0809b0,0x08080ec2df80cbd4,0x3703b02cb01b43df,0x8bdb5b9c309b033b,0xf8b2cf1058b3029d,0xb48b2cfaa0df5d3d,0xd3df351df401030e,0x23b32a31df7d3df9,0xb0bc2017bbc053df,0xc1df417bbcbd3df3,0x3b413b15c0bc030b,0xb13b1303b13b10b1,0xdfc43df7b3b41418,0x3df1bd3df2101a73,0x0ad3df130cc1df4c,0x3df9b13032012141,0xdfd92df2d12df020,0x28287dd3df0307c3,0x8230818e12df2028,0x2303df9b29b29b82,0xc3dfe92dff12df20,0xdf7b720ed3df2308,0x64e42df493df1fc2,0x593df10d2df7b9b1,0x43df61026cbf42df,0xf0da2df1cbfc2dfd,0x22df022df101093d,0xfcb101cb1cb26cb2,0x2dfe43df6b31df67,0xfcb1cbea2df1cb0d,0x2df101193df0403d,0xfcb2cb6cb322df12,0x7fc31dfcb101dc1d,0x22df101cbf43df16,0x29b2641cb1cb6cba,0x2cb2cbe22df202cb,0xcb052df2012172cb,0xf0d3df39c152df01,0x153df88b1cb16d3d,0x01d3df412252df01,0x9d253df3b14dd3df,0x8b0802d3df1352df,0x412452df018fd3df,0xcb12140cb03d3df2,0x3142cb21752df201,0x231cb121cb952df2,0xdf20121cb21a52df,0x4f2019b19b2cbb52,0x1cb12141cb1cb215,0x1cb1cb2cbe52df10,0x10c315c3737cb1cb,0x4df10181824df7b3,0x03b16fb317b00b92,0xb1017b0101317b01,0x14df1620812df100,0xdf03030ba0b610bd,0x2df812df01616e14,0x01ec1df02f92dfd0,0x13273131010100b1,0x21a0f01010132132,0x22c1713032120303,0xdc1240e3df030241,0x3df7b28b13b1303b,0xf130ac3df2154fc7,0xf1733df084101e3d,0xfb2df2833df0f61d,0x9b033b03b2e3df30,0x33df39b012933df0,0xf00c2df4bffd3dfa,0xbc01d01c2df2b33d,0x80107010710105b3,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[Jc,KW,Jb,Je,Ja,Jg],[Jc,Xo,Jq,Jb,Jf,Je,Ja],[Jc,Ys,Jb,Jy,Jf,Je,Ja],[Jc,Xp,Jq,Jb,Jf,Je,Ja],[Jc,Yv,Jb,Jf,Je,Ja],[Jc,JG,Jo,Jb,Jf,Je,Ja],[Jc,JG,Jq,Jy,Jf,Je,Ja],[Jc,JG,Jb,Jy,Jf,Je,Ja],[Jc,VS,Jo,Jb,Jf,Je,Ja],[Jc,Xs,Jo,Jb,Jf,Je,Ja],[Jc,0xecececec00000000,Jo,Jb,Jf,Je,Ja],[Jc,Jo,JF,Jb,Jf,Je,Ja],[Jc,Jo,JK,Jb,Jf,Je,Ja],[Jc,Jo,Jv,Jb,Jf,Je,Ja],[Jc,Jo,Jb,Jy,Jf,Je,Ja],[Jc,Jo,Jb,KP,Jf,Je,Ja],[Jc,Jo,Jb,KQ,Jf,Je,Ja],[Jc,Jo,Jb,Jf,Kq,Je,Ja],[Jc,Jo,Jb,Jf,0xffecffecffecffec,Je,Ja],[Jc,Jo,Jb,Jf,J2,Je,Ja],[Jc,Jo,Jb,Jf,K9,Je,Ja],[Jc,Jo,Jb,Jf,Je,Ja,JR],[Jc,Jo,Jb,Jf,Je,Ja,0xffffffffecececec],[Jc,Jo,Jb,Jf,Je,Ja,JE],[Jc,Jo,Jb,Jf,Je,Ja,Jg],[Jc,Jo,Jb,Jf,Ja,Jm],[Jc,Jo,Jb,Je,Ja,Jg],[Jc,QT,Jb,Jy,Jf,Je,Ja],[Jc,Jq,Jb,YO,Jf,Je,Ja],[Jc,Jq,Jb,VZ,Jf,Je,Ja],[Jc,Jq,Jb,KZ,Jf,Je,Ja],[Jc,Jq,Jb,Jy,Jf,Je,Ja,Jg],[Jc,Jq,Jb,Jy,Jf,Ja,Jm],[Jc,Jq,Jb,Jy,Je,Ja,Jg],[Jc,Jq,Jy,Jf,Je,Ja,JE],[Jd,Jq,QU,Jb,Jf,Je,Ja],[Jd,Jq,KN,Jb,Jf,Je,Ja],[Jq,Jb,Jy,Jf,Je,Ja,Kg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 971) (nx := stop_x_6) (decHints stop_P 411 [0x3400b0103b09b66f,0xeb91b130b1433b31,0x0b40c58b3b41b13b,0xe3df144f0b1404df,0xc0c3bddd31df0b47,0xb9e3df70b177d415,0x504df0b40ce31df3,0xd4ae3df9f1df0b61,0x4df0bfb8ccf31dfd,0xce3dfaf1df0c6160,0x1dffbcc181cc1bb8,0xf0b86f1dfd04dfde,0x4df0b40c1fb17f1d,0xf3b46f3df0b74170,0xf0bfb6b624df241d,0x1bb89f3df481804d,0x1dfe04dffb8724df,0x70b141e81df0b878,0xbb64646bb40c16fb,0x16651dfbb1813c41,0xfb6161fb161fb00c,0x1471741df6461676,0x1cf41df14f04df16,0x1df1714182f2df16,0xf1a0f0b1bb161419,0x1df17bf3df142f2d,0xdf7870b1bb161419,0xf1df717cc70b14f2,0x1df904df014df71b,0xf603df69b0b7bb84,0xf61fe3df60b1ae3d,0x64481df6f3dfcf1d,0x5f612d1df67df3df,0x8160b84941df93f3,0x1904df0b381df60b,0xc8f1f79f114df618,0xd17e3df703df9b81,0xdfee3df16ce3df12,0x69f3dfdf1df160f3,0xdf31f014df1a81df,0xdf1d1df6ef3dfcf3,0xfa41df114df613d1,0x782793f3c35fb41d,0xb07350df00c70872,0x0b1703d10b15b810,0x4df6170147b545b1,0xb010bd14df740191,0x3df12b13b103b813,0x9b9e3df1e73df335,0xdfc14df14ba14df1,0x4df01014e14df7d1,0x4040407b102b0181,628372881424]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8) ++ stop_d_7_9)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1572 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[V6,Js,Jc,Jd,Jb,Jf,Je,Ja],[V6,Jc,Jd,Jb,Jf,Je,Ja],[1347440720,Jc,Jd,Jb,Jf,Je,Ja],[KS,Jj,Jc,Jd,Jb,Je,Ja],[KS,Jh,Jc,Jd,Jb,Jf,Ja],[KS,Jx,Jc,Jd,Jb,Jf,Je,Ja],[KS,Js,Jc,Jd,Jb,Jf,Je,Ja],[KS,Jw,Jd,Jb,Jf,Je,Ja],[KS,Jc,Jd,Jv,Jb,Jf,Je,Ja],[KS,Jc,Jd,Jb,Jy,Jf,Je,Ja],[KS,Jc,Jd,Jb,Jf,Ja,Jm],[KS,Jc,Jd,Jb,Je,Ja,Jg],[KS,Jd,Jq,Jb,Jf,Je,Ja],[V7,Jc,Jd,Jq,Jb,Jf,Je,Ja],[V7,Jc,Jd,Jb,Jf,Je,Ja],[JH,Jj,Jc,Jd,Jb,Je,Ja],[JH,Jh,Jc,Jd,Jb,Jf,Ja],[JH,Jt,Jc,Jd,Jb,Jf,Je,Ja],[JH,Jx,Jc,Jd,Jb,Jf,Je],[JH,Jx,Jc,Jd,Jb,Jf,Je,Ja],[JH,Jx,Jc,Jd,Jf,Je,Ja],[JH,JC,Jc,Jd,Jb,Jf,Je,Ja],[JH,Js,Jc,Jd,Jb,Jf,Je,Ja],[JH,Js,Jc,Jd,Jf,Je,Ja],[JH,Jl,Jc,Jd,Jb,Jf,Je,Ja],[JH,Jw,Jc,Jd,Jb,Jf,Je,Ja],[JH,Ji,Jc,Jd,Jb,Jf,Je,Ja],[JH,JD,Jc,Jd,Jb,Jf,Je,Ja],[JH,0xaaaaaaaa0a0a0a0a,Jc,Jd,Jb,Jf,Je,Ja],[JH,Jc,QS,Jd,Jb,Jf,Je,Ja],[JH,Jc,Jd,Jq,Jb,Jf,Je,Ja],[JH,Jc,Jd,Jv,Jb,Jf,Je,Ja],[JH,Jc,Jd,Jv,Jf,Je,Ja],[JH,Jc,Jd,Jb,Jr,Jf,Je,Ja],[JH,Jc,Jd,Jb,Jy,Jf,Je,Ja],[JH,Jc,Jd,Jb,Jf,Je,Ja],[JH,Jc,Jd,Jb,Jf,Je,JE],[JH,Jc,Jd,Jb,Jf,Ja,Jm],[JH,Jc,Jd,Jb,Je,Ja,Jg],[JH,Jc,Jd,Jy,Jf,Je,Ja],[V8,Jc,Jd,Jb,Jr,Jf,Je,Ja],[V8,Jc,Jd,Jb,Jf,Je,Ja],[XF,Jc,Jd,Jb,Jy,Jf,Je,Ja],[XF,Jc,Jd,Jb,Jf,Je,Ja],[Jj,Jh,Jc,Jd,Jb,Jf,Ja],[Jj,Jh,Jc,Jd,Jb,Je,Ja],[Jj,Jh,Jc,Jd,Jb,Ja],[Jj,Qw,Jc,Jd,Jb,Je,Ja],[Jj,JN,Jc,Jd,Jb,Je,Ja],[Jj,JJ,Jc,Jd,Jb,Je,Ja],[Jj,Kk,Jc,Jd,Jb,Je,Ja],[Jj,Jt,Jc,Jd,Jb,Jf,Je,Ja],[Jj,Jt,Jc,Jd,Jb,Je,Ja],[Jj,KD,Jc,Jd,Jb,Je,Ja],[Jj,Jx,Jc,Jd,Jb,Jf,Je,Ja],[Jj,Jx,Jc,Jd,Jb,Je,Ja],[Jj,JC,Jc,Jd,Jb,Je,Ja],[Jj,Js,Jc,Jd,Jb,Je,Ja],[Jj,J8,Jc,Jd,Jb,Je,Ja],[Jj,Jz,Jc,Jd,Jb,Je,Ja],[Jj,Jl,Jc,Jd,Jb,Jf,Je,Ja],[Jj,Jl,Jc,Jd,Jb,Je,Ja],[Jj,Qa,Jc,Jd,Jb,Je,Ja],[Jj,Jw,Jc,Jd,Jb,Jf,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1572) (nx := stop_x_7) (decHints stop_P 1048 [0x0403da53df15176f,0x903b03d0809094f1,0x721df0503b2d5df0,0x0503c601df68f04b,0x1df9d1df02b9f1df,0x5a2df3d2df101c2d,0x3df107105b37074d,0x2b953df423df1866,0x474df5018c010120,0x3d956df105e44df0,0x05b3bc01205d5df1,0x701b072ba56df101,0x0501050f10b836df,0x5df6e5df04cc56df,0xdf00dd56df0508ec,0x4f02b09bfc5df7e5,0xc10c50f08086df06,0x1010512b06b09010,0x10c10c31f01010c0,0xdf01b06b0802b090,0xc6af09010c10c9c5,0x1c2b1dfc0f040503,0xf4b1f041f201f050,0xf23b32473b42752d,0x5d2df1b52f22f240,0xb31b3b47401b0504,0x0f4202106d2df201,0x050402132f205b34,0x2df5b1f51fc0f42f,0xf0c13df7b050107d,0x00b400b240106040,0xdf043d02b07162f4,0x0b4a4f204012ba53,0x1fd0f0402b040d0f,0x90b5440f6b2962f6,0x2400bfb1b0bfb6b2,0xf10b22f240f0b4cf,0x010574df41f3b460,0xdf440f24505b3202,0xfb8ab4df440f0ad4,0x2400b4009f0b1b0b,0xf32ffb281f40b11f,0x315df40f001f0b71,0x040f920205b32020,0xfb0240f02fb03b02,0x02be56df08010402,0x40403b0a85df3b09,0xb341b040403b0b6f,0x24050103d0501b05,0xf20281f4284816df,0x20b403d21023b403,0x50809070d0f0b20b,0xb01b0a01b01b03b0,0x1f03b0508415df01,0xf271f0509b515df5,0x0f01b6f03d42f060,0x2012188b1cb4529d,0x040f981913030c6f,0x01b0901240f0506b,0x0bfb1b0b10511b01,0x120b0502b080901b,0xd1df01c3b1df01b0,0xfd6f27f82f1d1dfa,0xf03c7af33f0303d1,0x19f37fe1fcafe01d,0x13f29f0fd0303c4f,0xff6f44f33fe4f17f,0x07f0fda80df39f92,0x5d4f72fe0fe6fb4f,0x0393505c1f23f050,0xc28f31b3448f26f3,0x05b212df083434b3,0x9f05ff4f5b05b03c,0x33c30f12df30a2f4,0x1243f521df0fd030,0xdb6eb3c0852df480,0x4050303c33c5c0c6,0x2c2f63f449f74feb,0xeb3c07cf3cd6f15f,0x3c9bc2f63f5cf74f,0x0474f88f3c06f0df,0xf74f253f3c53c03c,0x9f59f74f274f42b2,0xd070303cd5f072f1,0x307070208d2df70f,0xdf583f040307405b,0x3f0702079d2dfaa0,0xd537f0df53c38f58,0x5030213715baf05f,0x36f3c4b3c9b4bc0f,0xc03c5103c038f0df,0x03067f4b101379f3,0xc10d4bb4facf0701,0x0f1f4b3c9cf8af13,0x130467f4b5105103,0xf0eb023035ff1f4b,0x89f30303c03c1f93,0x5050503c00d0b2f1,0x2a3fc3f5f0df0fd0,0x0424df49b3f35f01,0xab8b8fb6bfb9fb94,0x450403043134045c,0x2fd3f4a2f12f45c7,0x5c0fcf40d1f55f1e,0x97f12f4a9fb9fdcf,0xfb7f1b04dfe2fd3f,0x13c09cf9f0df1088,0xf1510101510712f0,0x53f3cb7f13c79f65,0x112ffb99f87f112f,0xfa7f12f1471712f4,0x044af34f0a0d4fc4,0x045c010674df503c,0xf03070304505b304,227]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Jj,Jw,Jc,Jd,Jb,Je,Ja],[Jj,Ji,Jc,Jd,Jb,Jf,Je,Ja],[Jj,Ji,Jc,Jd,Jb,Je,Ja],[Jj,Qc,Jc,Jd,Jb,Je,Ja],[Jj,JD,Jc,Jd,Jb,Jf,Je,Ja],[Jj,JD,Jc,Jd,Jb,Je,Ja],[Jj,QB,Jc,Jd,Jb,Je,Ja],[Jj,Jc,KG,Jd,Jb,Je,Ja],[Jj,Jc,Jd,Jq,Jb,Je,Ja],[Jj,Jc,Jd,JK,Jb,Je,Ja],[Jj,Jc,Jd,Jv,Jb,Jf,Je,Ja],[Jj,Jc,Jd,Jv,Jb,Je,Ja],[Jj,Jc,Jd,K6,Jb,Je,Ja],[Jj,Jc,Jd,Jb,QH,Je,Ja],[Jj,Jc,Jd,Jb,Jr,Jf,Je,Ja],[Jj,Jc,Jd,Jb,Jr,Je,Ja],[Jj,Jc,Jd,Jb,Jy,Je,Ja],[Jj,Jc,Jd,Jb,Jf,Ja,Jm],[Jj,Jc,Jd,Jb,QK,Je,Ja],[Jj,Jc,Jd,Jb,J2,Je,Ja],[Jj,Jc,Jd,Jb,K9,Je,Ja],[Jj,Jc,Jd,Jb,KJ,Je,Ja],[Jj,Jc,Jd,Jb,Je,Ja],[Jj,Jc,Jd,Jb,Je,Ja,Kg],[Jj,Jc,Jd,Jb,Je,Ja,JR],[Jj,Jc,Jd,Jb,Je,Ja,JE],[Jj,Jc,Jd,Jb,Je,Ja,Jg],[Jj,Jc,Jd,Jb,Je,Jg],[Jj,Jc,Jd,Jb,Ja,Jm],[4289396650,Jc,Jd,Jb,Jf,Je,Ja],[4293984240,Jc,Jd,Jb,Jf,Je,Ja],[Jh,Qw,Jc,Jd,Jb,Jf,Ja],[Jh,JN,Jc,Jd,Jb,Jf,Ja],[Jh,Kk,Jc,Jd,Jb,Jf,Ja],[Jh,Jt,Jc,Jd,Jb,Jf,Je,Ja],[Jh,Jt,Jc,Jd,Jb,Jf,Ja],[Jh,JP,Jc,Jd,Jb,Jf,Ja],[Jh,Jx,Jc,Jd,Jb,Jf,Je,Ja],[Jh,Jx,Jc,Jd,Jb,Jf,Ja],[Jh,JC,Jc,Jd,Jb,Jf,Ja],[Jh,Js,Jc,Jd,Jb,Jf,Ja],[Jh,JU,Jc,Jd,Jb,Jf,Ja],[Jh,Jz,Jc,Jd,Jb,Jf,Ja],[Jh,Jl,Jc,Jd,Jb,Jf,Je,Ja],[Jh,Jl,Jc,Jd,Jb,Jf,Ja],[Jh,QA,Jc,Jd,Jb,Jf,Ja],[Jh,Jw,Jc,Jd,Jb,Jf,Je,Ja],[Jh,Jw,Jc,Jd,Jb,Jf,Ja],[Jh,Ji,Jc,Jd,Jb,Jf,Je,Ja],[Jh,Ji,Jc,Jd,Jb,Jf,Ja],[Jh,Qb,Jc,Jd,Jb,Jf,Ja],[Jh,JD,Jc,Jd,Jb,Jf,Je,Ja],[Jh,JD,Jc,Jd,Jb,Jf,Ja],[Jh,Qd,Jc,Jd,Jb,Jf,Ja],[Jh,Jc,JY,Jd,Jb,Jf,Ja],[Jh,Jc,Jd,Jq,Jb,Jf,Ja],[Jh,Jc,Jd,JF,Jb,Jf,Ja],[Jh,Jc,Jd,Jv,Jb,Jf,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1572) (nx := stop_x_7) (decHints stop_P 1499 [0x10774df8d0df576f,0x509af505e3f045c0,0x55af05fd4e0dffaf,0x253c503099f75f41,0x43c01e4df43c5030,0xdf0c6bb6fb8bb4df,0x040303c33c5c0821,0xf2f4f4f70ffb4745,0x3c82f9d0df43f04f,0x7f70ffb91f3c03af,0xdf24f3c9b04ff2fe,0x3c03c3d2f3c4b921,0xb75fb5fa5f3c53c0,0xfa3ff7ffb89f70ff,0x1af70ff3f7474770,0x9f511df0a0e6fe1f,0x070c0615df3c03cd,0xf030c03c7405b307,0xc0715dfde0df3c14,0xf50f5f3c9b14f070,0xc50af05fdc9f911d,0x4b3c4b50302587f3,0xa11df3c4b9b305df,0x0a9f3c5403c03ecf,0x3fc5f07040304b3c,0x91f7a15df4b3c4b1,0x1df2af44b4013b9f,0x5103c030dcf6cf12,0x9fee0df07010304b,0x5fa5f403c4b0d4b2,0xfa21df4b3c401306,0x25f421dfbf0df4c3,0x01030510510309cf,0x0403c0bf07faaf01,0x0208e5dffb40fd03,0xf05030405b30400b,0x09e5dfc01df50406,0xc711df51506f0404,0x3250221df5030453,0x01df230547f05fd5,0xdf4c5df4c5df4b52,0x11df43c48c5df7c5,0x304b40703dcf73c8,0x16f0704030570540,0xf4c5df4c5df4be4f,0x73c121df43c4ce5d,0x02304b402039c0df,0x17f78f0520540302,0xb8716df40494045c,0x104b0dfeb0eb4cb8,0x05f02f4050301343,0x27fb11df12bf1bf4,0x11df40121df1045c,0xf2bf1bfc11df02f6,0x2fb7f7b5f3c1236d,0xf1e5f4b2102fb7fd,0xcfbcf2b0df20421d,0x046f202f43c102fc,0x2f1510101510102f,0x0d4be0f37f021df0,0x421df13c7a21df4b,0xf1ff1f4b13e9f73c,0xdf05105103010230,0x5df08915df23f321,0x11df9d0df5c5dfbe,0x4383a030355f15fb,0x6c5df73f001df34b,0x2f3f0a34bf9f33c4,0xf305df90f03033c1,0xf5cfc11dfe7f7c5d,0x3c4ba4b303030397,0x5fd4b505fdd2f88f,0xf0503c04090ffd50,0x03c012f7f6a0dfda,0x621df8cf801dfc7f,0xd7f4d0df08f03c07,0x5df05201df45f04b,0xf8c5dfce5df09ba1,0x3f14fd3f63f1bff2,0x04b95f85f18fa3ce,0xf58feaf83f06f77f,0xf4ba4b33f0a57f69,0x0a4bae2fc2f2bf04,0x0a16f78fc5fee0df,0x9f021df1afacfaaf,0xf321df0fd505a7f5,0xd505fdb3f621df93,0x5df01b03c93c90ff,0x8090a0933c704b1c,0x3a1b30404b0504b0,0xf31ccc1dfdd1df30,0xdf031df3031c6b1d,0x1dff21dfd21df131,0xf03031c30022dfe2,0x2dfdb8012531df44,0x00f8246db00f8095,0xdb850801c31c03db,0x9fd31dfdb8db00f8,0xb00f1c0141df1c81,0xdf1c8931dfa31dfd,0x01c01c3f8f1c0db1,0xb31df2731df1c51c,0xfd21df831df631df,0x072fd6fe31dfc31d,0x01c7b1df02b572df,0xdf0441df2541df03,0x8b80db0710ec5e21,0x5fc0db030db03038,0x41df10bd2df051df,0x51c8b1df5fc0db09,0xf053f1dfa53eb1df,0x13012841df15bc1d,0xc2b1c82bb1f50302,0x01c03fb1dfed1df1,0x1080351df1c01c51,0xdf0101030251df2b,0xdf11c14c2bb4f451,0x030a8f2b1c3bf9b1,0x51df251df2b51051,0x551dfa8f2b130126,0x3dfc1f98f0101030,0x1df30301c0302b59,0x501c04c0631df1d5,0xfbb1df4f1df05050,0x51df012e51dff51d,0xc97c97c524df77c5,0x7cdb814ab477c6b7,0xb7c5057c6d7c0308,0x8b6d7c661df8bdb8,0x7c6dc4f471df8b6d,0x1dfb8f8b0e71df8b,0xdfc61df7c861df67,0x16dd61dfe61dfb61,0x3bf0c1df10f8fc8f,0x1df313f61df011c0,0x71df151010151096,0xdf1cc8f11c351df7,0x1df761df7b1c1731,0x61df17b17b17b156,0xdf441dff21df4bfa,0x571df371df41f271,0xdffd1df0a0d4fd1f,0x8b801c011c11c7a1,0x3034a1dfdb503b20,0xd0308b38b381df80,0x208b974dfd81df58,0x01c1df508d0581df,0xf1dfa5a1df0e1df5,0x2481df1c157bf055,0x30251c5030561df1,0x8bb8bb2e4df8bb50,0xbb8bb4647bbcb4df,0x01c31c0308baf1df,0xbb381df8db8bb508,0xc8e1fc91dfbb8bb8,0xbbe91df1c06a1df1,0x1df691df191dfd8f,0xbbf1df4c1df1c859,0x51c01c01c356f1c2,0x81df0a1dff91df1c,0x1df651df391dfbb4,0xfe51dfe8fd51df79,0x41df031df891df5b,0x41df01fa91df6bf5,0xd91dfb91df491df8,0xf4df0531dfe6f82f,0xf71df3e1df0a02b1,0x809f4df2088d801c,0x1df850303c71dfdb,0x4b1df1c803058366,0x1c80ba1df20b15df,0x71df7e1df505c1df,0xc5181df056f1dfad,0xb5030251c0761df1,0xf8e1df1c2b82b1c2,0x1c2b58b01c03b71d,0xf0302b8b080861df,0x2fda1df941dfca1d,0x2b8dc15df2b1c2b9,0x671df11c1e91df1c,0xf2a1df2b8b01c030,0xff31dffe1df13a1d,0x1df8a1df0b8f041d,0x1c0c21dfb21df39a,0xb1df01010302b510,0xf1c01c2b4c2bf6f5,0x030771df11c1f91d,0xdfcf1df2b1c8b01c,0xdf13c1df2c1dff51,0x3bf341df241df2f1,0xf010103051051030,0xf01c2e1df07f6c1d,0x61df831df7c1df5b,0x0fc50bc18c1df03a,0x0303130588b800b2,3959751429]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Jh,Jc,Jd,Jv,Jb,Jf,Ja],[Jh,Jc,Jd,JV,Jb,Jf,Ja],[Jh,Jc,Jd,Jb,KC,Jf,Ja],[Jh,Jc,Jd,Jb,Jr,Jf,Je,Ja],[Jh,Jc,Jd,Jb,Jr,Jf,Ja],[Jh,Jc,Jd,Jb,Jy,Jf,Ja],[Jh,Jc,Jd,Jb,KQ,Jf,Ja],[Jh,Jc,Jd,Jb,Q0,Jf,Ja],[Jh,Jc,Jd,Jb,Jf,Kj,Ja],[Jh,Jc,Jd,Jb,Jf,QK,Ja],[Jh,Jc,Jd,Jb,Jf,Kq,Ja],[Jh,Jc,Jd,Jb,Jf,J2,Ja],[Jh,Jc,Jd,Jb,Jf,Ja],[Jh,Jc,Jd,Jb,Jf,Ja,Kg],[Jh,Jc,Jd,Jb,Jf,Ja,JR],[Jh,Jc,Jd,Jb,Jf,Ja,JE],[Jh,Jc,Jd,Jb,Jf,Ja,Jg],[Jh,Jc,Jd,Jb,Je,Ja,Jg],[Jh,Jc,Jd,Jb,Ja,Jg],[0x0000f0f0f0f0f0f0,Jc,Jd,Jb,Jf,Je,Ja],[QN,Jc,Jd,Jb,Je,Ja],[0x0030003000300030,Js,Jc,Jd,Jb,Jf,Je,Ja],[Qw,Jx,Jc,Jd,Jb,Jf,Je,Ja],[Qw,Js,Jc,Jd,Jb,Jf,Je,Ja],[Qw,Jc,Jd,Jv,Jb,Jf,Je,Ja],[Qw,Jc,Jd,Jb,Jy,Jf,Je,Ja],[0x00ee00ee00ee00ee,Jc,Jd,Jq,Jb,Jf,Je,Ja],[JN,Jt,Jc,Jd,Jb,Jf,Je,Ja],[JN,JP,Jc,Jd,Jb,Je,Ja],[JN,Jx,Jc,Jd,Jb,Jf,Je,Ja],[JN,JC,Jc,Jd,Jb,Jf,Je,Ja],[JN,Js,Jc,Jd,Jb,Jf,Je,Ja],[JN,Jl,Jc,Jd,Jb,Jf,Je,Ja],[JN,Jw,Jc,Jd,Jb,Jf,Je,Ja],[JN,Ji,Jc,Jd,Jb,Jf,Je,Ja],[JN,JD,Jc,Jd,Jb,Jf,Je,Ja],[JN,Jc,Jd,Jq,Jb,Jf,Je,Ja],[JN,Jc,Jd,Jv,Jb,Jf,Je,Ja],[JN,Jc,Jd,Jb,Jr,Jf,Je,Ja],[JN,Jc,Jd,Jb,Jy,Jf,Je,Ja],[0x00f000f0f0f0f0f0,Jc,Jd,Jb,Jf,Je,Ja],[Vk,Jc,Jd,Jb,Jr,Jf,Je,Ja],[0x00fc00fc00fc00fc,Jc,Jd,Jb,Jy,Jf,Je,Ja],[JJ,Jt,Jc,Jd,Jb,Jf,Je,Ja],[JJ,Jx,Jc,Jd,Jb,Jf,Je,Ja],[JJ,Jl,Jc,Jd,Jb,Jf,Je,Ja],[JJ,Jw,Jc,Jd,Jb,Jf,Je,Ja],[JJ,Ji,Jc,Jd,Jb,Jf,Je,Ja],[JJ,Qb,Jc,Jd,Jb,Je,Ja],[JJ,JD,Jc,Jd,Jb,Jf,Je,Ja],[JJ,Jc,Jd,JF,Jb,Je,Ja],[JJ,Jc,Jd,Jv,Jb,Jf,Je,Ja],[JJ,Jc,Jd,Jb,Jr,Jf,Je,Ja],[Qh,Jc,Jd,Jb,Jf,Ja],[Kk,Jt,Jc,Jd,Jb,Jf,Je,Ja],[Kk,JC,Jc,Jd,Jb,Jf,Je,Ja],[Kk,Js,Jc,Jd,Jb,Jf,Je,Ja],[Kk,Jl,Jc,Jd,Jb,Jf,Je,Ja],[Kk,Ji,Jc,Jd,Jb,Jf,Je,Ja],[Kk,Jc,Jd,Jq,Jb,Jf,Je,Ja],[Kk,Jc,Jd,Jb,Jr,Jf,Je,Ja],[Kk,Jc,Jd,Jb,Jy,Jf,Je,Ja],[XL,Jc,Jd,Jb,Jf,Je,Ja],[0x0505050500000000,Jc,Jd,Jb,Jf,Je,Ja],[Jt,Js,Jc,Jd,Jb,Jf,Je,Ja],[Jt,JU,Jc,Jd,Jb,Jf,Je,Ja],[Jt,J8,Jc,Jd,Jb,Jf,Je,Ja],[Jt,Jz,Jc,Jd,Jb,Jf,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1572) (nx := stop_x_7) (decHints stop_P 1440 [0xd1df50ca1df1076f,0xec0ec1df20de5dfb,0x0126bf51c5e1df51,0xdfa532500f1df503,0xdf0305641df057f1,0xeb5dfeb5df2b5fc1,0x1ce81df2becfb5df,0x8f361df1c6e1dfdb,0x030b61dfdb191dfb,0xf0302b581dfba1df,0xc1df0305db05ec1d,0x2ba80df0d1df0dbe,0x8f2bfceb5dfeb5df,0xf21c1a1dfc61df2d,0xa71df971df1cfe1d,0xf02020302b202030,0xf231df3ac1df9c1d,0xcd1df0520520331d,0x8b9d99ddb9d8b39f,0x9d8bdb814cb616df,0x08b30dbbdb51df8b,0xe1df8bbd8b059dbd,0xdf10db9d8bbd37fd,0xae1df4e1df8b0fe1,0x10a1df1c1bd9e1df,0x211c11cc8f56fc8f,0xf202f1df1ab1df2b,0x21c51dfa51df951d,0xdf131df27c1df1c1,0x15101431df3101e1,0xee1dfce1df151010,0xf1df2b4c2be0f27f,0x2f1df11c12391dfc,0xa8f2b130081df11c,0x1051030101030a8f,0x2491df0a23f8bf05,0xf591df90f03031c1,0x03d61df931df9e1d,0x91dffb5dfc15df03,0xe61dfa31dfae1df6,0x3031c11c11c30303,0x1791df741dfdc1df,0x891df303030b31df,0x1df281df31c34bf2,0x6ff8f1c2ba2b308c,0xf05050302b505035,0x501c011c11c90f44,0x12e8fa41df3d1df0,0xdf4d1df681df01c0,0xc0271df2a91dfb41,0x81df781dfea1df01,0x05fc1df061df02b8,0xfc31dfce1dfb91df,0xdf0b1df01c03371d,0x161df02bb81df981,0x41df7d1df5d1df03,0x9bd15df33fe41dfc,0xc91df0c5dfee5df0,0x3471dfd31dfde1df,0xfda1df5b1df0a030,0x6c1df0a0d1dfcd1d,0xfee1dfd91df451df,0xa1df505571dfe31d,0x81dfa81df01b1dff,0x61dfcb1df98f8bfc,0xf38d1df6d1df5052,0x933f90ff41dfd41d,0xf2bfda4b33b32b83,0xdfdf1df002dfff1d,0x02bfd5052b505ef1,0x73434b3430b53df1,0x92df71b3053fd2df,0xf23749c734b73737,0xdf41123dffb3863d,0x43434343943df653,0x5dfdb5df453fe5df,0x7349c434b43bc32a,0x5df71b3f56df4b73,0x373436df0b31b33a,0x73943434b4344b34,0xb06eb7476eba52df,0xe2df4bad21df6463,0x502dfa1b300b4b70,0x1dfa1b32023b4b34,0xc734b1b3730370e2,0xdf683e13df7b3749,0x75b0b437434b8713,0x4b343b53df4b44b3,0xb90b9ab6bab32343,0xb0b30b7470bfb6b0,0xdf0b4ab3b74700b4,0xb39353a74df45f21,0x69c434b3b33b3036,0x4df404344b483204,0x702df0b74760b8db,0x4402df064b0b30b3,0xdf68031df0b463b7,0x73038ff4df653e15,0xb39370749c734b63,0xdf0c3932b066df36,0x433b33b3433b3885,0x0b3453b5df304b43,0xdfeb7370479c434b,0x2dfeb3eb747cb806,0xb4cb1b0602dfcb30,0x3930b734b7131dfc,0xcb4cb045c33b34b8,0xdfcb9802dfeb3eb4,0x7431dfcb4cb93902,0x400f34b34b0b734b,0x42df6db00f800f5b,0x00f34083db00f629,0x6db0c6db6312df06,0xb0710505b500f49f,0x030db05b368b65b1,0x7c8b9ab5b7ab5bdb,0x67cdb1ff3df8b0b7,0x12df08bab7c08bab,0xabb02df8bdb8b7c1,0x505b57ca2fab8b0b,0x12dfdb8b5b205b90,0x8b08be02df605b30,0x47bb8bb5b685b030,0x2dfbb9a4dfaa4df6,0x9bf06bb363688b51,0xb0bbbe02df6db6bb,0xd02df805bbbf4f6b,0x085b805b85b0804c,0xb05b3c02dfdb65b2,0x05b030603b02df88,0x05b55b10a030a3b8,0x4308b68b65b25b45,0xd8b0db0430db05b3,0xdfcb5b8bcb9cbdb9,0x2df8b9d8bdb61a26,0x2dfcb9dcb0dbcba0,0xba2b8b05fcb8b041,0x612df912df812df2,0xf4b5054b5054babf,0x9b2602320232a12d,0x42126264842df682,0x1819b07183083082,0x03101615607b212b,0x12b14c10d01b0103,0xb4719ab019315eb0,0x1ef3dfab6db04dfa,0x606360681ab21ab6,0xf6869b6470b694df,0x6106e12df1646a4d,0x43f62126c12df560,0x01010903093531df,0x10c12df12b14c10d,0xcb9cb21012d12df0,0x6dfcbbd236dfcb01,0x41cbb12df2012192,0xb14c10d01b0301b1,0xb5a1b4d585950212,0x37122df4d52b5a54,0xfd45df95051b01b1,0xb5a54b5a1b2b166d,0x3b41b13beb91b152,0x23b41b18cad1b58b,0x33b02428c23beb8c,0x8eb4010370c03b32,0x42a42df4142dfdb4,0x631dfcbfdbfbbf0c,0xb81084b3dbdd0838,0xdfdd0bdddbdd246d,0x0f00fb2f332df232,0xa3df21f20f520f02,0x42df6220f2030328,0xdf00f282e32df42d,0x0232dfbbf220ff32]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[Jt,Jl,Jd,Jb,Jf,Je,Ja],[Jt,Jc,Jd,JF,Jb,Jf,Je,Ja],[Jt,Jc,Jd,JK,Jb,Jf,Je,Ja],[Jt,Jc,Jd,Jv,Jb,Jf,Je,Ja],[Jt,Jc,Jd,Jb,KP,Jf,Je,Ja],[Jt,Jc,Jd,Jb,KQ,Jf,Je,Ja],[Jt,Jc,Jd,Jb,Jf,Kq,Je,Ja],[Jt,Jc,Jd,Jb,Jf,K9,Je,Ja],[Jt,Jc,Jd,Jb,Jf,Je,Ja,JR],[Jt,Jc,Jd,Jb,Jf,Je,Ja,Jg],[Jt,Jc,Jd,Jb,Jf,Ja,Jm],[Jt,Jc,Jd,Jb,Je,Ja,Jg],[VD,Jc,Jd,Jv,Jb,Jf,Je,Ja],[Kl,Jc,Jd,Jq,Jb,Jf,Je,Ja],[Kl,Jc,Jd,Jb,Jf,Je,Ja],[JP,Jx,Jc,Jd,Jf,Je,Ja],[JP,Jl,Jc,Jd,Jb,Jf,Je,Ja],[JP,Jw,Jc,Jd,Jb,Jf,Je,Ja],[JP,Ji,Jc,Jd,Jb,Jf,Je,Ja],[JP,JD,Jc,Jd,Jb,Jf,Je,Ja],[JP,Jc,Jd,Jv,Jb,Jf,Je,Ja],[JP,Jc,Jd,Jv,Jf,Je,Ja],[JP,Jc,Jd,Jb,Jf,Ja,Jm],[JP,Jc,Jd,Jb,Je,Ja,Jg],[Kb,Jc,Jd,Jv,Jb,Jf,Je,Ja],[Kb,Jc,Jd,Jv,Jb,Je,Ja],[Kb,Jc,Jd,Jb,Je,Ja],[Vm,Jc,Jd,Jb,Jf,Je,Ja],[KD,Jl,Jc,Jd,Jb,Jf,Je,Ja],[KD,Jw,Jc,Jd,Jb,Jf,Je,Ja],[KD,Ji,Jc,Jd,Jb,Jf,Je,Ja],[KD,JD,Jc,Jd,Jb,Jf,Je,Ja],[KD,Jc,Jd,Jv,Jb,Jf,Je,Ja],[KD,Jc,Jd,Jb,Je,Ja,Jg],[Kh,Jc,Jd,Jv,Jb,Jf,Je,Ja],[Kh,Jc,Jd,Jv,Jb,Jf,Ja],[Kh,Jc,Jd,Jb,Jf,Ja],[Jx,JC,Jc,Jd,Jb,Jf,Je,Ja],[Jx,Js,Jc,Jd,Jb,Jf,Je,Ja],[Jx,JU,Jc,Jd,Jb,Jf,Je,Ja],[Jx,J8,Jc,Jd,Jb,Jf,Je,Ja],[Jx,Jl,Jc,Jd,Jb,Jf,Je,Ja],[Jx,QA,Jc,Jd,Jb,Jf,Je,Ja],[Jx,Qa,Jc,Jd,Jb,Jf,Je,Ja],[Jx,Ji,Jc,Jd,Jb,Jf,Je,Ja],[Jx,Vp,Jc,Jd,Jb,Jf,Je,Ja],[Jx,Qb,Jc,Jd,Jb,Jf,Je,Ja],[Jx,Qc,Jc,Jd,Jb,Jf,Je,Ja],[Jx,Jc,Kz,Jd,Jb,Jf,Je,Ja],[Jx,Jc,Jd,KX,Jb,Jf,Je,Ja],[Jx,Jc,Jd,Jq,Jb,Jf,Je,Ja],[Jx,Jc,Jd,JF,Jb,Jf,Je,Ja],[Jx,Jc,Jd,JF,Jf,Je,Ja],[Jx,Jc,Jd,Kn,Jb,Jf,Je,Ja],[Jx,Jc,Jd,Kn,Jb,Je,Ja],[Jx,Jc,Jd,JK,Jb,Jf,Je,Ja],[Jx,Jc,Jd,Ko,Jb,Jf,Je,Ja],[Jx,Jc,Jd,Ko,Jb,Jf,Ja],[Jx,Jc,Jd,Jv,Jb,Jf,Je],[Jx,Jc,Jd,Jb,KP,Jf,Je,Ja],[Jx,Jc,Jd,Jb,Jf,Kf,Je,Ja],[Jx,Jc,Jd,Jb,Jf,QK,Je,Ja],[Jx,Jc,Jd,Jb,Jf,Kq,Je,Ja],[Jx,Jc,Jd,Jb,Jf,Je,Ja],[Jx,Jc,Jd,Jb,Jf,Je,Ja,Kg],[Jx,Jc,Jd,Jb,Jf,Je,Ja,JR],[Jx,Jc,Jd,Jb,Jf,Je,Ja,Jg],[Jx,Jc,Jd,Jb,Jf,V1,Ja],[Jx,Jc,Jd,Jb,Jf,Ja,Jm],[Jx,Jc,Jd,Jb,Kf,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1572) (nx := stop_x_7) (decHints stop_P 1546 [0xfe74df7e3df1b76f,0x70b780b614dfd04d,0x2f832df1b20beb74,0xb32df932df4db842,0x31dfdba32df8253f,0xf4073b806dfeb3b7,0xb42b42df3beb832d,0x831df3b4242df3b1,0x3b400f4084bd800f,0x342df41b3b2c42df,0xbc23b3816df24db8,0xf3b8c22dfe42df42,0x2b8388b0c242d22d,0x4646dbeb4064b838,0x753b3633b040cdb6,0x12dfdb4843c24203,0x064b432340eb6266,0x60c6260c6eb6fb61,0x200f8380328b31df,0x1df24f42df262821,0x0f203032cc261cdf,0xa0f21cf5df2a0f0a,0x2db624621b442df2,0xb9b39bcb60e45df6,0xf206df69b09b5064,0xdbf62c32df68932d,0x632df432df621f62,0xb62642df642242df,0x4c31dfc2f63f6261,0x080838bd80f45df8,0xb82cbf62a32df858,0x9f15f052df628263,0xf9b0055df9b81c85,0x9b59b09b09b3236d,0x2dfb32df306df9b0,0x6042df2332df62d3,0x2342df732df532df,0x22df26742df542df,0x31dfd31df052df6e,0xc13b491c2f3c63fe,0x452df652df41bc5b,0xf6b49141552df3b8,0xd90c10dd4cc48421,0x2df0c162df70c3bd,0xb454f120c4dd49b5,0xb21f81b21f241df3,0x1b01b01b31b01b31,0xf974dd41b91b21f5,0xf4db3b4d52df1b21,0xf3b225f062dfe52d,0xa1b3b341dfdbf52d,0x084df5c01ba1b070,0x04df4df3df8b46d4,0xb21bfb2040345c10,0x41df362df462df7f,0x06b09050184df454,0x4705ba2844df08d4,0xdfbb484025df0c02,0xf4a4dfba4df0c3a4,0x71bfb2040340a62d,0x41dfebf662df7fb4,0x005df750125df285,0x405ba2ef4df08708,0x42b5df0ec4314027,0x040301b020405ba2,0x8225df01b05bafbf,0xf2ebf1f5df04c030,0xa09b325df0a0362d,0x62df2662df0f5df0,0x0314962df862df04,0x405b5272df40400b,0x40a272df50405040,0x52dff62df51500b0,0xb55b250172df53b4,0x0b5b62df05372df5,0xd62df4ba4be62df5,0x0c62dfc22df072df,0x050505b04b50505b,0xb8491b641df472df,0xb0c5431ba0255df1,0xba3672df1b932a91,0x8741df73fa772df1,0xb77c3b70b8b77c3b,0x0b7972df3b78b200,0x6b09050284df257c,0xd7028b0208d0a202,0xdfbb3b70bbb7bb86,0x0b20b1b0b2087b72,0x525df80bb8a72df7,0xa20a202105df8050,0x0a23b0303b0278b0,0xb625df02ec00b0ec,0x0972df2a72df0309,0x09c0b3b00b80b10a,0x0bec03b050b5b5ec,0x54552dff72df5150,0x82df9c50250182df,0x72df0405b62df052,0x82dfd72df2ba2b5e,0x509c0c72dfd22df0,0x82df050509c02b50,0x1815023df18247f3,0xf72b613df18813df,0xb377b2b1814b313d,0xfeb31b4d107b7377,0x0eb12b14c14be43d,0x7105b37030202723,0x405e92df292df0fc,0xf1db0db105b31030,0xf504df71916ba84d,0x719f3df8b16d7f3d,0x05f74df101721030,0x281040107105ba71,0x010db10fc0adb108,0x4df71b48925df704,0x8a94df2b4df70b89,0x6a2df174c94dfbb7,0x27d82df1010374d7,0xc82df32fa82df77b,0x715159841dfb82df,0xd4df181d4df4d4df,0x1374d7a2df3d4df2,0xaeb705f15df70172,0x982df0fceb1d405b,0x25df7040105f92df,0x1d3b0fc0adb07054,0x1507fc50a2df0db0,0xf3ba25dff25df718,0x11b1b25df8b1d25d,0xdfa55dfeb3517137,0x755df01855df3655,0x4d6b191eb13eb7b1,0x85df151915122df1,0x14c14b1695df3131,0x92df175bd82df12b,0x101303011b492df3,0x0eb7405ba1b30714,0x2df7307592df0402,0x05307592df05ba69,0xb01b07405b5f95df,0x5df1d4dfa25df501,0xdf5b1baf95df5065,0x15b715e95df050a5,0xb3084851b501b0eb,0x2dfdb7101b0fc0a1,0x2d4df8b50db030a8,0xfc07101bfc09c530,0x4dfb25df501b01b0,0xdf9c1bfc0755df3d,0x071015e95df05ba5,0xba51b0501b1eb017,0xf1b51b50bfb3b411,0x5b30307db0b4592d,0x5370571d070eb740,0xfeb759c53f95df5b,0x14b13731b01b692d,0x1d749c137a5df135,0x5b3031341b892df7,0x1b4d85950fb01010,0x1b137152b5fc4b5a,0x5d5df105b31501b0,0xf3a2df02992df040,0x02013d505b311a2d,0x5b306c25df52a2df,0x2df075038e5df050,0x82df04d782df01f8,0x2c92dfa92df05035,0xd25df501d83f01b0,0x5df5b5a53855df58,0x5b1b137152bfc50a,0x955df58e25df531b,0x5dffc51a5df05a53,0xdf503012b82df1de,0x0fc52a2df02fc1a2,0xa2df51d1fc51f503,0xd4dff25df5fc51d4,0x54bf95df53a55df4,0x1b13715ba5df9c5a,358246904243]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[Jx,Jc,Jd,Jb,Je,Ja,Jg],[Jx,Jc,Jd,Jf,Je,Ja,JE],[Q4,Jc,Jd,Jb,Jf,Je,Ja],[Q4,Jc,Jd,Jb,Jf,Je,Ja,Kg],[Qx,Jc,Jd,Jb,Jf,Je,Ja],[Qx,Jc,Jd,Jb,Jf,Je,Ja,JR],[Jp,Jc,Jd,Jb,Jf,Je,Ja],[Jp,Jc,Jd,Jb,Je,Ja,Jg],[Jp,Jc,Jd,Jf,Je,Ja],[Jp,Jc,Jd,Je,Ja,Jg],[VF,Jc,Jd,Jb,Jf,Je,Ja],[Xb,Jc,Jd,Jb,Jf,Je,Ja],[Kr,Js,Jc,Jd,Jb,Jf,Je,Ja],[Kr,Jc,Jd,Jb,Jf,Je,Ja],[XT,Jc,Jd,Jb,Jf,Je,Ja],[XW,Js,Jc,Jd,Jb,Jf,Je,Ja],[JC,Js,Jc,Jb,Jf,Je,Ja],[JC,Jl,Jd,Jb,Jf,Je,Ja],[JC,Jc,Jd,Jv,Jb,Jf,Je,Ja],[JC,Jc,Jd,Jb,Jf,J2,Je,Ja],[JC,Jc,Jd,Jb,Jf,Je,Ja,JE],[JC,Jc,Jd,Jb,Jf,Je,Ja,Jg],[JC,Jc,Jd,Jb,Jf,Ja,Jm],[JC,Jc,Jd,Jb,Je,Ja,Jg],[JC,Jd,Jb,Jf,Je,Ja,Kg],[Xc,Js,Jc,Jd,Jb,Jf,Je,Ja],[Xc,Jc,Jd,Jb,Jf,Je,Ja],[Js,Jz,Jc,Jb,Jf,Je,Ja],[Js,Jl,Jc,Jd,Jb,Jf,Je,Ja],[Js,Jw,Jc,Jd,Jb,Jf,Je,Ja],[Js,Yf,Jc,Jd,Jb,Jf,Je,Ja],[Js,Ji,Jc,Jd,Jb,Jf,Je,Ja],[Js,JD,Jc,Jd,Jb,Jf,Je,Ja],[Js,Jc,KB,Jd,Jb,Jf,Je,Ja],[Js,Jc,Jd,J0,Jb,Jf,Je,Ja],[Js,Jc,Jd,Jv,Jb,Jf,Je,Ja],[Js,Jc,Jd,Jb,Jr,Jf,Je,Ja],[Js,Jc,Jd,Jb,Jf,0xff30ff30ff30ff30,Je,Ja],[Js,Jc,Jd,Jb,Jf,QK,Je,Ja],[Js,Jc,Jd,Jb,Jf,J2,Je,Ja],[Js,Jc,Jd,Jb,Jf,Je,Ja,Qv],[Js,Jc,Jd,Jb,Jf,Je,Ja,Kg],[Js,Jc,Jd,Jb,Jf,Je,Ja,JE],[Js,Jc,Jd,Jb,Jf,Je,Ja,Jg],[Js,Jc,Jd,Jb,Jf,Ja,Jm],[Js,Jc,Jd,Jb,Je,Ja,Jg],[Js,Jc,Jd,Jf,Je,Ja,JE],[Js,Jc,Jb,Jy,Jf,Je,Ja],[Jn,Jc,Jd,Jb,Jr,Jf,Je,Ja],[Jn,Jc,Jd,Jb,Jf,Je,Ja],[Jn,Jc,Jb,Jr,Jf,Je,Ja],[Jn,Jc,Jb,Jf,Je,Ja],[JU,Jz,Jc,Jb,Jf,Je,Ja],[JU,Jl,Jc,Jd,Jb,Jf,Je,Ja],[JU,Jw,Jc,Jd,Jb,Jf,Je,Ja],[JU,Ji,Jc,Jd,Jb,Jf,Je,Ja],[JU,JD,Jc,Jd,Jb,Jf,Je,Ja],[JU,Jc,Jd,Jv,Jb,Jf,Je,Ja],[JU,Jc,Jd,Jb,Jr,Jf,Je,Ja],[JU,Jc,Jd,Jb,Jf,Ja,Jm],[JU,Jc,Jd,Jb,Je,Ja,Jg],[Xe,Jc,Jd,Jb,Jf,Je,Ja],[X1,Jc,Jd,Jb,Jf,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1572) (nx := stop_x_7) (decHints stop_P 1628 [0x55df59b035df576f,0xe5df5ca5df05a53b,0x3012c82df19e5dfa,0x92dfe82df3a2df50,0x950df502882df100,0x2f503682df192df0,0x2df20d92dfb92df4,0x83f51d4a2df51d48,0x55df1b8491b0a050,0xb07405401b03030c,0x1b0301b09023b491,0x2df6a0df9a2df020,0x02d5df404a41df8a,0x304d81b91b040204,0xaa2df1b7b524d030,0xa2df0201b04d7b37,0x7bb41dfba2df8cfc,0x81b91b07b07b3d20,0xb1ba1ba2bf55df1b,0xf1b05c2df75201b2,0x1b0202a4b2df9b2d,0xf29c2dfa1b31b2df,0xc41df69fa1b0dc2d,0xdf2335df0c2df9b2,0x65df209bbb2dfa22,0xdfac2dfa4b522df0,0xf2fc2dfa52052aa5,0xdf8b2dfea2df6c2d,0x2dfe22df1d2dfab2,0xdf20a202a5b2df3b,0x2df2a02b2df202d2,0xffc2dfa482df20ec,0xdf1b69fd41df0d2d,0xfa33c2dfcb2df1c2,0xc2df31bbc2df9c2d,0xb2dfafa2df7c2dfd,0xe41df57fa6b2df0e,0xf822df2c2dfb22df,0xa222df4c2df3db2d,0xec2df0482dfcc2df,0xb2df8c2df00d2dfa,0xa0a7b2dffb2df030,0x5fc3090557ff41df,0x012cd2df2bfc4b5a,0x0530908dd2df0505,0x121e2df02b5a54ba,0x3df18c2e2df05050,0xf4e2df1910b4ccc5,0xcc97d9141410b41c,0xf7d9590909390939,0xb410cf0b43e2df1c,0xcf8e2df6e2df48b0,0x0b3bf8b7e2df0b19,0xb5a285df51b530f9,0x090de2df952b5a54,0xf53df1915023430f,0x0bfb87f2df10b47d,0x83dfe23df8c14141,0xb203dfd53df8c1bb,0xc74bdf2df8c13b42,0x73b4b44b303df8c4,0xf42b3b762f4103df,0xf3b167f003dfef2d,0xdfad1251df2bff2d,0x7de04df6b1b798e3,0x10101781070187d9,0xc870b70b7df2df7d,0x179fa03df803df77,0x181351df7c903df8,0x7b3034215bc2f5df,0x313410bfbbca13df,0x7012b1814b1413df,0xb4a65df37b387361,0xdf74b40b03df686f,0x75df708707073403,0xdf70c03df7870702,0x4d07503df02b0103,0x3265df3f5df9b060,0x75df609bc65df060,0x3df09b0803df9b04,0x3603df02bef2dfd0,0x2df67113dff03df0,0xdf4f5df84c804bfa,0x03df808510803365,0x1030ff2df4c10609,0x9b2bacf513df0810,0x03465df5f5df9b0d,0xd65df59b456df09b,0x3df9b0575df9ba9b,0xdf0de03df9b063a0,0xdf101030703df003,0xdfea2df0213df013,0x94b451df513df0b2,0x913df303df06b56b,0x14bf43df43163df1,0x5323df10b412b14c,0xb5a533d585951424,0xb30213b4152b5a54,0x3df0a33df15050b5,0x3e2df4a3df11b13c,0x3df10433df103030,0xf01b11b018c18c33,0xdf533df133df733d,0x303012033df2b233,0x5f833df010230301,0xd8c7d551df633df3,0x53df10bfb6b290b7,0x10b2df2df10b42bc,0x158f2dfd84df1514,0x53df42be53df13b4,0x4c14b053df343df7,0xe2df48c9142422b1,0xc23b48c21f13beb4,0xb4df4bb91cc23b28,0x794dfca4df3bfb8e,0x8c0b100b4f53dfcc,0x243dfbb033dffb24,0xf18651df0b143df4,0x303078cbe2df635d,0x3df853df28c64f02,0xb14c14b1153df3d3,0xc97f2df10c240212,0x203df13ba35dfeb8,0x01423be23dfeb2b4,0x21b12b94f15eb303,0xb253dfeb4d0333df,0xeb61f0eb12b14c14,0x5df10b433d843df1,0xdf4322b163df154b,0xf41412b14c14b353,0xebe23df1ad428421,0xb4b3434b34b413b4,0xdf323223df4134b0,0x3df4f23df14b4155,0xb32434b43672dfa4,0xf0151323df040134,0x010a33dfeb2b433d,0x23df00b04453df01,0x02b0303df555df16,0x4d200cf2704933df,0x443df08c12243df7,0x3df02b01be33df01,0x2df735df604d04a3,0x5df0eb030263df6e,0xd55df02c23df0135,0x1643df08c03ef2df,0xdf02b263dff33df0,0xdf02c43df0403b33,0xdf835df18104b1b2,0x51030363df4c87e2,0xc1303bff2df4c510,0x01030633df363df4,0xb12b93f553df00b1,0x0d9b8e2df935df19,0x453df051030463df,0x55df5843df1556df,0x0de55df20d23df14,0xf13012143df003df,0x043df10743df543d,0x33df833df463df0d,0xd43dfb43df10230c,0x98f553df02b2df20,0x2b103df04d01b14b,0x0beb2b1cfa35df10,0x0f1b4b10b71b8c71,0x63df42b0b4063dfd,0x63df0b1f1f463df2,0x27b81eb021a8f2b3,0x13beb9ad1b373df1,0x1bad98c981dc9deb,0x9ddc9d02313201ad,0x8c98c98c51010151,0xc8c373df5c2573df,0x3dfe23dfad1bad1d,0x173dfaddc073df98,0xdc9deb273dfd83df,0xdf773dfeb9ddceb2,0x873dfdc12b0df973,0x3b1ebad71951df9d,0x83df1b473df91b92,0xdf9dc183df802df0,0x83df48b3b4c6f283,0x83df3b1bcf583df3,0xdf8c98c1a51df8b4,0x83dfa63dfad1be23,0xb63dfa73df102df8,0x83dfc63dfb73dfdc,0x673df8cc73dfb0fc,0x8c98c98c473df91b,0x1bd73df98c98c9dc,0xdf1bdce73df302df,0x2dfdc683df03ff73,0x93dfe83df783dfa0,0xdfb12dfccf4b0df0,0x1dfb51dff83dfa83,0x93df7a3df303a0c5,0xd4131013190bbf11,0x03013415f3df8b16,0xdf08d41303515c71,0x105b3405944df444,0xbb4840c340434804,0x94dfda4df0c494df,0x4741010340493df5,0x93df393df193dffb,0xdf08713038d51df2,0x0351617105b378f4,0x105b34945df0ec43,0x8b1bd43101310414,0x073dfebad41a45df,0x05d3030803813041,0x30cbf1293dfc45df,0xdfb45df0a30309b0,0xdf34b02b0dbf1393,0x8f23df373931b223,0x31b34403df34b393]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[J8,Jz,Jc,Jb,Jf,Je,Ja],[J8,Jl,Jc,Jd,Jb,Jf,Je,Ja],[J8,Jw,Jc,Jd,Jb,Jf,Je,Ja],[J8,Ji,Jc,Jd,Jb,Jf,Je,Ja],[J8,JD,Jc,Jd,Jb,Jf,Je,Ja],[J8,Jc,Jd,Jv,Jb,Jf,Je,Ja],[J8,Jc,Jd,Jb,Jr,Jf,Je,Ja],[J8,Jc,Jd,Jb,Je,Ja,Jg],[Jz,Jl,Jc,Jd,Jb,Jf,Je,Ja],[Jz,Ji,Jc,Jd,Jb,Jf,Je,Ja],[Jz,Jc,J9,Jd,Jb,Je,Ja],[Jz,Jc,Ka,Jd,Jb,Jf,Ja],[Jz,Jc,Jd,Jb,Jr,Jf,Je,Ja],[Jz,Jc,Jd,Jb,Jf,QL,Ja],[Jz,Jc,Jd,Jb,Jf,Ja,Jm],[Jz,Jc,Jd,Jb,Kp,Je,Ja],[Jz,Jc,Jd,Jb,Je,Ja,Jg],[Jz,Jc,Jq,Jb,Jf,Je,Ja],[Jz,Jc,Jb,Jf,Je,Ja,JR],[X3,Jc,Jd,Jb,Jf,Je,Ja],[JO,Jc,Jd,Jb,Jf,Je,Ja],[JO,Jc,Jb,Jf,Je,Ja],[JO,Jc,Jb,Jf,Je,Ja,JE],[Ju,Jc,Jd,Jb,Jf,Je,Ja],[Ju,Jc,Jd,Jb,Je,Ja,Jg],[Ju,Jc,Jb,Jf,Je,Ja],[Ju,Jc,Jb,Je,Ja,Jg],[0x5050505000000000,Jc,Jd,Jb,Jf,Je,Ja],[Jl,Jw,Jd,Jb,Jf,Je,Ja],[Jl,JD,Jd,Jb,Jf,Je,Ja],[Jl,Jc,VO,Jd,Jb,Jf,Je,Ja],[Jl,Jc,Yn,Jd,Jb,Jf,Je,Ja],[Jl,Jc,Vs,Jd,Jb,Jf,Je,Ja],[Jl,Jc,Jd,K5,Jb,Jf,Je,Ja],[Jl,Jc,Jd,JF,Jb,Jf,Je,Ja],[Jl,Jc,Jd,JK,Jb,Jf,Je,Ja],[Jl,Jc,Jd,Jv,Jb,Jf,Je,Ja],[Jl,Jc,Jd,Jb,Jy,Jf,Je,Ja],[Jl,Jc,Jd,Jb,KP,Jf,Je,Ja],[Jl,Jc,Jd,Jb,KQ,Jf,Je,Ja],[Jl,Jc,Jd,Jb,Jf,YX,Je,Ja],[Jl,Jc,Jd,Jb,Jf,Kq,Je,Ja],[Jl,Jc,Jd,Jb,Jf,J2,Je,Ja],[Jl,Jc,Jd,Jb,Jf,K9,Je,Ja],[Jl,Jc,Jd,Jb,Jf,Je,Ja],[Jl,Jc,Jd,Jb,Jf,Je,Ja,XB],[Jl,Jc,Jd,Jb,Jf,Je,Ja,JR],[Jl,Jc,Jd,Jb,Jf,Je,Ja,JE],[Jl,Jc,Jd,Jb,Jf,Je,Ja,Jg],[Jl,Jc,Jd,Jb,Jf,Ja,Jm],[Jl,Jc,Jd,Jb,Je,Ja,Jg],[Jl,Jd,Jq,Jb,Jf,Je,Ja],[Jl,Jd,Jb,Jr,Jf,Je,Ja],[Ky,Jc,Jd,Jb,Jf,Je,Ja],[Xj,Jc,Jd,Jb,Jf,Je,Ja],[Q7,Jc,Jd,Jb,Jf,Je,Ja],[KT,Jc,Jd,Jb,Jy,Jf,Je,Ja],[KT,Jc,Jd,Jb,Jf,Je,Ja],[QA,Jw,Jd,Jb,Jf,Je,Ja],[QA,JD,Jd,Jb,Jf,Je,Ja],[QA,Jc,Jd,Jv,Jb,Jf,Je,Ja],[QA,Jc,Jd,Jb,Jf,Ja,Jm],[QA,Jc,Jd,Jb,Je,Ja,Jg],[Xk,Jc,Jd,Jb,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1572) (nx := stop_x_7) (decHints stop_P 1618 [0xdf1693df3034c76f,0xb10b8b97c3190232,0x810b16d4b30b10ba,0x5b30bdb132130351,0xbb38bb380793df10,0xdfddbb0bbb4640b8,0xdbdd1084b30b0993,0x93df693df793dfdd,0xdb13208038bb89f8,0x0351dd018105b30b,0xddb100b05b3100b3,0x010b1ebcb1319d99,0x9b18b30818173df1,0xdf1893df30309b03,0x16b2015101510332,0xf41604dfab10b719,0x13f3df8b16d12f3d,0xf103030cc3e2df10,0x0817b17b17b2a93d,0x20f220f520f1020f,0xf474cc2a3dfde2df,0x4c93df3b4df60a3d,0x3df8e93dfbb194df,0xdfcc20f294dfbbd9,0xc20f101030301ba3,0x33dfcc21213a3dfc,0x2a3df693df193df0,0x1dff93dfa3f1a3df,0x45df05050a0505e5,0xc93df5a3dff35df1,0x050a0505133df012,0xa3dff35df545df05,0x21233df012d93df6,0x1e26dfcb10151015,0x45df8b1bd1045df4,0x121273df2017b214,0x0a05050508130302,0x3dfda3df02b145df,0x050508533df012e9,0xa3df02b245df0a05,0x05633df012f93dfe,0x0a54b05050505b3f,0x20a3dffa3df545df,0x05050509b733df01,0xf0b3df04b645df0a,0x020f833df0121a3d,0x76df016b01020f01,0x3dffa3df0122df19,0x0f2b6a3dfda3df5a,0xa93df120f13a3df2,0xa3df9a3df1013030,0x030303e2dfb52dfa,0x03030131f0ca3df1,0xa3dfc3f0b3df0101,0xf0122a3dfaf51dfe,0x23df0981b3dfb93d,0xf0120f120f0901b6,0x3df01b2b0908933d,0xb012cb3df503df1c,0xe2dfaf2dfa33df01,0x1bdb3df01ba33dfe,0xfeb3df030308b3df,0x01b2c3df03039b3d,0x1df4c3df45f5c3df,0xc3dffb3df01b2b06,0x1b01bbb3dfab3df0,0x00d01bc23df09080,0x603df3d3df02b04c,0xd3df0432df1bc3df,0xf2df09b00db33df9,0x5df0a522dfd23df2,0xc3df703df4d3df34,0x3dfad3df0532df1c,0xffe2dfbf2df00dc3,0x3dfa0da322df723d,0x2df7d3dfdc3df31d,0xdf3fc3dfa7c3df63,0xa582df05d3dfa9c3,0xdf0cf2df161df77f,0xdfa422df823df0f2,0x8d3dfec3df0d02d3,0x0d3dfa8c3df732df,0x2df06d3dfaac3df0,0x65df977f261dfa68,0xb5a54b5aad4df505,0xb0b420b413bfb952,0xf909096be54df958,0xc26b9c14df1bf04d,0xdf48b3b423b413b5,0xdf3b199f5e3df3e3,0x4df6b2561df8b4e3,0x7010178107018181,0x121296b1b114df6b,0x2df87289e3df7182,0x87fce3dfae3df7b0,0x61df661dfbe3df81,0x47040ab9ab0fb347,0xf42e3df8b46d45c7,0xf7fe3df8b0b1104d,0x97c77c3961dfee3d,0xdf7170b177c97970,0x73cf171018b0b0f3,0x704df719796b1975,0x4cd3df7c16dbd3df,0x177d1b1910b77d91,0x0b08aba6b05c18fb,0x76b495c700b4b0ba,0x1204df0b45c832df,0x61df3b46f3df0b74,0x5df047ca47c6d0ba,0xb9e3df46b4940b72,0xf3df46d1304df0bf,0xb4bc096b1518b0b8,0x4146b19155b5df10,0xdf0b6dc62df804df,0x7cc1cf0b2b141c72,0x70b11b0bd14df10b,0x8bab7cab045c18fb,0x4ab8b45c74708b4b,0x5139310418bab4ab,0xf8b16dd2f4121034,0x734ab04965c1abab,0xfab471ab7ab45c74,0x7ab04013fbebf61d,0xb71ab1fb1eb1ab4b,0xb24fb204ab025dff,0x814bfab471ab7abf,0x471217c34377c030,0xef1df14904df1ab1,0x4ab987d1b7c56f6d,0x77d96b97d59096d0,0x4b04dfab1ab1470b,0x90307156f6dabd2f,0x3df17d196b197951,0x103030cc1717172b,0x16b12825df104079,0xcf720b17b17b17b9,0x14df925df7020300,0x77d70b1976b721b2,0xdfa04df718b3df71,0x4df0b78b271df404,0x66e2df665df0cb91,0x505ab4bfe3dfab01,0xdf135dfab7ab9ab1,0xf914df9b803df314,0xe3dfae3df1ab932d,0xab7b9ab1ab6bab83,0xc3dfab1ab7dab0b1,0xdfab4462df6f3df7,0x3fab14b2dfab7bf3,0xa14df14371dfe2fd,0x07e2df765df101bd,0x101510ee3dfab018,0x903df414df16d510,0x1aba32df8a14df18,0xab0b6d4e3dfbe3df,0xdf0b362dfab0b6d1,0x5fc04dfab10b1404,0xfb14df156f6da7f5,0x8e2df865df10236d,0x15100f3dfab019b0,0x3dfab1e3df151010,0x3df514df1235df1f,0x32df9bb14df19ba0,0x9b5e3dfce3df1abb,0xb16e3df7babde3df,0xab4f3df7b1ab7b17,0x2dfab8f3df8c3df1,0xaf3df60fa04df197,0xb2df3b2dfabcf3df,0xdf471dfc04dfab15,0xb909e2fd2fd3f571,0xdf7d6b90939096b2,0x14df91b9a93dfd14,0x48b0b41214df0b40,0x0b165f514df314df,0x96b1771df8b414df,0x3beb473df373df1b,0xdf48b0b4714df1b1,0xdf0b1b7fb14df914,0xdf2046b1c8f8ba14,0x34340480be2df965,0xb6b5040250280404,0xb720bd33df324dff,0x24df4c02df845250,0x24df0b2c9f224df0,0x02b6bd71dfc71df1,0xb72b6b570542b0ab,0xb6dd9f624df07042,0xb4b570540804b6b2,0xdf4b700b4b724df6,0xdf824df0924dfd02,0x10b781cf0b2b7f71,0xbfb70b21b0bf24df,0x09390939847d1b13,0xb24df91b0b7d5909,0x4df48b0b7470b77d,0x4df0b1e9fe24dfc2,0xdf0a90b081df8bd2,0xb6e4df06b09a9044,0x4507f5df15106ba6,0xdf0a14105ba1013b,0xf0a0803b7e4df8f5,0x08016168e4df9f5d,0x50804b6b4ba4b06b,0x000181df134df050]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[Vn,Jc,Jd,Jb,Jf,Je,Ja],[Qa,Jc,Jd,Jv,Jb,Jf,Je,Ja],[Qa,Jc,Jd,Jb,Je,Ja,Jg],[Xl,Jc,Jd,Jb,Jf,Ja],[Jw,Ji,Jd,Jb,Jf,Je,Ja],[Jw,J4,Jc,Jd,Jb,Jf,Je,Ja],[Jw,Qb,Jd,Jb,Jf,Je,Ja],[Jw,KV,Jc,Jd,Jb,Jf,Je,Ja],[Jw,KV,Jc,Jd,Jb,Je,Ja],[Jw,K2,Jc,Jd,Jb,Jf,Je,Ja],[Jw,K2,Jc,Jd,Jb,Jf,Ja],[Jw,Jc,Jd,KM,Jb,Jf,Je,Ja],[Jw,Jc,Jd,JF,Jb,Jf,Je,Ja],[Jw,Jc,Jd,JK,Jb,Jf,Je,Ja],[Jw,Jc,Jd,Jb,JW,Jf,Je,Ja],[Jw,Jc,Jd,Jb,Jy,Jf,Je,Ja],[Jw,Jc,Jd,Jb,KP,Jf,Je,Ja],[Jw,Jc,Jd,Jb,Jf,KR,Je,Ja],[Jw,Jc,Jd,Jb,Jf,Kq,Je,Ja],[Jw,Jc,Jd,Jb,Jf,J2,Je,Ja],[Jw,Jc,Jd,Jb,Jf,Je,Ja],[Jw,Jc,Jd,Jb,Jf,Je,Ja,JR],[Jw,Jc,Jd,Jb,Jf,Je,Ja,JE],[Jw,Jc,Jd,Jb,Jf,Je,Ja,Jg],[Jw,Jc,Jd,Jb,Jf,Vg,Ja],[Jw,Jc,Jd,Jb,Jf,Ja,Jm],[Jw,Jc,Jd,Jb,KR,Je,Ja],[Jw,Jc,Jd,Jb,Je,Ja,Jg],[Jw,Jd,Jb,Jf,Je,Ja,Kg],[Qk,Jc,Jd,Jb,Jf,Je,Ja],[Qk,Jc,Jd,Jb,Jf,Je,Ja,JR],[JS,Jc,Jd,Jb,Jf,Je,Ja],[JS,Jc,Jd,Jb,Jf,Je,Ja,JE],[JS,Jd,Jb,Jf,Je,Ja],[JS,Jd,Jb,Jf,Je,Ja,JE],[JB,Jc,Jd,Jb,Jf,Je,Ja],[JB,Jc,Jd,Jb,Je,Ja,Jg],[JB,Jd,Jb,Jf,Je,Ja],[JB,Jd,Jb,Je,Ja,Jg],[0x5555ffff00000000,Jc,Jd,Jb,Jf,Je,Ja],[VL,Jc,Jd,Jb,Jf,Ja],[0x55ff55ff00000000,Jc,Jd,Jb,Jf,Je,Ja],[J3,Jc,Jd,Jb,Jf,Je,Ja],[Ji,Jc,Jd,JF,Jb,Jf,Je,Ja],[Ji,Jc,Jd,JK,Jb,Jf,Je,Ja],[Ji,Jc,Jd,Jv,Jb,Jf,Je,Ja],[Ji,Jc,Jd,Jb,Jy,Jf,Je,Ja],[Ji,Jc,Jd,Jb,KP,Jf,Je,Ja],[Ji,Jc,Jd,Jb,KQ,Jf,Je,Ja],[Ji,Jc,Jd,Jb,Jf,Kq,Je,Ja],[Ji,Jc,Jd,Jb,Jf,J2,Je,Ja],[Ji,Jc,Jd,Jb,Jf,K9,Je,Ja],[Ji,Jc,Jd,Jb,Jf,Je,Ja,JR],[Ji,Jc,Jd,Jb,Jf,Je,Ja,JE],[Ji,Jc,Jd,Jb,Jf,Je,Ja,Jg],[Ji,Jc,Jd,Jb,Jf,Ja,Jm],[Ji,Jc,Jd,Jb,Je,Ja,Jg],[Ji,Jd,Jq,Jb,Jf,Je,Ja],[Ji,Jd,Jb,Jr,Jf,Je,Ja],[J4,Jc,Jd,Jb,Jf,Je,Ja],[Xn,Jc,Jd,Jb,Jf,Je,Ja],[Q9,Jc,Jd,Jb,Jf,Je,Ja],[Yj,Jc,Jd,Jb,Jy,Jf,Je,Ja],[Qb,Jc,Jd,Jv,Jb,Jf,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1572) (nx := stop_x_7) (decHints stop_P 1725 [0xa841b90b65df976f,0x93fb1bb03df95139,0xf9fa131a3fb234df,0x01ec4508151281df,0xf5df0a14040ec0a1,0x2b09b016163e4dfb,0xf050509c02b6b2ba,0xf2054df6b0af634d,0xf41b41bde2dffb4d,0xc34df3b834dfe34d,0x6b06b06b96b934df,0x42793df824a34df2,0xfb34df4e02df8428,0xfd34df3b275ff34d,0x545241b481df381d,0x4df3b8d4dfed4df4,0x9234296b29d4dfcd,0x0805ba144df40324,0x5ee4df05403724df,0x504090404090405b,0xdf50ce4df9aee4df,0x5fe4df5b8d4dfde4,0xdf95040905be4df0,0x9c3b0853b5b25834,0x095b3b03b18b58d0,0x4df503f4df98d08d,0x055f4df9c9d4df4f,0xdf9503b18b5be4df,0x5c20505402590934,0xe65df3ce4df075df,0x135c25c213f4df01,0x405ba3b056f5df40,0x4025a44df0304040,0x4808d0a3b05af5df,0xf4524045b44df030,0x3bde4df006dfad4d,0x96b4924f4dfef5df,0x50e4df21b153b424,0x46df3ae4df1511b1,0x16b1212b14c14b15,0xb303040130302109,0x4df5b54343404605,0x909144df469c43ee,0xf105b303fbeb1343,0x4b2320106030a34d,0xb469c432f4df4354,0xdf51b530f3436946,0x096b2b58d4b5aad4,0x5b32058d23430f59,0x205b320210264f50,0x90106b08070315df,0xd44df09b3df230f0,0xbd4dfdf5df5c44df,0xb34df615df0505b3,0x0106b0806033e3df,0x045039c3df030f09,0x5e3f6b2df32644df,0xd4dfef5df53e65df,0x52b8d5fe4df5b5ac,0xd23432595bc34df9,0xff5df50f65df5058,0x8d50f4df05add4df,0x3dfd34df3b1b15df,0x0308d0280850304e,0xdf98d5053bc44df5,0xfed4df006df53075,0x5f4df9c5a54bee4d,0x4325144dfe34df95,0x6df50175df505323,0x56f4df05afd4df10,0x4df9b1715df815df,0x09b50305e3df12f3,0x02734df10244df9b,0xc3df344df0050df5,0xdf544dfd44df503a,0xe3f5057b2df20744,0x1b930ff44df06b90,0xa0f30f03035d4df9,0xf30f090154df930f,0xc7f354df0234b93d,0x2a0f02681df254df,0x375df902b93df020,0x0810903030841b90,0x3091b554dfc03df9,0xb7317090654df930,0xdf4d0dfa54df0103,0x1b08701b781df954,0x3df854df0754df70,0x1b909c54df0104ab,0x54df0903030554df,0x4df03030e33df1b6,0x4dfd7f064df01bd5,0xb754df01b881dff5,0xb01bbb3dfb54df06,0x4df91b90675df901,0xd03df909b09a9afc,0x664dfac32df264df,0x01a3101090764df6,0x75df10981df85fa1,0xdf61e3df102f2df7,0xa0d4df6a22df1406,0x03dfc64df109b051,0xf6174df1364df60e,0x64df6a6e3df1d32d,0x964dfa9b734df108,0xfa81dfa101a01010,0xff64df90a64df985,0x64df39664dfa464d,0x64dfaf33df274df7,0xb81df95fa782df0d,0xdd3df1f2dfb64df0,0x3564df922df074df,0x64dfa864df734df0,0x4dfa043df374df09,0x5fc81dfa882df0e6,0x8d4b5a01b052b6b9,0x6bf46df2b0506b2b,0x4df982df0b74df4b,0x4ba01b054b6b4bc7,0x5df56b0506b2b5a5,0x54b5aad4df505087,0x4df18212126b2b5a,0x528484df402df238,0x4df59bf8584df11f,0x0c784df58884df68,0x0b0936a4060866df,0xf0c384df00b4b0ba,0x0bfb45c4df787c4d,0xdf0b741e2dfea4df,0x966dfbb5bf3b4994,0xb484df04bba408a8,0x86c4df1b88c4df40,0xfcd2dffa4df0bfb4,0xb1bbb8b94df4a82d,0x2d5df4bc3da66df0,0x0b546b5df00b45bc,0x4b4dffb248ac4df4,0xb47d72df0b8d62df,0xbf3b4d94dfe94df0,0x00b77d7b66dfcc76,0xfb241b7ec4df0b41,0x0b5a4df70b70bfb7,0x88b0c66df0c391df,0x474584df06348083,0x6df0cbb64646bbfb,0x01034543634040d6,0xdfbb4843cfb24fb1,0x7a4df0c8a4df6812,0x360fb0e66df491df,0x4df6eb0c1064b634,0xdf60c60c60c6fba3,0x84df43076dffb791,0x464676fb24fb2060,0x01176dfbb8891df6,0x2821bb101bb83803,0xbb46b4dfbb6747bb,0x81cf3f5b4dfff1df,0x0301276dfcca0fbb,0x4df2a0f0a0f10103,0x54df2a0f2121cc98,0x7b42a3df2a3dfcc1,0xfaa2df7b747f94df,0x0b4df6464f7f7b4d,0x385df70bbb6bbe8f,0x4df72020370476df,0xdf787271b1c4dfa8,0xdf7cc70b243df554,0x4dfe94dfdb3dfcb3,0xb7bba91df1b4df8b,0xab60576df485df60,0x684df56064b9b39b,0x2c4dfb84df69b09b,0x64df68b34dfbc4df,0xf6cc60b393df62d2,0xdf994dfdc3dfbc3d,0xb2df671a4df64662,0x91df04ff2f8a4df9,0x84c676df585df84b,0xf58256df0808386d,0xfcc4df3c4df8784d,0xdf0b293df60bd34d,0xbebf60b8f93df0b4,0xa4df8b82df1b4df0,0x81af9d0df9b4df67,0xd776df685df9b81c,0xf09b09b3b04df9b0,0xb09b884df59b656d,0xdc4df4c4dfc84df9,0xa4df2d364dff34df,0xdf2d893df6143df5,0xdf6394df1a3df7b4,0x2dfb94dfec3dfcc3,0xf71f8b4dfd94dfa7,0xdf2a4df0a4dfc82d,0x4df5b4dfab2df8b2,0xcf2fd91dfc91df9b,0x6b921f6b2b6b04f3,0xfec4dfcc6b06b380,0x4dfdd41b41b43a3d,0x4df0bde2df40c40c,0xc4df4bb84d82df1c,0xbbc12dfa5f4c4df2,0xbddf91dfbb3c4df8,0x0df6be74df1b6b96,0xeb673df573df1b15,0xf6c4df5c4df1b20b,0xc4df4db849c4df81,0xcc4df82b5fdc4dfb,0x0440f980b0a1dfdb,0x404508f2df785df2,0x0250234320404343,0x3b49290b40f42504,0x3df0e4dffb540f42,0xdf0b45250b420b34,0xdffd4dfbd4df4012,0x4a1dfdd4df0b24e0,0x583809c02b85a1df,0x4df02b8db04842b8,0x04b849842b84af3e,0xf696964b5705405b,0x00b4b044df906e4d,0xdf7e4df08e4df4b7,0x13791b66dfcc77a1,0x6fb78c0b11b9e4df,0xf0ec450c06df4041,0x070405ba40bcb74d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[Qb,Jc,Jd,Jb,Jf,Ja,Jm],[Qb,Jc,Jd,Jb,Je,Ja,Jg],[KV,Jc,Jd,Jb,Je,Ja],[Qc,Jc,Jd,Jv,Jb,Jf,Je,Ja],[Qc,Jc,Jd,Jb,Je,Ja,Jg],[K2,Jc,Jd,Jb,Jf,Ja],[JD,Jc,Jd,JF,Jb,Jf,Je,Ja],[JD,Jc,Jd,JK,Jb,Jf,Je,Ja],[JD,Jc,Jd,Jb,Jy,Jf,Je,Ja],[JD,Jc,Jd,Jb,KP,Jf,Je,Ja],[JD,Jc,Jd,Jb,Jf,Kq,Je,Ja],[JD,Jc,Jd,Jb,Jf,J2,Je,Ja],[JD,Jc,Jd,Jb,Jf,Je,Ja,JR],[JD,Jc,Jd,Jb,Jf,Je,Ja,JE],[JD,Jc,Jd,Jb,Jf,Je,Ja,Jg],[JD,Jc,Jd,Jb,Jf,Ja,Jm],[JD,Jc,Jd,Jb,Je,Ja,Jg],[JD,Jd,Jb,Jf,Je,Ja,Kg],[0xaaaaaaaa88888888,Jc,Jd,Jb,Jf,Je,Ja,JR],[KF,Jc,Jd,Jb,Jf,Je,Ja,JE],[KF,Jd,Jb,Jf,Je,Ja],[KF,Jd,Jb,Jf,Je,Ja,JE],[JA,Jc,Jd,Jb,Je,Ja,Jg],[JA,Jd,Jb,Jf,Je,Ja],[JA,Jd,Jb,Je,Ja,Jg],[Jc,QS,Jd,Jb,Jf,Je,Ja],[Jc,KG,Jd,Jb,Jf,Je,Ja],[Jc,JY,Jd,Jb,Jf,Je,Ja],[Jc,0xaaaaffff00000000,Jd,Jb,Jf,Je,Ja],[Jc,QC,Jd,Jb,Jf,Je,Ja],[Jc,0xaaffaaaaaaffaaaa,Jd,Jb,Jf,Je,Ja],[Jc,0xaaffaaff00000000,Jd,Jb,Jf,Je,Ja],[Jc,0xaaffaaffaaaaaaaa,Jd,Jb,Jf,Je,Ja],[Jc,Vr,Jd,Jb,Jf,Je,Ja],[Jc,VP,Jd,Jb,Jf,Je,Ja],[Jc,Vs,Jd,Jb,Jf,Je,Ja],[Jc,Kz,Jd,Jb,Jf,Je,Ja],[Jc,KB,Jd,Jb,Jf,Je,Ja],[Jc,0xbbaabbaabbaabbaa,Jd,Jb,Jf,Je,Ja],[Jc,0xbbbbbbbbaaaaaaaa,Jd,Jb,Jf,Je,Ja],[Jc,0xc0c0c0c0f0f0f0f0,Jd,Jb,Jf,Je,Ja],[Jc,Yq,Jd,Jb,Jf,Je,Ja],[Jc,K3,Jb,Jr,Jf,Je,Ja],[Jc,J9,Jd,Jb,Je,Ja],[Jc,Ka,Jd,Jb,Jf,Ja],[Jc,Vt,Jb,Jf,Je,Ja,JE],[Jc,Kv,Jb,Je,Ja,Jg],[Jc,Jd,KW,Jb,Jf,Je,Ja],[Jc,Jd,Xo,Jb,Jf,Je,Ja],[Jc,Jd,Ys,Jb,Jf,Je,Ja],[Jc,Jd,Xp,Jb,Jf,Je,Ja],[Jc,Jd,Km,Jb,Jf,Ja],[Jc,Jd,Yt,Jb,Jf,Je,Ja],[Jc,Jd,Yu,Jb,Jf,Je,Ja],[Jc,Jd,Qo,Jb,Jf,Je,Ja],[Jc,Jd,J0,Jb,Jf,Je,Ja],[Jc,Jd,KX,Jb,Jf,Je,Ja],[Jc,Jd,K4,Jb,Jf,Je,Ja],[Jc,Jd,K5,Jb,Jf,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1572) (nx := stop_x_7) (decHints stop_P 1253 [0xc824dfd06df0a76f,0x06df4ba08d74df04,0x09bc74df0a924dfe,0xc93c4ba4b664df09,0x505b04b50505b093,0xf3b07bf0f4df5b50,0x0a3b0bc03b50316d,0xf416df0a0703b0ec,0xc91c2ba2b09b624d,0x509c02b50509c091,0x06df75af6f4df050,0x0c07070705ba7089,0x1b408116df080203,0x09e3df840a80a80b,0xb12b876df1020304,0xdf7811b18324df21,0x2b14c14b646df034,0x0130302b24df7872,0x070c087405b30307,0x3016105b303fbeb1,0xdf23824b232010c0,0x234df68629c23334,0x0f0230f505b32372,0x70574df205b3202a,0xb3df264f0654df78,0x5b3024df026df50e,0x0ae3df9b674df050,0xc3df064f764df09b,0xf02cf4dfaf4df03f,0xf80b85df814feb2d,0x34df08a124df126d,0x580be3df974df851,0xdf9b856582308026,0xa224df226df50c85,0x4df874df5634df05,0x64df9b0ce3df9b77,0xf230d3df7f4df028,0xfb2df20df4dfbf4d,0xf474df05014f3c05,0x701b02029102205d,0x05df0754df701b09,0xf1b06b0707fb3df4,0x1b605df03030443d,0xdf705df08f805df0,0xe54df754df01bea1,0x01b01b0c3df505df,0xf826df9b0195df9b,0x09b534df09baf14d,0x9b0c05df9ba9b59b,0x9b09bade3df015df,0xf0964dfa9b0244df,0x0905dfa543dfa05d,0x6ba3cfa1dfae82df,0x05dfa643df115df3,0x0b1df18faf82df0d,0xff05df9b0b05df9b,0x4df09b434dfae14d,0xdf215df0964dfa24,0xa092df0e05dfa743,0x90ab4df918f1b1df,0x98ad4dfb13df9040,0xdf02343290893030,0x2b1df415df6af515,0x4df94b4090bb4df9,0xb9089303c4b91b6d,0x5df0a15df4b103b4,0x0cb4df92b3b1df91,0x1b7d4df92b4088d9,0xb8d1c8d2b5ba94b9,0xd15df02b8d103b42,0xa01b082b82b8d7af,0xdf713df902ba54b8,0x13df90ff4df93db4,0x1a3eb9351a9894bd,0x5b92b6b1df28fa13,0x5085b4c5b1b4e4df,0x4ba01b054b901260,0x5e4df03b0502b5a5,0x05df9011b0c4b01b,0x059ab04b91b844b0,0x5b325df4b103b4b9,0x41b82b7b1df225df,0x9ab06d82b105df90,0xdf0100b72b90512b,0x1501952b6dd5f625,0x5050a95df5913cf7,0x21252b5a54b5a56b,0x73cf725df713cf21,0xf95112df3cf74cf5,0xf13df909591b813d,0x50959390939091b8,0x3b7473b713b5c174,0x38f035dfc25df48b,0x58b1df8be25df3b1,0x3dfad90eb4df9ad9,0x0959390939098cb8,0xbeb4a3dfa35dfad9,0x5df735df48b3b423,0xf8b835df3b18af93,0xb435df33b4b29b1d,0x1b535df03b030f31,0x3b38493503b08090,0xdb83df9ad91b9303,0xb35df939093901ba,0x5dfc35df48b3b490,0xf8bd35df3b1e5fe3,0x45df194df4b1ab1d,0x050302f3dfe32df0,0x5df05050304ba4b5,0xdf294df2bbb1df24,0x0303f3dff32df445,0xf05050302ba2b505,0x05df01b5f0df645d,0xb54df854df505df4,0x4df0d04d01b3c3df,0xf3df042df845df39,0x0da344df07f4dfa4,0x1dfa192df0745dfa,0x53dfa56df06b4bcb,0x09e56df423df01b9,0x502ba53df0120b08,0x23df31bf56df36b0,0x53df373819066df1,0xa45df494df2b34bb,0xf4df4b5f3df142df,0xdf7a3df2b444df08,0x292df0945df4b056,0x2594df3034bb45df,0x2b5a54ba01b03501,0x1b0312694df30350,0xdf21f1b4d04df6b0,0x0134310421f1b8a3,0x45101015100f800f,0x5dfe45df400f8428,0x0ff45df816f0df05,0x94df581951db1df0,0x5a54d04d13030127,0x4f50303052b5a54b,0xf4d455df5355df0a,0x94df91819181613d,0x054d1b0513030128,0x02303054d030304d,0x55df7f0dfb55df01,0x4340487d6beb1df9,0x570407547c87c043,0xf265df47c87470b7,0x65df87b8f0df465d,0x7d97d90bfb1df7c3,0x0781c53df7d910b7,0x17c30b317c013731,0x0b70b70b75101015,0x0df865df665df77c,0xc1df7c765df0b19f,16]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[Jc,Jd,Kd,Jb,Jf,Je,Ja],[Jc,Jd,KM,Jb,Jf,Je,Ja],[Jc,Jd,JG,Jq,Jb,Jf,Je,Ja],[Jc,Jd,JG,Jb,Jf,Je,Ja],[Jc,Jd,Jo,Jb,Jf,Je,Ja],[Jc,Jd,Vx,Jq,Jb,Jf,Je,Ja],[Jc,Jd,Vx,Jb,Jf,Je,Ja],[Jc,Jd,QT,Jb,Jf,Je,Ja],[Jc,Jd,Jq,Jv,Jb,Jf,Je,Ja],[Jc,Jd,Jq,Jb,Jf,J2,Je,Ja],[Jc,Jd,Jq,Jb,Jf,Je,Ja,JE],[Jc,Jd,Jq,Jb,Jf,Je,Ja,Jg],[Jc,Jd,Jq,Jb,Jf,Ja,Jm],[Jc,Jd,Jq,Jb,Je,Ja,Jg],[Jc,Jd,JF,Jv,Jb,Jf,Je,Ja],[Jc,Jd,JF,Jv,Jf,Je,Ja],[Jc,Jd,JF,Jb,Jr,Jf,Je,Ja],[Jc,Jd,JF,Jb,Jf,Ja,Jm],[Jc,Jd,JF,Jb,J2,Je,Ja],[Jc,Jd,JF,Jb,Je,Ja,Jg],[Jc,Jd,0xf000f000f0f0f0f0,Jb,Jf,Je,Ja],[Jc,Jd,Kn,Jb,Je,Ja],[Jc,Jd,0xf000f0f0f000f0f0,Jb,Jf,Je,Ja],[Jc,Jd,QF,Jb,Jf,Je,Ja],[Jc,Jd,QG,Jb,Jf,Je,Ja],[Jc,Jd,JK,Jv,Jb,Jf,Je,Ja],[Jc,Jd,JK,Jb,Jr,Jf,Je,Ja],[Jc,Jd,JK,Jb,Je,Ja,Jg],[Jc,Jd,Ko,Jb,Jf,Ja],[Jc,Jd,Jv,Jb,J1,Jf,Je,Ja],[Jc,Jd,Jv,Jb,Jr,Jf,Je,Ja],[Jc,Jd,Jv,Jb,KZ,Jf,Je,Ja],[Jc,Jd,Jv,Jb,Jy,Jf,Je,Ja],[Jc,Jd,Jv,Jb,KP,Jf,Je,Ja],[Jc,Jd,Jv,Jb,Jf,QK,Je,Ja],[Jc,Jd,Jv,Jb,Jf,Kq,Je,Ja],[Jc,Jd,Jv,Jb,Jf,JX,Je,Ja],[Jc,Jd,Jv,Jb,Jf,J2,Je,Ja],[Jc,Jd,Jv,Jb,Jf,Je,Ja],[Jc,Jd,Jv,Jb,Jf,Je,Ja,Kg],[Jc,Jd,Jv,Jb,Jf,Je,Ja,JR],[Jc,Jd,Jv,Jb,Jf,Je,Ja,JE],[Jc,Jd,Jv,Jb,Jf,Je,Ja,Jg],[Jc,Jd,Jv,Jb,Jf,Je,JE],[Jc,Jd,Jv,Jb,Jf,Vh,Ja],[Jc,Jd,Jv,Jb,Jf,Ja,Jm],[Jc,Jd,Jv,Jb,JX,Je,Ja],[Jc,Jd,Jv,Jb,Je,Ja,Jg],[Jc,Jd,Jv,Jf,Je,Ja,JE],[Jc,Jd,JV,Jb,Jf,Je,Ja],[Jc,Jd,K6,Jb,Jf,Je,Ja],[Jc,Jd,QU,Jb,Jf,Je,Ja],[Jc,Jd,KN,Jb,Jf,Je,Ja],[Jc,Jd,KN,Jb,Jf,Je,Ja,Kg],[Jc,Jd,Qq,Jb,Jf,Je,Ja],[Jc,Jd,Qq,Jb,Jf,Je,Ja,JR],[Jc,Jd,Jk,Jb,Jf,Je,Ja],[Jc,Jd,Jk,Jb,Je,Ja,Jg],[Jc,Jd,Jk,Jf,Je,Ja],[Jc,Jd,Jk,Je,Ja,Jg],[Jc,Jd,Jb,Vy,Jf,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1572) (nx := stop_x_7) (decHints stop_P 1587 [0x85be04df6b06b76f,0xf51b5d53df30f6b0,0x3082b5a54b5a9f2d,0x0d65df5c65df0230,0xfb4dfa0f30f030f9,0x0f5013030f04df12,0x21b165df25e53df3,0x30f030308f2df11b,0xf9af175df0230305,0x0b96b0c1c1dff65d,0x350dfcc6b0c3bdd9,0x1b9a3df0c366df41,0x90c4dd490c9103b4,0xcc2c1df3b4a75df1,0xc9cc350dfcc350df,0x266dfcc90c4dd490,0x49aa3df466dfcc6b,0xbb3430bbb0434340,0x56f2df040c75df54,0x2dfd75dfb75df0b4,0x5df4bb0b4492df39,0x12dfbf0df085dfe7,0xc1dfbbf75df0bbbd,0x53dfb66dfcc6b3b3,0xdfcc8493dfe66dff,0xb91ba3df276df993,0x51bb8bb0130b3100,0x1385df0bfb510101,0x85df485df0cbb8bb,0x1dfbb585df8124f6,0x12b195b10c02b14c,0x595df10ca3df7b18,0xb14c14b795df0c3b,0x4f150c930c120c12,0x014df120c4df0c06,0xf51b564f59dd5b30,0x3052b5a54b5ace2d,0x085b114df6b50230,0x975df25876df64f5,0x03030be2df11b21b,0xfc85df023030564f,0xb1915c1dfb85dff5,0x15142bb76df10b46,0xdfb75df45262df19,0xc14b895df413bd52,0x75b946b431412b14,0xf07343943985df43,0x0106b08214df1c4d,0x3df02b0f76df7079,0xf00c00cf2d75df1c,0xdf0604d04901d85d,0x106b0803314df2c4,0xd3df02b0c76df690,0xe52dfc46dfe75df3,0x1f85df00c036e2df,0xc2df395df0403090,0xf3b084c04b7c2df5,0x3b08030414df3c4d,0x3bea3dfd76df4c80,0xff52dfd46dff75df,0x304c510510307e2d,0xbaaf995df03b1010,0x9b14c4df9b09b0d2,0x5df9b10130514df1,0x6df0d9bc64df10c0,0x75df4d3df0b3dfe7,0xf54fe46df1085dfa,0x10510308e2df062d,0x2df10095dfe85df5,0x5df295df1010302f,0x5df8c2df6c2df049,0xf03a4044b6c1df99,0x0401b05ba0b57b5d,0x5bafa5df03b592df,0xc4df4592df0b95df,0xa52dfd73dfeb0eb5,0x95df3b741b26df3b,0xc1df3b4d95df3b0c,0xdf0303b08a06df07,0x2a3b4b0a2e2df356,0x2340e2dfa4b30b40,0xb06df08c1dfa0a1b,0x2dfd95df994df09b,0xc2df01b036f3df24,0x94df4b0303b08099,0xb50505b07f3df1ba,0xdf5b1b0505b04ba4,0xb3b5b849bc1df1a5,0x0b0636df736b5b35,0x3943df3a5df123df,0xf732a5df4a57354a,0x80ccc1df48fa792d,0xb0437a90c90b9849,0xdf223df0b0736df0,0x2df354a3a43df6a5,0x92df735a5df4a5ed,0xc0b4dc1df001dfa8,0x0ec0a0b58b5df03e,0xb9d6c4df401b041b,0x1c26df8b48e73df1,0xa5df408a5dfbd41b,0xdf09b216df08b3b9,0x3df342df9a5dfb94,0x0add2df756df038f,0xc09f3df1bc94df2b,0x0509c02ba2b50509,0x5bc51bafca5df01b,0xbf62dfd16df48414,0xb4141f72dfb16df3,0xdf4f73df13d10b13,0xbbd072dff26df752,0xd13b41b3b1082df3,0x172dfc36dffb3253,0x0fb1182dfa36df0b,0x14b746dffb3213fb,0x0413fb1b0b12b14c,0xb13407304705b303,0x419c13872df13514,0x303131772df5a5df,0xf5b53401010fb05b,0xfb95df459c43272d,0x4b2343540fa5dffb,0xc953d320329c435b,0xec4b5a533d13b45b,0x315ec51b303052b5,0x5b31043d2df0505b,0xdf2916df70204d50,0x1605df0bc4021e94,0x5b2c3df33dd54df0,0xcb5df01b6d2df050,0x6fc1dfab5df201df,0x05df0bc0305a16df,0x5d3df03dd64df01d,0x045038d2df0505b3,0x406fdc2df02fa5df,0xb5df431b021b3b47,0x2df9b5df0be62dfb,0x105d2df4d2df1be7,0x36df53b458b16df5,0x5372df5b5a53253a,0x5df50b5b35b52bec,0x3b58c16df515ec9b,0xc0250b36df5ec130,0xdfec5472df05a53e,0x050b5ab5df030bd2,0x4652dfd16df51ec5,0x2df53253c36df53b,0x45282df9c5a54b27,0xbb5df50bfbf0b5df,0x94df59be16df5153,0xe05df905df13012d,0x250d36df5e64df10,0xf05a56d3df745df3,0x09d2dfad2df5382d,0x5dfea5df5cb5df23,0x106f505ec2df201b,0x8494842b7d2df050,0x302b409f4df2b494,0xc5b305dbec2bec5b,0xc5df02becdb042be,0x8494844b2beccaf0,0x06c5df4b4073b494,0x0b6c5df4b5705403,0xf08c5df212df4b70,0x086df6b1d1df5c5d,0xf0b0e36df10e44df,0x305105103030423d,0x01dffc5df0100b5b,0x86df42d1dfec5df6,0x0b9bc984913dfbc1,0x90205dfbc3b49bc9,0xf40f36df0b0f44df,0x4030303b00b0623d,0xf04030305992df05,0xd5dfdaf4d5df992d,0x40f44df9043d1df3,0xf494849487b0401b,0xf3d7b3b442dff94d,0xb30523d030301b3d,0x801df7d5df0200b5,0xb3df7b4d1df6d5df,0x48f03df40201b201,0xe5df1a4df3b94849,0xf4dfabf3df642df0,0x3df40346df0b040a,0x3df3b04e5df0b0c2,0x92df054862dfa3c4,0xdf4962df862dfa5a,0xfac92dfa92df0fa5,0x3df295df05d1dfea,0xdfad5df9be84df01,0x3dfed3df152df726,0xd5df2a4df0a4df1e,0x742df542df1e5dfb,0xbf4dfacf3dfaf3df,0x6dfcd5df0a544df0,0xd5dfd23df923df44,0xd43dfb43df5e5dfd,0xfa5b92df05ea5dfa,0xf01b5dfea5dffc2d,0xffc2dfad92dfb92d,0x5df3eaf6d1df0d2d,0xd5dff84df113df39,0xf4dfafd3df252dfe,0x23df2e5df644df3c,0x2df0fa5df962dfaa,0x95df07d1df58fac9,0xfd5df094df213df4,0xf4df030e3df352df,0x3df3e5df0a744dfd,0xfad92df01b5dfab2,0x026b58f8d1df0d2d,0x3030101b0563df1b,0xf68f7e5df01b051b,42175786589]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[Jc,Jd,Jb,QH,Jf,Je,Ja],[Jc,Jd,Jb,KC,Jf,Je,Ja],[Jc,Jd,Jb,0xf0f0ffff00000000,Jf,Je,Ja],[Jc,Jd,Jb,Vz,Jf,Je,Ja],[Jc,Jd,Jb,KI,Jf,Ja],[Jc,Jd,Jb,0xf0fff0f0f0fff0f0,Jf,Je,Ja],[Jc,Jd,Jb,YK,Jf,Je,Ja],[Jc,Jd,Jb,0xf0fff0fff0f0f0f0,Jf,Je,Ja],[Jc,Jd,Jb,Qe,Jf,Je,Ja],[Jc,Jd,Jb,0xf3f0f3f0f3f0f3f0,Jf,Je,Ja],[Jc,Jd,Jb,YO,Jf,Je,Ja],[Jc,Jd,Jb,VW,Jf,Je,Ja],[Jc,Jd,Jb,Xy,Jf,Je,Ja],[Jc,Jd,Jb,Xz,Jf,Je,Ja],[Jc,Jd,Jb,JW,Jf,Je,Ja],[Jc,Jd,Jb,Qr,Jr,Jf,Je,Ja],[Jc,Jd,Jb,QX,Jf,Je,Ja],[Jc,Jd,Jb,VX,Jf,Je,Ja],[Jc,Jd,Jb,QI,Jr,Jf,Je,Ja],[Jc,Jd,Jb,Vf,Jf,Je,Ja],[Jc,Jd,Jb,XA,Jf,Je,Ja],[Jc,Jd,Jb,Ke,Jr,Jf,Je,Ja],[Jc,Jd,Jb,Ke,Jf,Je,Ja],[Jc,Jd,Jb,J1,Jf,Je,Ja],[Jc,Jd,Jb,KO,Jf,Je,Ja],[Jc,Jd,Jb,Jr,KP,Jf,Je,Ja],[Jc,Jd,Jb,Jr,KQ,Jf,Je,Ja],[Jc,Jd,Jb,Jr,Jf,Kq,Je,Ja],[Jc,Jd,Jb,Jr,Jf,K9,Je,Ja],[Jc,Jd,Jb,Jr,Jf,Je,Ja],[Jc,Jd,Jb,Jr,Jf,Je,Ja,JR],[Jc,Jd,Jb,Jr,Jf,Je,Ja,Jg],[Jc,Jd,Jb,Jr,Jf,Ja,Jm],[Jc,Jd,Jb,Jr,Je,Ja,Jg],[Jc,Jd,Jb,VZ,Jy,Jf,Je,Ja],[Jc,Jd,Jb,VZ,Jf,Je,Ja],[Jc,Jd,Jb,KZ,Jf,Je,Ja],[Jc,Jd,Jb,Jy,Jf,QK,Je,Ja],[Jc,Jd,Jb,Jy,Jf,Je,Ja,Kg],[Jc,Jd,Jb,Jy,Jf,Je,Ja,Jg],[Jc,Jd,Jb,Jy,Jf,Ja,Jm],[Jc,Jd,Jb,Jy,Je,Ja,Jg],[Jc,Jd,Jb,QJ,Jf,Je,Ja],[Jc,Jd,Jb,Qt,Jf,Ja],[Jc,Jd,Jb,KQ,Jf,Ja,Jm],[Jc,Jd,Jb,KQ,Je,Ja,Jg],[Jc,Jd,Jb,Jf,YW,Je,Ja],[Jc,Jd,Jb,Jf,0xff0fff0f00000000,Je,Ja],[Jc,Jd,Jb,Jf,0xff55ff5500000000,Je,Ja],[Jc,Jd,Jb,Jf,0xffaaffaa00000000,Je,Ja],[Jc,Jd,Jb,Jf,0xffaaffaaaaaaaaaa,Je,Ja],[Jc,Jd,Jb,Jf,0xfff0fff000000000,Je,Ja],[Jc,Jd,Jb,Jf,0xfff0fff0f0f0f0f0,Je,Ja],[Jc,Jd,Jb,Jf,Je,0xffffaaaaaaaaaaaa,Ja],[Jc,Jd,Jb,Jf,Je,0xfffff0f0f0f0f0f0,Ja],[Jc,Jd,Jb,Jf,Je,Ja,0xffffffff00aa00aa],[Jc,Jd,Jb,Jf,Je,Ja,YZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1572) (nx := stop_x_7) (decHints stop_P 1419 [0x40203791b844b76f,0x51b3031b4b201b4b,0xbe5df0ce5df4b1b0,0x22b791b872bad1df,0xb4b1b02fc1b02b20,0x5df0fc52fc2b5ba1,0x5083b2bfce01dfee,0xb02bec4b5a503ec0,0x763df1b0653df1b6,0xa1b352adb5df1ba3,0xb3a4df2bdd1df26f,0x0ef4df4b2bdf3df1,0xdf502df4b2b844df,0xf4b156df2b1b02b5,0x31b5b91b872b0f5d,0x124a4df5b2ba5b1b,0xb5a54ba503a50508,0xb6b1b6b030908702,0xb83df1bad1bad6b1,0xb51b801b31b01bad,0xdf3f5df7db871b01,0xfdb4f5df8236f5f5,0xdf31b3938438ed1d,0x1b66f0906b087976,0x8491b4b34d3c3df0,0xb5b04b1b4b906a1b,0xdf5b9f5df4b1b051,0xc02872b8fd1df8f5,0x834fbf5df01b0589,0xa46df52614df6b2b,0x5041b3d182121450,0x82b5a54b5a51b3b4,0xb91b27425312df84,0x54df1b91b8c14df1,0x0753df1b57423b4e,0x1b2db3beb963df1b,0x51b31b01b31b01b5,0xfdf5df4db3b4501b,0xbff5df3b2faf106d,0x3dfeb0eb420e1dfd,0x491d26df48b84308,0x06df8b9506df0cb0,0x4df91e1df606df47,0xb103b789a44b907c,0x0b06df4b9059cb04,0x1b4b6b2e1dfa06df,0x06df4b1b051b804b,0x9d3b3e1dfd06df0e,0xb3b14cb43183df3b,0x3bf06df08b9cb018,0x2b8b3b46f016df8b,0xb48bd2b12b8c4df9,0xbbd90512b9cb0103,0x6b2bbd0bf216df02,0x0522b1bcb022b72b,0xbbd511df416df01b,0xb35df2714df91b12,0x41036dfcb10283df,0x722df9d1bd1622df,0xf06df902df506df1,0x129c4dfbc15192cf,0x1bc1bc5bc98714df,0x0b46df525912cfbc,0xb026b512cf212125,0x8a5df602dfc95df1,0x2b5a54b5a51b22cf,0x95412df2cf516df5,0x7b1495ac4dfa13df,0xdf913b5cd63df901,0x9041916df3b482d5,0x48b3b45095939093,0x1711dfe16dfa16df,0xb15e1df8bc16df3b,0x853df1b6b1b6b1b6,0x63dfe63df1b2b1b0,0x31b01b51b2db8ebf,0x7db87501b51b801b,0x2911df226df026df,0xd427e1dfdb126df8,0x08b9dcb0683dfeb9,0xcb4cb8b40516dfcb,0x90783df20148bcb4,0x1bd88f4130309313,0xeb01fb1cb912df8b,0xebcb1304cb0983df,0x40130a83df201218,0x14136df1cb19d313,0xd96b8bf8fbd002df,0xd9cb01badb83df9a,0x236dfcb1cb90951b,0x20121f8fbdcb88f4,0x0f16df13030d83df,0xfbc4df6212129101,0x1cb9b914dfab914d,0x35df09cb1cb6bcb8,0x383df773dfc46dfc,0xcbadcb21cb2e83df,0xcbd95df67d3dfcb1,0xdf1bcb20e5dfcb42,0xdf505cb4b1cb0706,0xcb9cb1526dfcb326,0x14ce1df2bf1bfcb1,0xdf6da14df1cc4df8,0xd35df4c281cb8a14,0x3df873df20d46df1,0xb3b8bd1cbf83df48,0x5101cb0606df3b2c,0x336dfcb1bd510101,0x1f8fbd021dfb11df,0x4dfb14df1dc4df9b,0xdf9b1cb9bb14dfb0,0xdf0d2174df1cb015,0x973df20e46df1e35,0xdf21cb093df583df,0x5df9b8d3df1cb845,0xb1e5dfbd5df2cb9a,0x1cb0016df1d2df2c,0xdf426df510101510,0x6dfcba22df1cb626,0xf1bfee1dfde1df33,0xb02b063df212bf88,0x14c14b846dffb311,0xdf3d250b1b3fb12b,0x303058195120ba76,0x1b0b5b30063df3d1,0xf3d5052b5a54b5a5,0x09181918120bb76d,0xd53d5163df3d1303,0x3d03030100b5b303,0x36df221dfd36df05,0xb6a5df71370f1dfb,0xf131b1536df30b31,0xf00b0200b040286d,0xdf6c76df01b1936d,0x5df07030c24dfc46,0xdf263df274df0111,0x00b039d3df02b263,0xf00b0301b024e5df,0xdf4c04b01b01146d,0x18d46df18120bd76,0xf363df4c130d24df,0x10304c101030363d,0x21df946df04c5105,0x25a4dfe76df0d2b3,0x24df19be46df19b1,0x10215dfa05df130e,0x63df463df0d374df,0xdd5df10230ad3df4,0x10302d2df205e5df,0x10246df046df5105,0x4b8bf946df0522df,0x1badb83df9ad91b1,0xb3b4909593909390,0x21dfe46dfc46df48,0x2f1df8bd46df3b14,0x2df926df6a4df2b1,0x05a2b505aef3df84,0x7a4df0521dfa5da5,0xf022df0fd0303812,0xdf0a03039b128a4d,0xb129a4dff12dfa12,0xb4c04b04c5b05b05,0x3a35a534b3538732,0x3536ba432b54c34b,0x83732b54c34b3a35,0xc34b36b353535353,0xb4a5df34b3b32b54,0x3a1b3533d3538431,0x353938432b54c34b,0x831b31bda5df32b4,0x1b2c5df06b3fc393,0xb5df039080704b0a,20143473843]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[Jc,Jd,Jb,Jf,Je,Ja,Qu],[Jc,Jd,Jb,Jf,Je,Ja,0xffffffff0a0a0a0a],[Jc,Jd,Jb,Jf,Je,Ja,V3],[Jc,Jd,Jb,Jf,Je,Ja,0xffffffff0f0f0000],[Jc,Jd,Jb,Jf,Je,Ja,Y0],[Jc,Jd,Jb,Jf,Je,Ja,Qv],[Jc,Jd,Jb,Jf,Je,Ja,VB],[Jc,Jd,Jb,Jf,Je,Ja,XB],[Jc,Jd,Jb,Jf,Je,Ja,0xffffffff55005500],[Jc,Jd,Jb,Jf,Je,Ja,0xffffffff55550000],[Jc,Jd,Jb,Jf,Je,Ja,V5],[Jc,Jd,Jb,Jf,Je,Ja,Y1],[Jc,Jd,Jb,Jf,Je,Ja,Y2],[Jc,Jd,Jb,Jf,Je,Ja,Kg],[Jc,Jd,Jb,Jf,Je,Ja,0xffffffffeeeeeeee],[Jc,Jd,Jb,Jf,Je,Ja,Kw],[Jc,Jd,Jb,Jf,Je,Ja,J5],[Jc,Jd,Jb,Jf,Je,Ja,JE],[Jc,Jd,Jb,Jf,Je,Ja,0xfffffffffafafafa],[Jc,Jd,Jb,Jf,Je,Ja,0xfffffffffcfcfcfc],[Jc,Jd,Jb,Jf,Ja,Kg,Jm],[Jc,Jd,Jb,Jf,Ja,JR,Jm],[Jc,Jd,Jb,Jf,Ja,JE,Jm],[Jc,Jd,Jb,Kf,Je,Ja],[Jc,Jd,Jb,Kp,Je,Ja],[Jc,Jd,Jb,KR,Je,Ja],[Jc,Jd,Jb,V0,Je,Ja],[Jc,Jd,Jb,JX,Je,Ja],[Jc,Jd,Jb,K9,Je,Ja,Jg],[Jc,Jd,Jb,Je,Q1,Ja],[Jc,Jd,Jb,Je,Ja,Kg,Jg],[Jc,Jd,Jb,Je,Ja,JR,Jg],[Jc,Jd,Jb,Je,Ja,JE,Jg],[Jc,Jd,Jb,Je,Ja,Jg],[Jc,Jd,Jb,Ja,Jg,Jm],[Jc,Jd,Jy,Jf,Je,Ja,JE],[Jc,KW,Jb,Jf,Je,Ja],[Jc,Jo,Jb,Jf,Je,Ja],[Jc,Jq,Jb,Jy,Jf,Je,Ja],[Jd,Jq,Jb,Jf,Je,Ja,Kg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 1572) (nx := stop_x_7) (decHints stop_P 680 [0xdfa26dfaa4df076f,0x03090803ff3df942,0xba2bfd0a1b3c5df3,0xa4df01b0501b06b2,0x01b309080004df2b,0x02b0a0a04b0a0a05,0xb0a0501b3090803b,0x01bac5df06b2ba02,0x908012ca4df456df,0x0502b4b5df3c3df0,0xa42df1da4df556df,0x92df0a0908944df0,0x0a00d4b01bbc5dfe,0xe54df0908090702b,0x06b5b5df3b3df02b,0xa0a080939b161605,0x01bcc5df4b3df04b,0xdf5b3df02b80a04b,0x6b06b0a02b01bdc5,0x6df052d5df6b5df0,0x2df06b06b256df65,0xa0a04b01b0d5dff9,0xd5df0a2df06b82b0,0x5df056b0a02b01b1,0xd5df8d5df0901b2d,0xdfea4dfda2df01b9,0x4df204dfb42dfb26,0x2b454df0906b08a4,0x0a0a7b5df06b3df3,0xa4df356df0a04b05,0x304dfc42dfc26dff,0x7b3df32b908b44df,0xb756df050a8b5df0,0xdf0906b0801b0a02,0xfc01b3c3df02be54,0x6c3df02b0e54df90,0x4df0906b0801b01b,0xd0803b04d3c3df16,0xa2df3d5df1a2df08,0x254df080120b4df8,0xfba2df6d5df2a2df,0x0404df21b4df621d,0x54df705df08c44df,0xdf4c3df04cf54df9,0x695df856df3fcab5,0x04df1b2b4df313df,0x5a3e43df1b3535a5,0x4df0d3f1dfa4ba53,0x04dfd42dfe26df3b,0xfda505a0a0d505a6,0x9b99b39b934f1dfa,0x053df546df3535a9,0xa6b5f1dfa4ba535a,0x35a153df646df36b,0x895df36f1dfa4ba5,0xff26df4b4df413df,0xdf3535a804dfe42d,0xa4ba535a353df746,0x39b125b4df07f1df,0x6b4df2b0fd44f030,0xa904dff42df136df,0x04ba2ba505a2b505,0xa2df0509b019b19b,0x7b4df9a2df4d5df3,0x7d5df354df09b012,0xa04df28b4dfca2df,0xdf805df09bd44df0,0x5c3df00d064dfa54,0x9b0d856df05cb5df,0xda505ab04df236df,0x95df04b44fa505a0,0x336df9b4df513df9,0xf0a505c04df052df,0x56df05a553df946d,0xf044fafda4a2df58,0x2b1b51b01b01f76d,0x03523dfb56df06b0,0x56df5a2df956df03,0x9f1dfc56df721dfd,0xdfccb66df266df6b,0x2dff66df566df9e2,0x2df8666df3f2df20,0xfa1f376df766df4f,0xdf076df866df5f2d,0x2df966dfa62df702,0xf09f476dfa66dfb7,0xdf512dfc66df6a2d,0x1df776df576dfd66,0x76dfe12df921df82,0xbf1dfaf1df676df1,0xdf8d14dfec4df72b,0x4b44bf24df1819e4,0x6df450f286df14c7,0x11cf162df466df36,0x13b1cf481b66df6b,0x6f4f76df73b4b44b,0x22dfa76df13b2b7b,0x76dfc76df42b3b41,0x2bd76df3b1a21dfe,0x9286df06b3bcf1df,104923671445]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 668 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[KS,Jc,Jd,Jb,Jf,Je,Ja],[JH,Jc,Jd,Jb,Jf,Je,Ja],[Jj,Jc,Jd,Jb,Jf,Je,Ja],[Jj,Jc,Jd,Jb,Je,Ja],[Jh,Jc,Jd,Jb,Jf,Je,Ja],[Jh,Jc,Jd,Jb,Jf,Ja],[Qw,Jc,Jd,Jb,Jf,Je,Ja],[JN,Jc,Jd,Jb,Jf,Je,Ja],[JJ,Jc,Jd,Jb,Jf,Je,Ja],[Kk,Jc,Jd,Jb,Jf,Je,Ja],[Jt,Jc,Jd,Jb,Jf,Je,Ja],[JP,Jc,Jd,Jb,Jf,Je,Ja],[KD,Jc,Jd,Jb,Jf,Je,Ja],[Jx,Jc,Jd,Jb,Jf,Je,Ja],[JC,Jc,Jd,Jb,Jf,Je,Ja],[Js,Jc,Jd,Jb,Jf,Je,Ja],[JU,Jc,Jd,Jb,Jf,Je,Ja],[J8,Jc,Jd,Jb,Jf,Je,Ja],[Jz,Jc,Jd,Jb,Jf,Je,Ja],[Jl,Jc,Jd,Jb,Jf,Je,Ja],[QA,Jc,Jd,Jb,Jf,Je,Ja],[Qa,Jc,Jd,Jb,Jf,Je,Ja],[Jw,Jc,Jd,Jb,Jf,Je,Ja],[Ji,Jc,Jd,Jb,Jf,Je,Ja],[Qb,Jc,Jd,Jb,Jf,Je,Ja],[Qc,Jc,Jd,Jb,Jf,Je,Ja],[JD,Jc,Jd,Jb,Jf,Je,Ja],[Jc,Jd,Jq,Jb,Jf,Je,Ja],[Jc,Jd,JF,Jb,Jf,Je,Ja],[Jc,Jd,JK,Jb,Jf,Je,Ja],[Jc,Jd,Jv,Jb,Jf,Je,Ja],[Jc,Jd,Jb,Jr,Jf,Je,Ja],[Jc,Jd,Jb,Jy,Jf,Je,Ja],[Jc,Jd,Jb,KP,Jf,Je,Ja],[Jc,Jd,Jb,KQ,Jf,Je,Ja],[Jc,Jd,Jb,Jf,QK,Je,Ja],[Jc,Jd,Jb,Jf,Kq,Je,Ja],[Jc,Jd,Jb,Jf,J2,Je,Ja],[Jc,Jd,Jb,Jf,K9,Je,Ja],[Jc,Jd,Jb,Jf,Je,Ja,Kg],[Jc,Jd,Jb,Jf,Je,Ja,JR],[Jc,Jd,Jb,Jf,Je,Ja,JE],[Jc,Jd,Jb,Jf,Je,Ja,Jg],[Jc,Jd,Jb,Jf,Ja,Jm],[Jc,Jd,Jb,Je,Ja,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 668) (nx := stop_x_8) (decHints stop_P 2153 [0xf2df152df6bbf2df,0x092df992df6b10f7,0xdf6b2b6ba6b4b6ba,0xb1f22f041f42f0e2,0xa1f51fc0f01f0303,0xb32df72f6b31f32f,0x2df02b06b19f50f0,0x2dfd1fc1f2bb0f25,0x02b04b0a0a04b038,0xf4e2dfe1f02b0a0a,0x9f03fc4fc6f81fb4,0x3fd4fb6fd6f03030,0x1fc1f0303a4f4cf1,0x92f71f60f11fe1fd,0xc32df4bd0fe6f61f,0x0af82dfa92df4b6b,0x5f90f79f6cf4ba2b,0xc2f73f03027ff1f1,0x57f03037f2b0df4b,0xfc3fe0f4bfd4ba2f,0xdf4be4f93f023f45,0xdffd9cf67f83f6a0,0x4b4f2df45fc3f4b0,0xf33facf7cf05f8cf,0x89f47f63ffd25f5c,0xfd43f35f4b59fa1f,0xfd69f53fa3f4bb2f,0x4f61fb3faa0df49f,0xf2b39f17f77fbcff,0x2dfb92df2b6bd32d,0x7ff9f2ba2b4b0ae8,0xb5d2b5b30ecf97ff,0x2b5b302bd9f0e3f2,0xd2be2f08d0df2b5d,0x2b5d2b17f08f02b5,0x5ff3fe7f4d0dfd7f,0xafb9f85f2b5d91fa,0xb5f75fc9fd2ff2f0,0xf31f4afc7ffcf87f,0xafb7f2af65f04fe9,0x9f4e0df95f9c0df5,0xfd0f14f9d0dfd3fa,0x9fe4f18fc5f1afa7,0xdfa2b352df6b55f3,0x2df1d2df472dfd92,0xa28f38f36b4b6bac,0xdf87f27fa7af3d5f,0xdfa4b452dfa6bf32,0xf0dff5f39c2df2d2,0xf0dfe5f48fbf0df7,0xdf001df9af324fa9,0x0df3aaf5f0dfa8f0,0x6b042dfa9f37fa6f,0x2b4c372dff92df2b,0xf801df8c2df3d2df,0x2beafa601dfcaf78,0xa2b68fa2bdaf058f,0xa2be0fa16f0c01df,0xa2b752dfa6b242df,0xd4f2df172df1a2df,0xf36f0bf4b5c2dfa5,0x05afaf26f511df46,0xfa505a34f611df35,0x6b2b852df6b55f23,0xb6ba6b4b6ba7b2df,0x88f7a2df4d2df6b2,0x1df21f911df1b21f,0x21fb11df8a11df32,0xf1b1bfc11df521df,0x03f021df1b82bfe5,0xdf221dfcaf8121df,0x6f33f90f821df621,0x2f97f721df421df2,0xd4ba4b6b342df4bd,0xd2df4be92df2b4b5,0x1df1bf21df0a2df5,0x21df031df0a04bd2,0x131df0a05f0df4be,0xdf4bc21df1b231df,0xf2bd3f331df5b431,0xb4b0a2ba2b6b442d,0xb31dfc92df6d2df2,0x31df0a0a0931df1b,0x5d2b1ba02ba31dfc,0x9fe31df01b0d31df,0x2dfd41df6b52b5d4,0xd6ba41df811df564,0x11df5a52dfe41df4,0xf4b4e2dfb8f1b4d7,0xfa51cfa261df951d,0x272df4b351df251d,0xdffc5d061dffc2b5,0x5972df2b651df551,0xff41df4d382df98f,0x641df1b941df241d,0x1df7afa51dfb41df,0xf5841dffcc41df74,0x341df1b4dc0fd51d,0xdffc441dfb51df4d,0x051df5e51df4d541,0xfc21df6f0df1b3bf,0x8f1b98f51bfc451d,0xffca8f71f60f11fb,0xa2f361dff51df516,0xa7fe2f161dffcf4f,0x52df2a2df6b10f6b,0xdf6b2b4c2b4b6bab,0x71df6b2bd52df7d2,0x0fb71df6b4c2b4b4,0x0df671df4b371df1,0x71df571df2b82b7f,0x8f4b2b8241df81f7,0xf82b36f05fa71dfc,0xb271df8b9f2b971d,0xf61df742df481df6,0x4bd8f10f181df4bf,0xc2b4bee0dfa881df,0x1dfd71dfc71df2b4,0x1dfb0f94f8d2dfb8,0xf371df10f952df58,0xdf911df781df281d,0xc2b28f981df4bf71,0xb1fc81df381df2b4,0xe71dfd8f10f081df,0x4c2b8f0dfa81df4b,0x91dfd81df681df2b,0x2b4c341dfa4f4cf1,0x34f43f6bfe81df4b,0x4b4c65f2b5bf4c2b,0xdf3a2df4b6b842df,0x4b552df2b4b5db42,0xfa91df652df9d2df,0x30891dfa11dfd91d,0x791df4be8fb91df0,0x1df441dfc91df030,0xc6bb7fe91df04bf9,0xa4b4c2b4c2b6b2b4,0xf5a1df4c2b4c2b4b,0x303a1dfb11df8a1d,0xf2b4a1df6a1df030,0xdf7a1df030302a1d,0x52b4cb2f9a1df541,0xf6b056f5942df06b,0xdf0d71df54b1df10,0xba42df0711df54a2,0xba0be2dfa1b1df04,0xdf02bd42dfca1df4,0xdfda1df2b4c5dfa1,0xba1df3b1df10fe42,0x0307bfc11dfea1df,0x1dfe71df10f50503,0x30304b1df2a1df79,0x1df53f2b1df05050,0x2df6d1df99c0df0b,0x4bf954f3c1df2b7b,0xfa9aac1df4b96b7d,0x1c1df6d2b94b0c1d,0x2dffc1dfdb1df92b,0xb542df2c1df50fad,0xb9471df6b5d1df96,0x96b988f6b6d1df96,0x96b9fb1df6b96d6b,0x71df7c1df7deb1df,0x1df6d891dfbc1dff,0xc1df7bf0d1df7d3a,0xd21df9f0dfcc1df4,0xc1df931df6d5c1df,0xdf641df09f1d1df6,0x1df9c1df601df8c1,0xfaf5cf15f4d1df2d,0xc9fecf3d1dfdc1df,0xb0af12df5a2df4ba,0x96b142dfbd2df4b2,0x1df6b0a0a6b4b96b,0xdf0a04bcd1df90dd,0x04b0e1df741dfed1,0x6a2df2bafcffd1df,0xcd2df2b4b0ae12df,0x5d6b9a09898e32df,0xf3e1df080a02b908,0x3f4e1df02b5d841d,0x0e2dfef1df92b5d6,0x56f5e52dfde1df2b,0xdf0f1dfdb1df530f,0x2df7e1df811df8a2,0xfacf1df3f1df4bd1,0xae1df9e1dfa5ce2d,0xf1df8d2b5422df4b,0xf2bce1dff8f8d5da,0xe1df6b96b96b722d,0xe1df6beb1df96b96,0xb98d6bcd1df96b98,0xf30f41f6bef1df96,0xde8f4f1df081df8b,0xf57f1df30f4a1df8,0x21df9af5f1dfee1d,0x4f5a31df8dfe1dfe,0xf5daf8d2f1dfb6f4,0xd59fc2fdf1df9f1d,0xdf6be9fd9fbf1df8,0x1df6b10f8f2df162,0x6b2b6ba6b4b6baec,0xfb12dfc02dfdd2df,0x012dfcc6e1dfc12d,0x8a91df312df281df,0xa1df612dfcc5a1df,0xbf0df412dfd02dfb,0xb31df8e02dff21df,0xdf941dfc6fabf9bf,0x2df212df801df112,0x46f7cf6cfa12df81,0x0aff9f912df512df,0xb5d9d1dfba2df4ba,0xfed2df4ba02df2b4,0x4b8e1df6ba6bb02d,0xf4bb41df122df080,0x75f222df0322dfea,0xb0a8d1dfea2df2ba,0xa6b902dffd2df2b4,0xdf522df080a02b6b,0xb2b5d25f622dfc41,0xf2b2df6b2b462df6,0xdf4b6bde2dfa7d1d,0x5e1df2b6b5d6b1e1,0xd1dffb1df6f1df6b,0xdfa22df64f332dfd,0xdf8b91dfc22df381,0x22df5e22df64f6a1,0xdf031df24fd22df8,0xd6fbbf5c31df8922,0x2dfcbf558f8b22df,0xfe3fdbf847f73f23,0xb12df6b2b6b10fc7,0x4b6b94b5d1df96b9,0x6baf2df96b2b4c2b,0xdf9f2df10f6b942f,0xdf9062dff52df3b1,0x4bfb21dfa21df4c2,0xf2b4c2b4b8afa94b,0xf1e2df9362df262d,0xf662df4b56f62f52,0x4ffbfebf2b4c2bf5,0x62df4b2b4cf41dfb,0x4c2b0bf8cfa62df8,0xdf4b4c85f2b962df,0x62dfd02df4b6baa2,0x22df0a04c1df1bfd,0xb2b0a4ba4bee1df8,0xf62dfe61df2e2df4,0x1dfc62dfb62df0a0,0xb072df68f4b3bf05,0xda2df2b95fe62df5,0xbf772dfe02df2b6b,0x922df0a0a05c1df2,0x2b4b0a2ba2bfe1df,0xb5d0a0d61df3e2df,0x2b5d451df0672df2,0xf3d2b5d69f872df0,0xfa72df6b5571dfeb,0xfdb1df5921df1b2d,0xc1df021dfb72df9b,0xdfd5ff72df122df6,0x53e1dfec522dfed1,0xfc72df3d01f482df,0x72df3dd71df5eb2d,0xc91df082df681dfd,0xf5582df3d7a1dfec,0xf182df4b82fd1fc1,0x31dfa5ee2dfab82d,0x2b5731df4b631df5,0xf31dfec5d982dfec,0x98f5141df2b041df,0xfc62dfb62dfc51df,0x31df131dfaaf282d,0x2dfd31dfec672df2,0xfc1fd82df882df68,0x1dfece72df98f5d1,0x57fc82df782df5c0,0xd0dfa82dfecaa0df,0xdf6b96b96b9d0df8,0xdfec1df6d1df9c12,0x6b9bd6b96b96b6d1,0xfad781df1bad96b9,0xfad4c2df910fc42d,0xdf591df491df391d,0xfbdd91df5b2df691,0xea1df8b2dfad8a1d,0x72df48f1bd62df6b,0x2dfc4fb72df1bbd7,0xdf4b9201dfa94b9a,0xffa2df2b9bd2bca2,0xdff6f29f0cf90b2d,0x2df78fbd3b2df811,0xf79fbb2df9b2df4b,0xb2df6b2df511dfac,0xf9f2df10ff2ff7fa,0x022df7c1df1b012d,0xad1df6b4c2df1b6b,0xb38ffb2df4bbd1df,0xf0c2dfa22df2b4c2,0x4bd8fd8f10f8bf22,0xf1b4c2b4b001df1b,0xb13fd4f6f2dfd72d,0xf2b4c2b4b06fa1b4,0x6e2df1bdb2dfcb2d,0xc2b711dfa80df07f,0xf3c2df1c2df4b2b4,0x2c2df4c2b611df35,0xdf112df2b4c04f2b,0x4ba8c1df121df3b2,0xba2b2f1df0b22dfa,0xa2b4ca8f0e72dfa4,0xf212df4b2ba4ba2b,0xdf9c1df221df4b2d,0xf4b5050304b6bcc2,0xf4b505030bafec2d,0xdfae01df2b4b5dcc,0xb91af6c2df34b7c2,0x6ba4ba6b96b96b36,0xfa981dffb2df4b93,0x831df572dfa30a1d,0xff1faa51df3f72df,0x12df4bb5fdcfbc2d,0xbc1df321df5b2df3,0xb4f1df0c22dfa4ba,0xb51df0082dfa4ba4,0xdf32afa4ba4ba4ba,0xf1b412df671df662,0x2df2e1dfa6bacc1d,0xba81df1b5f1df3d2,0x4bf62dfa31a1dfa4,0xf2b0dfa1b3282dfa,0xdf2b4e0df99fdc2d,0x1df421df6b2df512,0xb6bfc2df2b5b30dc,0xd2df2b5b302b5052,0xf2df2ba4b5056af0,0xfe2df0de0df2b4b0,0xdf902b5d3af2bbcf,0x6b96b0b71df6baf2,0xdf9332df6b030309,0xdf0ef1df6f1dfef1,0x1e2df02bc81df0c2,0x82df03035b1df02b,0x192df292dfd51df4,0x561df661df50f0cf,0x04b0a04b89f1f2df,0xb0a02b4af7e2df0a,0x2df612df10f6ba02,0x30300d1df521df8b,0x432df7f1dfe22df0,0xf002df6b1e2df06b,0xb1df4b1df10fff1d,0xe51df582df030304,0xf6e2df392df492df,0xf2df761df861dfb0,0x2df0a04ba04ba3f2,0xbf04c2b4c2b5af8e,0x1d1df1babf771dff,0x532df44fbbf03030,0x0cf0632df732df6b,0x02df102df202df6b,0xdf6f2df1b0302df4,0x42df10f0191dfd81,0xf6b1df02b6e2df0f,0x2df03037b1df8b1d,0xbe1fd82df882df68,0x2df0b8fc51dfb8f1,0xf0a04b0a04bb3f3f,0xa02b0a02b14f9e2d,0xfc8f862dfe1f82f3,0xdf621df9b2df812d,0xbf0e1df322dfa2d1,0x932dfa6ba9f1df0c,0xc2df0d702df502df,0xa2b0f91dfae81df1,0xdfbb1df9b1dfa10f,0xdf0782df431df072,0xdf792df592dfaf51,0xc3f7c2dfb61df961,0xf962df4c4bc5f45f,0xdfab2df912df971d,0xdfa222df3d1df721,0xdf32f7e2dfdbffd1,0xa5bf2c2df4c5dbf1,0xb1df8e2df4ce91df,0xdf331dfae62df5d0,0x161dfe6f9e2dfa82,0x93f5f2dfa6c2df5d,0xfa62df0d3af5d77f,0xdfbb2dfa12dfa71d,0xdfa622df4d1df821,0x51f1f2df232df4e1,0xfa32df832dfdf1df,0x3c2df0d802df602d,0x2f2df0d9a1dfa6bf,0xab1dfa052df2b1df,0xfe31df872dfcb1df,0x61df92f3f2dfc82d,0xa61df892df692df3,0xf5f2dffe2dfc61df,0x0045fccfc3f18f08]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 45 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jc,Jd,Jb,Jf,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 45) (nx := stop_x_9) (decHints stop_P 52 [0xfa4f62fd6f10f17f,0x1f82f09f11f32fc1,0xfc6f81f5db6f71fb,0x1fd1f10f4cf94f13,0xf10f03f5dd0fe1f6,0x1f41fe6f19f60f29,0xff6fb4f42f5d72f5,0x7fd4f01fc4f52fb0,0x92f22fa1f50fe4f0,0x00000c0f31fa80df]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17144620962407227392
def wit : Circuit := ⟨[⟨.or, [4,5]⟩,⟨.or, [2,5]⟩,⟨.and, [0,2]⟩,⟨.or, [3,5]⟩,⟨.and, [8,9]⟩,⟨.or, [0,2]⟩,⟨.not, [11]⟩,⟨.or, [1,12]⟩,⟨.and, [13,7]⟩,⟨.not, [9]⟩,⟨.or, [14,15]⟩,⟨.and, [16,6]⟩,⟨.or, [10,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 24) (p2 := 56) (p3 := 57) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_132919__k13

theorem PEqualNP.Outside.V_meta_132919__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17144620962407227392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17144620962407227392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132919__k13.upper, PEqualNP.Outside.V_meta_132919__k13.lower⟩
