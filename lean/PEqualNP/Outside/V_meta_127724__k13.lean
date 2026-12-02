import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127724__k13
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


def w0 : Nat := 0xcc00cc

def w1 : Nat := 0xc0c0c0c

def w2 : Nat := 0x44444444

def w3 : Nat := 0x54545454

def w4 : Nat := 0x55445544

def w5 : Nat := 0x55554444

def w6 : Nat := 0x88888888

def w7 : Nat := 0xaaaaaaaa

def w8 : Nat := 0xaeaeaeae

def w9 : Nat := 0xafafaeae

def w10 : Nat := 0xc4c4c4c4

def w11 : Nat := 0xcc44cc44

def w12 : Nat := 0xcccccccc

def w13 : Nat := 0xeeeeeeee

def w14 : Nat := 0xf0f0f0f0

def w15 : Nat := 0xf0f0fcfc

def w16 : Nat := 0xf4f4f4f4

def w17 : Nat := 0xfafafafa

def w18 : Nat := 0xfcfcfcfc

def w19 : Nat := 0xffccffcc

def w20 : Nat := 0xffffcccc

def w21 : Nat := 0xfffff0f0

def w22 : Nat := 0xaaaa0000aaaa

def w23 : Nat := 0xafaf0000aaaa

def w24 : Nat := 0xcccc0000cccc

def w25 : Nat := 0xcccc04048c8c

def w26 : Nat := 0xfff00000fff0

def w27 : Nat := 0xffff00000000

def w28 : Nat := 0xffff0000aaaa

def w29 : Nat := 0xffff0000eeee

def w30 : Nat := 0xffff0000fafa

def w31 : Nat := 0xffff0000ffaa

def w32 : Nat := 0x44004400440044

def w33 : Nat := 0xaa00aa00aa00aa

def w34 : Nat := 0xaa00aa00ee00ee

def w35 : Nat := 0xaa00aacceeccee

def w36 : Nat := 0xcc00cc00cc00cc

def w37 : Nat := 0xf000f000f000f0

def w38 : Nat := 0xfa00fa00fa00fa

def w39 : Nat := 0xff00cc00aa0088

def w40 : Nat := 0xff00cc00ff00cc

def w41 : Nat := 0xff00f000ff00f0

def w42 : Nat := 0xff00ff00000000

def w43 : Nat := 0xff00ff00aa00aa

def w44 : Nat := 0xff00ff00ee00ee

def w45 : Nat := 0xff00ff00fa00fa

def w46 : Nat := 0xff00ff00ff0000

def w47 : Nat := 0xff00ff00ff00aa

def w48 : Nat := 0x300030003000300

def w49 : Nat := 0x404040404040404

def w50 : Nat := 0x500050005000500

def w51 : Nat := 0xa0a0a0a0a0a0a0a

def w52 : Nat := 0xa0a0a0a0e0e0e0e

def w53 : Nat := 0xa0a0a0acececece

def w54 : Nat := 0xaaa0aaa0aaa0aaa

def w55 : Nat := 0xc0c0c0c0c0c0c0c

def w56 : Nat := 0xc0c0c0caeaeaeae

def w57 : Nat := 0xc0f0c0f0c0e0c0e

def w58 : Nat := 0xe0e0e0e0e0e0e0e

def w59 : Nat := 0xf000f000f000f00

def w60 : Nat := 0xf0a0f0a0f0a0f0a

def w61 : Nat := 0xf0f0c0c0f0f0c0c

def w62 : Nat := 0xf0f0f0f00000000

def w63 : Nat := 0xf0f0f0f02020202

def w64 : Nat := 0xf0f0f0f04040404

def w65 : Nat := 0xf0f0f0f0a0a0a0a

def w66 : Nat := 0xf0f0f0f0c0c0c0c

def w67 : Nat := 0xf0f0f0f0e0e0e0e

def w68 : Nat := 0xf0f0f0f0f0f0000

def w69 : Nat := 0xf0fafaf0000aaaa

def w70 : Nat := 0x1010101010101010

def w71 : Nat := 0x1100110011001100

def w72 : Nat := 0x2222222222222222

def w73 : Nat := 0x2322232223222322

def w74 : Nat := 0x2323232322222222

def w75 : Nat := 0x2a2a2a2a2a2a2a2a

def w76 : Nat := 0x2f2f2f2f22222222

def w77 : Nat := 0x3030303030303030

def w78 : Nat := 0x3232323232323232

def w79 : Nat := 0x3300330033003300

def w80 : Nat := 0x3322332233223322

def w81 : Nat := 0x3330333033303330

def w82 : Nat := 0x3333333300000000

def w83 : Nat := 0x3333333322222222

def w84 : Nat := 0x3333333366666666

def w85 : Nat := 0x4444444444444444

def w86 : Nat := 0x44444444cccccccc

def w87 : Nat := 0x4c4c4c4c4c4c4c4c

def w88 : Nat := 0x5050505050505050

def w89 : Nat := 0x5050505054545454

def w90 : Nat := 0x5454545454545454

def w91 : Nat := 0x5500550055005500

def w92 : Nat := 0x5544554455445544

def w93 : Nat := 0x5550555055505550

def w94 : Nat := 0x5555444455554444

def w95 : Nat := 0x5555505055555050

def w96 : Nat := 0x5555555500000000

def w97 : Nat := 0x5555555504040404

def w98 : Nat := 0x5555555544444444

def w99 : Nat := 0x5555555555005500

def w100 : Nat := 0x5555555555550000

def w101 : Nat := 0x8888888888888888

def w102 : Nat := 0x88888888cccccccc

def w103 : Nat := 0x8c8c8c8c88888888

def w104 : Nat := 0x8c8c8c8c8c8c8c8c

def w105 : Nat := 0x8f8f8f8f88888888

def w106 : Nat := 0xa0a0a0a0a0a0a0a0

def w107 : Nat := 0xa2a2a2a2a2a2a2a2

def w108 : Nat := 0xaaaa0000aaaa0000

def w109 : Nat := 0xaaaa0000aaaaaaaa

def w110 : Nat := 0xaaaa0000eeeecccc

def w111 : Nat := 0xaaaa8888ffffcccc

def w112 : Nat := 0xaaaaaaaa00000000

def w113 : Nat := 0xaaaaaaaa22222222

def w114 : Nat := 0xaaaaaaaa66666666

def w115 : Nat := 0xaaaaaaaaaaaaaaaa

def w116 : Nat := 0xaaaaaaaaaeaeaeae

def w117 : Nat := 0xaaaaaaaaeeeeeeee

def w118 : Nat := 0xaaaaaaaafefefefe

def w119 : Nat := 0xaaaaaaaaffffeeee

def w120 : Nat := 0xaaaaaaaafffffafa

def w121 : Nat := 0xaaaaeeeeaaaaeeee

def w122 : Nat := 0xaaaaffffaaaaaaaa

def w123 : Nat := 0xaafaaafaaafaaafa

def w124 : Nat := 0xaaffaaffaaaaaaaa

def w125 : Nat := 0xaeaeaeaeaeaeaeae

def w126 : Nat := 0xafaaafaaafaaafaa

def w127 : Nat := 0xafaf8c8caaaa8888

def w128 : Nat := 0xafafaeaeafafaeae

def w129 : Nat := 0xafafafafaaaaaaaa

def w130 : Nat := 0xafafafafaeaeaeae

def w131 : Nat := 0xafafafafafafaaaa

def w132 : Nat := 0xb0b0b0b0b0b0b0b0

def w133 : Nat := 0xbabababababababa

def w134 : Nat := 0xbb00bb00bb00bb00

def w135 : Nat := 0xbbaabbaabbaabbaa

def w136 : Nat := 0xbbbb0000bbbb0000

def w137 : Nat := 0xbbbbbbbbaaaaaaaa

def w138 : Nat := 0xc0c0c0c0c0c0c0c0

def w139 : Nat := 0xc0c0c0c0c4c4c4c4

def w140 : Nat := 0xc0c0c0c0cccccccc

def w141 : Nat := 0xc4c4c4c4c4c4c4c4

def w142 : Nat := 0xc8c8c8c8c8c8c8c8

def w143 : Nat := 0xcc00cc00cc00cc00

def w144 : Nat := 0xcc00cc00cc44cc44

def w145 : Nat := 0xcc00cc00cccccccc

def w146 : Nat := 0xcc04cc04cc04cc04

def w147 : Nat := 0xcc44cc44cc44cc44

def w148 : Nat := 0xcc88cc88cc88cc88

def w149 : Nat := 0xcccccccc00000000

def w150 : Nat := 0xcccccccc04040404

def w151 : Nat := 0xcccccccc08080808

def w152 : Nat := 0xcccccccc44444444

def w153 : Nat := 0xcccccccc88888888

def w154 : Nat := 0xccccccccc8c8c8c8

def w155 : Nat := 0xcccccccccc00cc00

def w156 : Nat := 0xcccccccccc88cc88

def w157 : Nat := 0xcccccccccccc0000

def w158 : Nat := 0xcccccccccccccccc

def w159 : Nat := 0xccfcccfcccfcccfc

def w160 : Nat := 0xccfeccfeccfeccfe

def w161 : Nat := 0xccffccffcceeccee

def w162 : Nat := 0xcfcccfcccfcccfcc

def w163 : Nat := 0xdc50dc50dc50dc50

def w164 : Nat := 0xdcdcdcdcdcdcdcdc

def w165 : Nat := 0xddccddccddccddcc

def w166 : Nat := 0xdddddddd00000000

def w167 : Nat := 0xe0e0e0e0e0e0e0e0

def w168 : Nat := 0xe0e0e0e0eeeeeeee

def w169 : Nat := 0xeaeaeaeaeaeaeaea

def w170 : Nat := 0xeaeaeaeaeeeeeeee

def w171 : Nat := 0xee00ee00ee00ee00

def w172 : Nat := 0xeeaaeeaaeeeeeeee

def w173 : Nat := 0xeeeeeeeeaaaaaaaa

def w174 : Nat := 0xeeeeeeeeeeaaeeaa

def w175 : Nat := 0xeeeeeeeeeeeeeeee

def w176 : Nat := 0xf000f000f000f000

def w177 : Nat := 0xf0a0f0a0f0a0f0a0

def w178 : Nat := 0xf0c0f0c0f0c0f0c0

def w179 : Nat := 0xf0f0c0c0ffffcccc

def w180 : Nat := 0xf0f0f0f000000000

def w181 : Nat := 0xf0f0f0f0f0f0f0f0

def w182 : Nat := 0xf0f0f0f0f8f8f8f8

def w183 : Nat := 0xf0f0f0f0fafafafa

def w184 : Nat := 0xf0f0f0f0fcfcfcfc

def w185 : Nat := 0xf0f0f3f300000000

def w186 : Nat := 0xf0f0fafaf0f0fafa

def w187 : Nat := 0xf0f0fcfcf0f0fcfc

def w188 : Nat := 0xf2f2f2f2f2f2f2f2

def w189 : Nat := 0xf3f0f3f0f3f0f3f0

def w190 : Nat := 0xf3f3f3f3a2a2a2a2

def w191 : Nat := 0xf4f4f4f4f4f4f4f4

def w192 : Nat := 0xf5f0f5f0f5f0f5f0

def w193 : Nat := 0xf5f5f5f500000000

def w194 : Nat := 0xf8f8f8f8f8f8f8f8

def w195 : Nat := 0xfa00fa00fa00fa00

def w196 : Nat := 0xfafa0000fafa5050

def w197 : Nat := 0xfafaf0f0fafaf0f0

def w198 : Nat := 0xfafafafafafafafa

def w199 : Nat := 0xfafafbfbaaaaaaaa

def w200 : Nat := 0xfc00fc00fc00fc00

def w201 : Nat := 0xfcfcfcfca8a8a8a8

def w202 : Nat := 0xfcfcfcfcfcfcfcfc

def w203 : Nat := 0xfef0fef0fef0fef0

def w204 : Nat := 0xfefefefefefefefe

def w205 : Nat := 0xff00cc00ff55cc44

def w206 : Nat := 0xff00ff00aa00aa00

def w207 : Nat := 0xff00ff00ee44ee44

def w208 : Nat := 0xff00ff00ff00ff00

def w209 : Nat := 0xff00ff00ff44ff44

def w210 : Nat := 0xff00ff00ffccffcc

def w211 : Nat := 0xff00ffffff00ffaa

def w212 : Nat := 0xff04ff04ff04ff04

def w213 : Nat := 0xff05cc04ff05cc04

def w214 : Nat := 0xff44ff44ff44ff44

def w215 : Nat := 0xff55ff55ff00ff00

def w216 : Nat := 0xffaaffaaffaaffaa

def w217 : Nat := 0xffccffccaa88aa88

def w218 : Nat := 0xffccffccff00ff00

def w219 : Nat := 0xffccffccff88ff88

def w220 : Nat := 0xffccffccffccffcc

def w221 : Nat := 0xfff0fff0fff0fff0

def w222 : Nat := 0xffff0000aaaa0000

def w223 : Nat := 0xffff0000fafa5050

def w224 : Nat := 0xffff0000ffff0000

def w225 : Nat := 0xffff0000ffff4444

def w226 : Nat := 0xffff4444ffff4444

def w227 : Nat := 0xffffaaaaffffaaaa

def w228 : Nat := 0xffffcc00ffffcc44

def w229 : Nat := 0xffffcc04ffffcc04

def w230 : Nat := 0xffffccccaaaa8888

def w231 : Nat := 0xffffccccbbbb8888

def w232 : Nat := 0xffffccccfafac8c8

def w233 : Nat := 0xffffccccffffcccc

def w234 : Nat := 0xfffff0f0fffff0f0

def w235 : Nat := 0xffffffff00000000

def w236 : Nat := 0xffffffff0000aaaa

def w237 : Nat := 0xffffffff0000cccc

def w238 : Nat := 0xffffffff00aa00aa

def w239 : Nat := 0xffffffff04040404

def w240 : Nat := 0xffffffff0a0a0a0a

def w241 : Nat := 0xffffffff0c0c0c0c

def w242 : Nat := 0xffffffff0e0e0e0e

def w243 : Nat := 0xffffffff0f0f0c0c

def w244 : Nat := 0xffffffff22222222

def w245 : Nat := 0xffffffff44444444

def w246 : Nat := 0xffffffff88888888

def w247 : Nat := 0xffffffffaaaaaaaa

def w248 : Nat := 0xffffffffaeaeaeae

def w249 : Nat := 0xffffffffc8c8c8c8

def w250 : Nat := 0xffffffffcccccccc

def w251 : Nat := 0xffffffffeeeeeeee

def w252 : Nat := 0xfffffffff0f0f0f0

def w253 : Nat := 0xfffffffff2f2f2f2

def w254 : Nat := 0xfffffffffafafafa

def w255 : Nat := 0xffffffffff00ff00

def w256 : Nat := 0xffffffffffaaffaa

def w257 : Nat := 0xffffffffffff0000

def w258 : Nat := 0xffffffffffffaaaa

def n11_T : Nat := 0xbcbcbcbcbcbcbcbc
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [4,8,16,32,0x80]
def n11_QM : List Nat := [1,2,64]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 7 5 3 8 0x1249 0x7fff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d1_0 : List (List Nat) := [[w87,w181]]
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
def n11_d2_0 : List (List Nat) := [[w101,w158,w181],[w85,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2_0 : LevelN true n11_T 2 n11_d2_0 :=
  levelStep_fast (nl := 1) (nx := n11_x1) (hintWords 2 64 [1]) n11_cfg n11_l1 n11_len1 rfl (by decide +kernel)
def n11_d2 : List (List Nat) := n11_d2_0
theorem n11_l2 : LevelN true n11_T 2 n11_d2 := n11_l2_0
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 2 = n11_d2.length := by decide +kernel
def n11_d3_0 : List (List Nat) := [[w115,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 :=
  levelStep_fast (nl := 2) (nx := n11_x2) (hintWords 4 32 [0xe4]) n11_cfg n11_l2 n11_len2 rfl (by decide +kernel)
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

def n12_T : Nat := 0x9a9a9a9a9a9a9a9a
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,16,0x80]
def n12_QM : List Nat := [1,4,32,64]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 15 4 4 16 0x1111 0xffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d1_0 : List (List Nat) := [[w77,w115]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1_0 : LevelN true n12_T 1 n12_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_d1 : List (List Nat) := n12_d1_0
theorem n12_l1 : LevelN true n12_T 1 n12_d1 := n12_l1_0
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 1 = n12_d1.length := by decide +kernel
def n12_d2_0 : List (List Nat) := [[w115,w138,w181],[w115,w158,w202],[w77,w115,w158],[w77,w115,w181],[w77,w115]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2_0 : LevelN true n12_T 2 n12_d2_0 :=
  levelStep_fast (nl := 1) (nx := n12_x1) (hintWords 2 64 [0]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_d2 : List (List Nat) := n12_d2_0
theorem n12_l2 : LevelN true n12_T 2 n12_d2 := n12_l2_0
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 5 = n12_d2.length := by decide +kernel
def n12_d3_0 : List (List Nat) := [[w115,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 5) (nx := n12_x2) (hintWords 8 21 [0x4688]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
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

def n13_T : Nat := 0x1a1a1a1a1a1a1a1a
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,16]
def n13_QM : List Nat := [1,4,32,64,0x80]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 31 3 5 32 0x421 0x7fff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d1_0 : List (List Nat) := [[w115,w132],[w169,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l1_0 : LevelN true n13_T 1 n13_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n13_cfg (LevelN_nil true n13_T 0) rfl rfl (by decide +kernel)
def n13_d1 : List (List Nat) := n13_d1_0
theorem n13_l1 : LevelN true n13_T 1 n13_d1 := n13_l1_0
def n13_x1 := toC16 n13_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len1 : 2 = n13_d1.length := by decide +kernel
def n13_d2_0 : List (List Nat) := [[w115,w175,w181],[w85,w115,w181],[w115,w138,w181],[w77,w115,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2_0 : LevelN true n13_T 2 n13_d2_0 :=
  levelStep_fast (nl := 2) (nx := n13_x1) (hintWords 2 64 [2]) n13_cfg n13_l1 n13_len1 rfl (by decide +kernel)
def n13_d2 : List (List Nat) := n13_d2_0
theorem n13_l2 : LevelN true n13_T 2 n13_d2 := n13_l2_0
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 4 = n13_d2.length := by decide +kernel
def n13_d3_0 : List (List Nat) := [[w115,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 :=
  levelStep_fast (nl := 4) (nx := n13_x2) (hintWords 4 32 [0xe4]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)

def n14_T : Nat := 0x19aa19aa19aa19aa
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,11,15),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n14_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n14_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s2 : SliceProp true n14_R n14_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n14_B n11_B n11_L (by decide +kernel)
def n14_Z : List SliceD := [(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[2,0,1],true)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n14_s0
  · exact n14_s1
  · exact n14_s2
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(2,[]),(1,[(3,0,1),(2,2,3)]),(1,[(3,0,1)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,3,5,7,8,11,12],[0,2,4,6,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,32,0x80,0x100,0x800,0x1000]
def n14_QM : List Nat := [1,4,16,64,0x200,0x400,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d3_0 : List (List Nat) := [[w115,w134,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
def n14_d4_0 : List (List Nat) := [[w101,w115,w158,w181,w208],[w115,w158,w175,w181,w208],[w72,w115,w158,w181,w208],[w85,w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 :=
  levelStep_fast (nl := 1) (nx := n14_x3) (hintWords 8 21 [0xb99040281]) n14_cfg n14_l3 n14_len3 rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 4 = n14_d4.length := by decide +kernel
def n14_d5_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 :=
  levelStep_fast (nl := 4) (nx := n14_x4) (hintWords 16 16 [0x1033330000109876,0x303333330000]) n14_cfg n14_l4 n14_len4 rfl (by decide +kernel)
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

def n15_T : Nat := 0x9898989898989898
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,16,0x80]
def n15_QM : List Nat := [1,2,4,32,64]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 31 3 5 32 0x421 0x7fff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d1_0 : List (List Nat) := [[w78,w115]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l1_0 : LevelN true n15_T 1 n15_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 0) rfl rfl (by decide +kernel)
def n15_d1 : List (List Nat) := n15_d1_0
theorem n15_l1 : LevelN true n15_T 1 n15_d1 := n15_l1_0
def n15_x1 := toC16 n15_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len1 : 1 = n15_d1.length := by decide +kernel
def n15_d2_0 : List (List Nat) := [[w115,w158,w198],[w77,w115,w158]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2_0 : LevelN true n15_T 2 n15_d2_0 :=
  levelStep_fast (nl := 1) (nx := n15_x1) (hintWords 2 64 [0]) n15_cfg n15_l1 n15_len1 rfl (by decide +kernel)
def n15_d2 : List (List Nat) := n15_d2_0
theorem n15_l2 : LevelN true n15_T 2 n15_d2 := n15_l2_0
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 2 = n15_d2.length := by decide +kernel
def n15_d3_0 : List (List Nat) := [[w115,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 2) (nx := n15_x2) (hintWords 4 32 [0x6c]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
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

def n17_T : Nat := 0x2c202c202c202c2
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xff,4,[1,2,0],false) :=
  mkSlice (w := 0) n17_B n15_B n15_L (by decide +kernel)
def n17_Z : List SliceD := [(0xff,4,[1,2,0],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,6,7,9],[0,2,3,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,64,0x80,0x200]
def n17_QM : List Nat := [1,4,8,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d4_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x924688]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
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

def n19_T : Nat := 0x989a989a989a989a
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n19_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n19_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s2 : SliceProp true n19_R n19_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n19_B n15_B n15_L (by decide +kernel)
def n19_Z : List SliceD := [(0x3333,4,[2,3,0],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n19_s0
  · exact n19_s1
  · exact n19_s2
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(2,[(1,0,2),(3,1,3)]),(2,[(1,0,2)]),(2,[(3,0,2)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[1,3,4,7,11,12,15],[0,2,5,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,16,0x80,0x800,0x1000,0x8000]
def n19_QM : List Nat := [1,4,32,64,0x100,0x200,0x400,0x2000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d3_0 : List (List Nat) := [[w78,w115,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [3]) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
def n19_d4_0 : List (List Nat) := [[w106,w115,w158,w181,w208],[w115,w158,w181,w198,w208],[w51,w115,w158,w181,w208],[w88,w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 :=
  levelStep_fast (nl := 1) (nx := n19_x3) (hintWords 8 21 [0xa80414c50]) n19_cfg n19_l3 n19_len3 rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 4 = n19_d4.length := by decide +kernel
def n19_d5_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5_0 : LevelN true n19_T 5 n19_d5_0 :=
  levelStep_fast (nl := 4) (nx := n19_x4) (hintWords 16 16 [0x1100002098761111,0x2000001000001111]) n19_cfg n19_l4 n19_len4 rfl (by decide +kernel)
def n19_d5 : List (List Nat) := n19_d5_0
theorem n19_l5 : LevelN true n19_T 5 n19_d5 := n19_l5_0
def n19_x5 := toC16 n19_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len5 : 1 = n19_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 :=
  lowSearch n19_B n19_l5 (by decide +kernel)

def n20_T : Nat := 0x246024602460246
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n20_B n13_B n13_L (by decide +kernel)
def n20_Z : List SliceD := [(0xf0f,4,[0,3,1],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,64,0x200]
def n20_QM : List Nat := [1,8,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d4_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 1 = n20_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 :=
  lowSearch n20_B n20_l4 (by decide +kernel)

def n26_T : Nat := 0xacacacacacacacac
def n26_R : List Nat := [0,1,2]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,32,0x80]
def n26_QM : List Nat := [1,2,16,64]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 15 4 4 16 0x1111 0xffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d2_0 : List (List Nat) := [[w115,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l2_0 : LevelN true n26_T 2 n26_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 1) rfl rfl (by decide +kernel)
def n26_d2 : List (List Nat) := n26_d2_0
theorem n26_l2 : LevelN true n26_T 2 n26_d2 := n26_l2_0
def n26_x2 := toC16 n26_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len2 : 1 = n26_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 3 :=
  lowSearch n26_B n26_l2 (by decide +kernel)

def n27_T : Nat := 0xa8aca8aca8aca8ac
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d3_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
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

def n28_T : Nat := 0xa8acacaca8acacac
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,18,26),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n28_B n26_B n26_L (by decide +kernel)
def n28_Z : List SliceD := [(0xff,3,[0,1,2],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[2,3,5,7,10,11,13,15,18,19,21,23,27,29,31],[0,1,4,6,8,9,12,14,16,17,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,32,0x80,0x400,0x800,0x2000,0x8000,0x40000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n28_QM : List Nat := [1,2,16,64,0x100,0x200,0x1000,0x4000,0x10000,0x20000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d4_0 : List (List Nat) := [[w115,w158,w181,w208,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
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

def n31_T : Nat := 0xaee0aee0aee0aee
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800]
def n31_QM : List Nat := [1,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d3_0 : List (List Nat) := [[w115,w158,w181,w208]]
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

def n34_T : Nat := 0xeaeeee00eaeeee
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,17,25),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14,15,17,19,21,22,23],[0,4,8,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000]
def n34_QM : List Nat := [1,16,0x100,0x1000,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d4_0 : List (List Nat) := [[w115,w158,w181,w208,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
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

def n35_T : Nat := 0x2e2e2e2e2e2e2e2e
def n35_R : List Nat := [0,1,2]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := []
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by simp [n35_Z]
def n35_C : List (Nat × List (Nat × Nat × Nat)) := []
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,32]
def n35_QM : List Nat := [1,16,64,0x80]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 0 0 15 4 4 16 0x1111 0xffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d2_0 : List (List Nat) := [[w115,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l2_0 : LevelN true n35_T 2 n35_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 1) rfl rfl (by decide +kernel)
def n35_d2 : List (List Nat) := n35_d2_0
theorem n35_l2 : LevelN true n35_T 2 n35_d2 := n35_l2_0
def n35_x2 := toC16 n35_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len2 : 1 = n35_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 3 :=
  lowSearch n35_B n35_l2 (by decide +kernel)

def n36_T : Nat := 0x3e3e3e3e3e3e3e3e
def n36_R : List Nat := [0,1,2]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4,8,16,32]
def n36_QM : List Nat := [1,64,0x80]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 7 5 3 8 0x1249 0x7fff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d1_0 : List (List Nat) := [[w158,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l1_0 : LevelN true n36_T 1 n36_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 0) rfl rfl (by decide +kernel)
def n36_d1 : List (List Nat) := n36_d1_0
theorem n36_l1 : LevelN true n36_T 1 n36_d1 := n36_l1_0
def n36_x1 := toC16 n36_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len1 : 1 = n36_d1.length := by decide +kernel
def n36_d2_0 : List (List Nat) := [[w158,w175,w181],[w51,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2_0 : LevelN true n36_T 2 n36_d2_0 :=
  levelStep_fast (nl := 1) (nx := n36_x1) (hintWords 2 64 [1]) n36_cfg n36_l1 n36_len1 rfl (by decide +kernel)
def n36_d2 : List (List Nat) := n36_d2_0
theorem n36_l2 : LevelN true n36_T 2 n36_d2 := n36_l2_0
def n36_x2 := toC16 n36_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len2 : 2 = n36_d2.length := by decide +kernel
def n36_d3_0 : List (List Nat) := [[w115,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 2) (nx := n36_x2) (hintWords 4 32 [0x6c]) n36_cfg n36_l2 n36_len2 rfl (by decide +kernel)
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

def n37_T : Nat := 0x606060606060606
def n37_R : List Nat := [0,1,2]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,4]
def n37_QM : List Nat := [1,8,16,32,64,0x80]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 63 2 6 64 65 0xfff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d1_0 : List (List Nat) := [[w198,w202],[w51,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l1_0 : LevelN true n37_T 1 n37_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 0) rfl rfl (by decide +kernel)
def n37_d1 : List (List Nat) := n37_d1_0
theorem n37_l1 : LevelN true n37_T 1 n37_d1 := n37_l1_0
def n37_x1 := toC16 n37_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len1 : 2 = n37_d1.length := by decide +kernel
def n37_d2_0 : List (List Nat) := [[w115,w181,w202],[w51,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l2_0 : LevelN true n37_T 2 n37_d2_0 :=
  levelStep_fast (nl := 2) (nx := n37_x1) (hintWords 2 64 [2]) n37_cfg n37_l1 n37_len1 rfl (by decide +kernel)
def n37_d2 : List (List Nat) := n37_d2_0
theorem n37_l2 : LevelN true n37_T 2 n37_d2 := n37_l2_0
def n37_x2 := toC16 n37_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len2 : 2 = n37_d2.length := by decide +kernel
def n37_d3_0 : List (List Nat) := [[w115,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 2) (nx := n37_x2) (hintWords 4 32 [0xc6]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)

def n38_T : Nat := 0x676067606760676
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n38_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n38_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n38_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n38_B n37_B n37_L (by decide +kernel)
def n38_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
  · exact n38_s3
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(1,0,1)]),(2,[]),(2,[(2,0,1),(1,2,3)]),(2,[(2,0,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,16,32,64,0x200,0x400]
def n38_QM : List Nat := [1,8,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w115,w164,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
def n38_d4_0 : List (List Nat) := [[w115,w158,w175,w181,w208],[w115,w158,w181,w198,w208],[w77,w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 1) (nx := n38_x3) (hintWords 16 16 [0x6180431]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 3 = n38_d4.length := by decide +kernel
def n38_d5_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 :=
  levelStep_fast (nl := 3) (nx := n38_x4) (hintWords 16 16 [0x92b20101c1812171,0x400202]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 1 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 :=
  lowSearch n38_B n38_l5 (by decide +kernel)

def n40_T : Nat := 0xacfcacfcacfcacfc
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n40_B n35_B n35_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n40_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d3_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 4 :=
  lowSearch n40_B n40_l3 (by decide +kernel)

def n41_T : Nat := 0xaffcaffcaffcaffc
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n41_B n36_B n36_L (by decide +kernel)
def n41_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def n41_QM : List Nat := [1,2,0x1000,0x4000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d4_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n41_cfg (LevelN_nil true n41_T 3) rfl rfl (by decide +kernel)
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

def n42_T : Nat := 0xaabcaabcaabcaabc
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n42_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n42_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n42_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n42_B n11_B n11_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,1,2],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[2,3,4,5,7,9,11,13,15],[0,1,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [4,8,16,32,0x80,0x200,0x800,0x2000,0x8000]
def n42_QM : List Nat := [1,2,64,0x100,0x400,0x1000,0x4000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d4_0 : List (List Nat) := [[w115,w158,w181,w202,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
def n42_d5_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 1) (nx := n42_x4) (hintWords 8 21 [0x30d8220492291090,0xd96cb]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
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

def n43_T : Nat := 0xaabcbfbcaabcbfbc
def n43_R : List Nat := [0,1,2,3,4]
def n43_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n43_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n43_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n43_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s3 : SliceProp true n43_R n43_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n43_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s4 : SliceProp true n43_R n43_T (0xffff,5,[0,3,1,2],false) :=
  mkSlice (w := 0) n43_B n41_B n41_L (by decide +kernel)
def n43_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff,4,[0,1,2],false),(0xffff,5,[0,3,1,2],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
  · exact n43_s3
  · exact n43_s4
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(0,[]),(2,[]),(3,[]),(0,[(1,0,1)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[2,3,4,5,7,8,9,10,11,12,13,15,18,19,20,21,23,25,27,29,31],[0,1,6,14,16,17,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [4,8,16,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x40000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n43_QM : List Nat := [1,2,64,0x4000,0x10000,0x20000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 6 6 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d6_0 : List (List Nat) := [[w115,w158,w181,w208,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l6_0 : LevelN true n43_T 6 n43_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1a40080924693291,0x61c71820c30b,4]) n43_cfg (LevelN_nil true n43_T 5) rfl rfl (by decide +kernel)
def n43_d6 : List (List Nat) := n43_d6_0
theorem n43_l6 : LevelN true n43_T 6 n43_d6 := n43_l6_0
def n43_x6 := toC16 n43_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len6 : 1 = n43_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 7 :=
  lowSearch n43_B n43_l6 (by decide +kernel)

def n44_T : Nat := 0x1ada1ada1ada1ada
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n44_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xf0f0,3,[3,0,1],true) :=
  mkSlice (w := 4) n44_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n44_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n44_B n13_B n13_L (by decide +kernel)
def n44_Z : List SliceD := [(0xcccc,3,[0,2,3],false),(0xf0f0,3,[3,0,1],true),(0xff,4,[1,0,2],false),(0xff00,4,[0,1,2],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[(0,0,1)]),(3,[(3,0,1)]),(3,[]),(3,[(0,1,2),(1,0,3)]),(2,[(0,0,2),(2,1,3)]),(2,[]),(2,[(0,0,2)]),(3,[(0,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,8,16,64,0x80,0x200,0x800,0x1000]
def n44_QM : List Nat := [1,4,32,0x100,0x400,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w158,w169,w181,w208],[w75,w158,w181,w208],[w138,w169,w181,w208],[w75,w138,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xd75]) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 4 = n44_d3.length := by decide +kernel
def n44_d4_0 : List (List Nat) := [[w101,w115,w158,w181,w208],[w85,w115,w158,w181,w208],[w106,w115,w158,w181,w208],[w88,w115,w158,w181,w208],[w115,w138,w158,w181,w208],[w115,w138,w181,w208],[w77,w115,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 4) (nx := n44_x3) (hintWords 16 16 [0x9811dc98147ba32,0x11010]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 7 = n44_d4.length := by decide +kernel
def n44_d5_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 7) (nx := n44_x4) (hintWords 32 12 [0x210846800c5842a,0x908139201005ee,0x4200e4]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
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

def n45_T : Nat := 0x1e1e1e1e1e1e1e1e
def n45_R : List Nat := [0,1,2]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
def n45_Z : List SliceD := []
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by simp [n45_Z]
def n45_C : List (Nat × List (Nat × Nat × Nat)) := []
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,4,8,16]
def n45_QM : List Nat := [1,32,64,0x80]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 0 0 15 4 4 16 0x1111 0xffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d1_0 : List (List Nat) := [[w175,w181]]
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
def n45_d2_0 : List (List Nat) := [[w115,w175,w181],[w175,w181],[w72,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l2_0 : LevelN true n45_T 2 n45_d2_0 :=
  levelStep_fast (nl := 1) (nx := n45_x1) (hintWords 2 64 [0]) n45_cfg n45_l1 n45_len1 rfl (by decide +kernel)
def n45_d2 : List (List Nat) := n45_d2_0
theorem n45_l2 : LevelN true n45_T 2 n45_d2 := n45_l2_0
def n45_x2 := toC16 n45_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len2 : 3 = n45_d2.length := by decide +kernel
def n45_d3_0 : List (List Nat) := [[w115,w158,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 3) (nx := n45_x2) (hintWords 8 21 [0x5458]) n45_cfg n45_l2 n45_len2 rfl (by decide +kernel)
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

def n46_T : Nat := 0x2ce02ce02ce02ce
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n46_B n26_B n26_L (by decide +kernel)
def n46_Z : List SliceD := [(0xaaaa,3,[3,2,1],true)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,4,8,64,0x80,0x200]
def n46_QM : List Nat := [1,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d3_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3_0 : LevelN true n46_T 3 n46_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n46_cfg (LevelN_nil true n46_T 2) rfl rfl (by decide +kernel)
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

def n47_T : Nat := 0x8bda8bda8bda8bda
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n47_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n47_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xf0f0,3,[3,0,1],true) :=
  mkSlice (w := 4) n47_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n47_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s4 : SliceProp true n47_R n47_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n47_B n35_B n35_L (by decide +kernel)
def n47_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f0,3,[3,0,1],true),(0xff,4,[1,0,2],false),(0xff00,3,[2,1,0],true)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
  · exact n47_s4
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(2,[]),(1,[]),(3,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(1,[(1,0,1)]),(0,[(3,1,2)]),(3,[(3,0,1)]),(0,[(0,1,2)]),(1,[(3,0,1)]),(3,[(3,0,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[]],[1,3,4,6,7,8,9,11,15],[0,2,5,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,8,16,64,0x80,0x100,0x200,0x800,0x8000]
def n47_QM : List Nat := [1,4,32,0x400,0x1000,0x2000,0x4000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 13 13 127 9 7 128 0x102040810204081 0x7fffffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d3_0 : List (List Nat) := [[w90,w158,w181,w216],[w133,w158,w181,w216],[w80,w135,w181,w216],[w80,w115,w177,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3_0 : LevelN true n47_T 3 n47_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [7]) n47_cfg (LevelN_nil true n47_T 2) rfl rfl (by decide +kernel)
def n47_d3 : List (List Nat) := n47_d3_0
theorem n47_l3 : LevelN true n47_T 3 n47_d3 := n47_l3_0
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 4 = n47_d3.length := by decide +kernel
def n47_d4_0 : List (List Nat) := [[w77,w115,w175,w181,w208],[w115,w158,w167,w181,w208],[w70,w115,w158,w181,w208],[w77,w115,w158,w198,w208],[w78,w115,w158,w181,w208],[w88,w115,w164,w181,w208],[w115,w158,w164,w181,w208],[w115,w164,w181,w208],[w88,w104,w115,w181,w208],[w88,w115,w158,w202,w208],[w77,w88,w115,w158,w208],[w80,w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 :=
  levelStep_fast (nl := 4) (nx := n47_x3) (hintWords 16 16 [0x780713555652]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_d4_1 : List (List Nat) := [[w80,w115,w181,w208],[w115,w158,w177,w181,w208],[w115,w158,w181,w202,w216],[w77,w115,w158,w181,w216],[w115,w148,w181,w216],[w80,w115,w158,w181,w216],[w80,w115,w181,w216],[w115,w158,w177,w181,w216],[w60,w115,w158,w181,w216],[w91,w115,w158,w181,w202],[w77,w91,w115,w158,w181],[w90,w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_1 : LevelN true n47_T 4 n47_d4_1 :=
  levelStep_fast (nl := 4) (nx := n47_x3) (hintWords 32 12 [0x684a00250038109,0x380e73814751c2e,0x400801d0f39d01,0x69410]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_d4_2 : List (List Nat) := [[w37,w115,w158,w202,w208],[w115,w133,w158,w181,w208],[w77,w115,w158,w208,w221],[w37,w77,w115,w158,w208],[w92,w115,w158,w181,w208],[w115,w158,w178,w181,w208],[w93,w115,w158,w181,w208],[w81,w115,w158,w181,w208],[w81,w115,w181,w208],[w115,w123,w158,w181,w208],[w115,w158,w159,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_2 : LevelN true n47_T 4 n47_d4_2 :=
  levelStep_fast (nl := 4) (nx := n47_x3) (hintWords 16 16 [0x1022c00101c33e]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_d4 : List (List Nat) := (n47_d4_0 ++ (n47_d4_1 ++ n47_d4_2))
theorem n47_l4 : LevelN true n47_T 4 n47_d4 := (LevelN_append n47_l4_0 (LevelN_append n47_l4_1 n47_l4_2))
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 35 = n47_d4.length := by decide +kernel
def n47_d5_0 : List (List Nat) := [[w115,w158,w175,w181,w208],[w115,w158,w181,w198,w208],[w88,w115,w158,w181,w208],[w115,w158,w181,w208,w216],[w115,w158,w181,w216],[w91,w115,w158,w181],[w115,w158,w181,w202,w208],[w77,w115,w158,w181,w208],[w115,w158,w181,w208,w220],[w115,w158,w181,w208,w221],[w37,w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5_0 : LevelN true n47_T 5 n47_d5_0 :=
  levelStep_fast (nl := 35) (nx := n47_x4) (hintWords 64 10 [0x410410c10c1041,0x1000043c208e343,0x402041081082081,0x80084082442083,0xc354f513483082,0x81081100004041,0x400011c15d6041,0x3100007001100,0x100004640600003,0x4104100008009a,0x1c40410410411c1,0x81f78001d1dc1db,0x2c410b044061000,0x41041041104104,0x5821458cb88b041,0x8208389b902081,0x80084942082083,0x40c308204f981,0x838dc5d00cd100,0x1100a27303083,0x4003000003a40,0x811000000800aa,0xb020830839c2ac2,0x80082082002b42,0x1000c0bc0040b80,0x80100a25100082,2]) n47_cfg n47_l4 n47_len4 rfl (by decide +kernel)
def n47_d5 : List (List Nat) := n47_d5_0
theorem n47_l5 : LevelN true n47_T 5 n47_d5 := n47_l5_0
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 11 = n47_d5.length := by decide +kernel
def n47_d6_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6_0 : LevelN true n47_T 6 n47_d6_0 :=
  levelStep_fast (nl := 11) (nx := n47_x5) (hintWords 32 12 [0xc601785c1185a1,0xb1083a8e8398e44,0x97]) n47_cfg n47_l5 n47_len5 rfl (by decide +kernel)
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

def n48_T : Nat := 0x256025602560256
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n48_B n13_B n13_L (by decide +kernel)
def n48_Z : List SliceD := [(0x3333,4,[0,3,2],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,16,64,0x200]
def n48_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d4_0 : List (List Nat) := [[w115,w158,w181,w208]]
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

def n50_T : Nat := 0x28a028a028a028a
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
def n50_Z : List SliceD := []
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by simp [n50_Z]
def n50_C : List (Nat × List (Nat × Nat × Nat)) := []
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,8,0x80,0x200]
def n50_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d3_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3_0 : LevelN true n50_T 3 n50_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n50_cfg (LevelN_nil true n50_T 2) rfl rfl (by decide +kernel)
def n50_d3 : List (List Nat) := n50_d3_0
theorem n50_l3 : LevelN true n50_T 3 n50_d3 := n50_l3_0
def n50_x3 := toC16 n50_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len3 : 1 = n50_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 4 :=
  lowSearch n50_B n50_l3 (by decide +kernel)

def n52_T : Nat := 0xeeaee000eeaee
def n52_R : List Nat := [0,1,2,3,4]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n52_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n52_B n31_B n31_L (by decide +kernel)
def n52_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xf0f0f0f,4,[0,1,4,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n52_s0
  · exact n52_s1
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[1,2,3,5,6,7,9,11,13,14,15,17,18,19],[0,4,8,10,12,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000]
def n52_QM : List Nat := [1,16,0x100,0x400,0x1000,0x10000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 2 2 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d5_0 : List (List Nat) := [[w115,w158,w181,w208,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [12]) n52_cfg (LevelN_nil true n52_T 4) rfl rfl (by decide +kernel)
def n52_d5 : List (List Nat) := n52_d5_0
theorem n52_l5 : LevelN true n52_T 5 n52_d5 := n52_l5_0
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 1 = n52_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 6 :=
  lowSearch n52_B n52_l5 (by decide +kernel)

def n53_T : Nat := 0x89fa89fa89fa89fa
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n53_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n53_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n53_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s3 : SliceProp true n53_R n53_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n53_B n36_B n36_L (by decide +kernel)
def n53_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[2,0,1],true)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
  · exact n53_s3
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[(1,0,1)]),(3,[(2,0,1)]),(3,[]),(0,[]),(1,[]),(2,[(3,1,2)]),(2,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(2,[(0,1,2)]),(0,[(3,1,2)]),(0,[(0,1,2)]),(1,[(3,0,1)]),(3,[(1,0,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[[]],[1,3,4,5,6,7,8,11,15],[0,2,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x800,0x8000]
def n53_QM : List Nat := [1,4,0x200,0x400,0x1000,0x2000,0x4000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 14 14 127 9 7 128 0x102040810204081 0x7fffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d3_0 : List (List Nat) := [[w79,w115,w171,w181],[w115,w158,w203,w208],[w79,w91,w181,w198],[w90,w158,w198,w208],[w79,w115,w181,w195],[w126,w158,w198,w208],[w79,w91,w158,w198],[w79,w91,w198],[w91,w158,w195,w198],[w135,w158,w198,w208],[w79,w135,w198,w208],[w79,w115,w195,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3_0 : LevelN true n53_T 3 n53_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x57057a737255]) n53_cfg (LevelN_nil true n53_T 2) rfl rfl (by decide +kernel)
def n53_d3_1 : List (List Nat) := [[w115,w163,w208],[w79,w91,w135,w181],[w79,w115,w181,w200],[w73,w115,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3_1 : LevelN true n53_T 3 n53_d3_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n53_cfg (LevelN_nil true n53_T 2) rfl rfl (by decide +kernel)
def n53_d3 : List (List Nat) := (n53_d3_0 ++ n53_d3_1)
theorem n53_l3 : LevelN true n53_T 3 n53_d3 := (LevelN_append n53_l3_0 n53_l3_1)
def n53_x3 := toC16 n53_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len3 : 16 = n53_d3.length := by decide +kernel
def n53_d4_0 : List (List Nat) := [[w79,w115,w175,w181,w208],[w115,w158,w181,w204,w208],[w58,w115,w158,w181,w208],[w115,w158,w171,w181,w208],[w71,w115,w158,w181,w208],[w91,w158,w181,w198,w208],[w115,w158,w198,w202,w208],[w78,w115,w158,w181,w208],[w115,w143,w181,w198,w208],[w79,w115,w181,w198,w208],[w59,w115,w158,w198,w208],[w115,w158,w181,w195,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 16) (nx := n53_x3) (hintWords 32 12 [0x1a202319ee13843,0x98a402c0a919c71,0x4842]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_d4_1 : List (List Nat) := [[w50,w115,w158,w181,w208],[w91,w158,w198,w208],[w115,w158,w198,w204,w208],[w78,w115,w158,w198,w208],[w115,w143,w198,w208],[w79,w115,w158,w198,w208],[w79,w115,w198,w208],[w115,w158,w195,w198,w208],[w50,w115,w158,w198,w208],[w88,w115,w143,w208],[w79,w88,w115,w158,w208],[w79,w88,w115,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_1 : LevelN true n53_T 4 n53_d4_1 :=
  levelStep_fast (nl := 16) (nx := n53_x3) (hintWords 32 12 [0xb541400003018e7,0x1213ace33c500,0x560f43a87701ce7,0x3350280028407,0x6334c481209e6c6,0x84a0285852b02c,10]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_d4_2 : List (List Nat) := [[w115,w158,w165,w181,w208],[w115,w158,w181,w192,w208],[w79,w91,w115,w158,w181],[w79,w91,w115,w181],[w90,w115,w158,w181,w208],[w79,w115,w181,w202,w208],[w115,w158,w181,w200,w208],[w48,w115,w158,w181,w208],[w115,w135,w158,w181,w208],[w115,w158,w181,w189,w208],[w79,w115,w135,w181,w208],[w71,w79,w115,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_2 : LevelN true n53_T 4 n53_d4_2 :=
  levelStep_fast (nl := 16) (nx := n53_x3) (hintWords 32 12 [0x514a212b6455083,0x10b8d1442852ab0,0x53882de08215dbc]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_d4_3 : List (List Nat) := [[w79,w115,w181,w189,w208],[w48,w79,w115,w181,w208],[w115,w126,w158,w181,w208],[w115,w158,w162,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_3 : LevelN true n53_T 4 n53_d4_3 :=
  levelStep_fast (nl := 16) (nx := n53_x3) (hintWords 32 12 [0x1e926de0885]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_d4 : List (List Nat) := ((n53_d4_0 ++ n53_d4_1) ++ (n53_d4_2 ++ n53_d4_3))
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := (LevelN_append (LevelN_append n53_l4_0 n53_l4_1) (LevelN_append n53_l4_2 n53_l4_3))
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 40 = n53_d4.length := by decide +kernel
def n53_d5_0 : List (List Nat) := [[w115,w158,w175,w181,w208],[w115,w158,w181,w198,w208],[w115,w158,w198,w208],[w88,w115,w158,w208],[w91,w115,w158,w181,w208],[w115,w158,w181,w202,w208],[w115,w143,w181,w208],[w79,w115,w158,w181,w208],[w79,w115,w181,w208],[w59,w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5_0 : LevelN true n53_T 5 n53_d5_0 :=
  levelStep_fast (nl := 40) (nx := n53_x4) (hintWords 64 10 [0xc30c31031030c3,0x4820911903c6384,0x1831860c30c31c3,0x5443c41875074c3,0x996000060c35d6,0xc31c30c30c3682,0x1dc1db0c00030c6,0x8607c001e1dd,0x18c18618c0c60e2,0x430c30c3181046,0x829640418cc0c1,0x8319a9c6112984,0x820820c30db4c3,0x3c3194208a42a02,0xac4184184104a83,0x10bb420ac34d104,0x828c92de58b10b,0x102104104104082,0x834ae0c2082082,0x28e282106b6f182,0x10512b1280a47c4,0xc70282142082102,0x5ca084085cf214a,0xa420820829452a0,0xdad03082082142,0x19808608212dd44,0x82086082]) n53_cfg n53_l4 n53_len4 rfl (by decide +kernel)
def n53_d5 : List (List Nat) := n53_d5_0
theorem n53_l5 : LevelN true n53_T 5 n53_d5 := n53_l5_0
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 10 = n53_d5.length := by decide +kernel
def n53_d6_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l6_0 : LevelN true n53_T 6 n53_d6_0 :=
  levelStep_fast (nl := 10) (nx := n53_x5) (hintWords 32 12 [0x10e261c1e320dc3,0xb5442a10c499242,0xb8846]) n53_cfg n53_l5 n53_len5 rfl (by decide +kernel)
def n53_d6 : List (List Nat) := n53_d6_0
theorem n53_l6 : LevelN true n53_T 6 n53_d6 := n53_l6_0
def n53_x6 := toC16 n53_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len6 : 1 = n53_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 7 :=
  lowSearch n53_B n53_l6 (by decide +kernel)

def n54_T : Nat := 0xebeaebeaebeaebea
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n54_B n37_B n37_L (by decide +kernel)
def n54_Z : List SliceD := [(0xff00,4,[1,2,0],true)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,3,5,6,7,8,9,11,13,14,15],[0,2,4,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x800,0x2000,0x4000,0x8000]
def n54_QM : List Nat := [1,4,16,0x400,0x1000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d4_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x24924688]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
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

def n55_T : Nat := 0x8ada8ada8ada8ada
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n55_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xf0f0,3,[3,0,1],true) :=
  mkSlice (w := 4) n55_B n35_B n35_L (by decide +kernel)
def n55_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f0,3,[3,0,1],true)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n55_s0
  · exact n55_s1
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(1,[])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[1,3,4,6,7,9,11,15],[0,2,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [2,8,16,64,0x80,0x200,0x800,0x8000]
def n55_QM : List Nat := [1,4,32,0x100,0x400,0x1000,0x2000,0x4000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d4_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_0 : LevelN true n55_T 4 n55_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff90]) n55_cfg (LevelN_nil true n55_T 3) rfl rfl (by decide +kernel)
def n55_d4 : List (List Nat) := n55_d4_0
theorem n55_l4 : LevelN true n55_T 4 n55_d4 := n55_l4_0
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 1 = n55_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 5 :=
  lowSearch n55_B n55_l4 (by decide +kernel)

def n56_T : Nat := 0x2e002e002e002e
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
def n56_Z : List SliceD := []
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by simp [n56_Z]
def n56_C : List (Nat × List (Nat × Nat × Nat)) := []
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [2,4,8,32]
def n56_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d3_0 : List (List Nat) := [[w115,w158,w181,w208]]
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

def n58_T : Nat := 0x1ee01ee01ee01ee
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n58_B n13_B n13_L (by decide +kernel)
def n58_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n58_s0
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,4,8,32,64,0x80,0x100]
def n58_QM : List Nat := [1,16,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d4_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_0 : LevelN true n58_T 4 n58_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x11a200000]) n58_cfg (LevelN_nil true n58_T 3) rfl rfl (by decide +kernel)
def n58_d4 : List (List Nat) := n58_d4_0
theorem n58_l4 : LevelN true n58_T 4 n58_d4 := n58_l4_0
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 1 = n58_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 5 :=
  lowSearch n58_B n58_l4 (by decide +kernel)

def n61_T : Nat := 0x189fafa0189fafa
def n61_R : List Nat := [0,1,2,3,4]
def n61_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,19,27),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0x550055,4,[2,1,4],false) :=
  mkSlice (w := 0) n61_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0x330033,4,[0,2,4],false) :=
  mkSlice (w := 0) n61_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s2 : SliceProp true n61_R n61_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n61_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s3 : SliceProp true n61_R n61_T (0xff00ff,7,[0,1,2,4],false) :=
  mkSlice (w := 0) n61_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s4 : SliceProp true n61_R n61_T (0xff00ff00,5,[0,2,1,4],false) :=
  mkSlice (w := 8) n61_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s5 : SliceProp true n61_R n61_T (0xffff0000,5,[3,2,0,1],true) :=
  mkSlice (w := 16) n61_B n41_B n41_L (by decide +kernel)
def n61_Z : List SliceD := [(0x550055,4,[2,1,4],false),(0x330033,4,[0,2,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff,7,[0,1,2,4],false),(0xff00ff00,5,[0,2,1,4],false),(0xffff0000,5,[3,2,0,1],true)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n61_s0
  · exact n61_s1
  · exact n61_s2
  · exact n61_s3
  · exact n61_s4
  · exact n61_s5
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(5,[]),(1,[]),(3,[(1,0,1)]),(2,[]),(3,[(1,0,2)]),(3,[]),(3,[(3,0,3)]),(3,[(0,1,3)]),(3,[(3,1,3)])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[],[1,3,4,5,6,7,9,11,12,13,14,15,16,19,23,24],[0,2,8,10,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x80000,0x800000,0x1000000]
def n61_QM : List Nat := [1,4,0x100,0x400,0x20000,0x40000,0x100000,0x200000,0x400000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 11 11 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d7_0 : List (List Nat) := [[w115,w158,w181,w208,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l7_0 : LevelN true n61_T 7 n61_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1700715516513141,0x9317007153538221,0x207152251001aa22,0x70]) n61_cfg (LevelN_nil true n61_T 6) rfl rfl (by decide +kernel)
def n61_d7 : List (List Nat) := n61_d7_0
theorem n61_l7 : LevelN true n61_T 7 n61_d7 := n61_l7_0
def n61_x7 := toC16 n61_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len7 : 1 = n61_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 8 :=
  lowSearch n61_B n61_l7 (by decide +kernel)

def n62_T : Nat := 0x2fcce0002fcce
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0xaaaaaaaa,6,[4,2,3,1],true) :=
  mkSlice (w := 1) n62_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n62_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n62_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n62_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s4 : SliceProp true n62_R n62_T (0xffff,5,[1,2,3,0],false) :=
  mkSlice (w := 0) n62_B n54_B n54_L (by decide +kernel)
def n62_Z : List SliceD := [(0xaaaaaaaa,6,[4,2,3,1],true),(0x33333333,5,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,5,[1,2,3,0],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
  · exact n62_s4
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(4,[]),(0,[(1,1,2)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[1,2,3,6,7,10,11,12,13,14,15,17],[0,4,5,8,9,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [2,4,8,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000]
def n62_QM : List Nat := [1,16,32,0x100,0x200,0x10000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 6 6 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d6_0 : List (List Nat) := [[w115,w158,w181,w208,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l6_0 : LevelN true n62_T 6 n62_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x49136da2db640000,0x234800040040800c,0x8a2861]) n62_cfg (LevelN_nil true n62_T 5) rfl rfl (by decide +kernel)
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

def n64_T : Nat := 0xa8a8acfca8a8acfc
def n64_R : List Nat := [0,1,2,3,4]
def n64_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
def n64_Z : List SliceD := []
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by simp [n64_Z]
def n64_C : List (Nat × List (Nat × Nat × Nat)) := []
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[],[2,3,4,5,6,7,10,11,13,15,19,21,23,27,29,31],[0,1,8,9,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n64_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 0 0 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d4_0 : List (List Nat) := [[w115,w158,w181,w208,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l4_0 : LevelN true n64_T 4 n64_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n64_cfg (LevelN_nil true n64_T 3) rfl rfl (by decide +kernel)
def n64_d4 : List (List Nat) := n64_d4_0
theorem n64_l4 : LevelN true n64_T 4 n64_d4 := n64_l4_0
def n64_x4 := toC16 n64_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len4 : 1 = n64_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 5 :=
  lowSearch n64_B n64_l4 (by decide +kernel)

def n65_T : Nat := 0xa8bca8bca8bca8bc
def n65_R : List Nat := [0,1,2,3]
def n65_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n65_B n37_B n37_L (by decide +kernel)
def n65_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n65_s0
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[],[2,3,4,5,7,11,13,15],[0,1,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [4,8,16,32,0x80,0x800,0x2000,0x8000]
def n65_QM : List Nat := [1,2,64,0x100,0x200,0x400,0x1000,0x4000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d4_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_0 : LevelN true n65_T 4 n65_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n65_cfg (LevelN_nil true n65_T 3) rfl rfl (by decide +kernel)
def n65_d4 : List (List Nat) := n65_d4_0
theorem n65_l4 : LevelN true n65_T 4 n65_d4 := n65_l4_0
def n65_x4 := toC16 n65_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len4 : 1 = n65_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 5 :=
  lowSearch n65_B n65_l4 (by decide +kernel)

def n66_T : Nat := 0x2ea02ea02ea02ea
def n66_R : List Nat := [0,1,2,3]
def n66_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
def n66_Z : List SliceD := []
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by simp [n66_Z]
def n66_C : List (Nat × List (Nat × Nat × Nat)) := []
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [2,8,32,64,0x80,0x200]
def n66_QM : List Nat := [1,4,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 0 0 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d4_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_0 : LevelN true n66_T 4 n66_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n66_cfg (LevelN_nil true n66_T 3) rfl rfl (by decide +kernel)
def n66_d4 : List (List Nat) := n66_d4_0
theorem n66_l4 : LevelN true n66_T 4 n66_d4 := n66_l4_0
def n66_x4 := toC16 n66_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len4 : 1 = n66_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 5 :=
  lowSearch n66_B n66_l4 (by decide +kernel)

def n67_T : Nat := 0xeac2eac2eac2eac2
def n67_R : List Nat := [0,1,2,3]
def n67_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_B : baseOK n67_T n67_R n67_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s0 : SliceProp true n67_R n67_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n67_B n37_B n37_L (by decide +kernel)
def n67_Z : List SliceD := [(0xaaaa,4,[1,2,3],true)]
theorem n67_Z_ok : ∀ s ∈ n67_Z, SliceProp true n67_R n67_T s := by
  simp only [n67_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n67_s0
def n67_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n67_t : Tabs := (n67_C.map (mkCut true n67_Z),[],[],[1,6,7,9,11,13,14,15],[0,2,3,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp : TabsP true n67_R n67_T n67_t :=
  mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
def n67_PM : List Nat := [2,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n67_QM : List Nat := [1,4,8,16,32,0x100,0x400,0x1000]
def n67_C16 := toC16 n67_t.cuts
def n67_K16 := toC16 (n67_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg : DagCfg true n67_R n67_T n67_E n67_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n67_PM n67_QM n67_C16 n67_K16 := mkDagCfg n67_B n67_tp (by decide +kernel)
def n67_d4_0 : List (List Nat) := [[w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l4_0 : LevelN true n67_T 4 n67_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n67_cfg (LevelN_nil true n67_T 3) rfl rfl (by decide +kernel)
def n67_d4 : List (List Nat) := n67_d4_0
theorem n67_l4 : LevelN true n67_T 4 n67_d4 := n67_l4_0
def n67_x4 := toC16 n67_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len4 : 1 = n67_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_L : LowN true n67_R n67_T 5 :=
  lowSearch n67_B n67_l4 (by decide +kernel)

def n68_T : Nat := 0xaf88a000af88a
def n68_R : List Nat := [0,1,2,3,4]
def n68_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,7,23)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_s0 : SliceProp true n68_R n68_T (0xaaaaaaaa,5,[4,2,3,1],true) :=
  mkSlice (w := 1) n68_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_s1 : SliceProp true n68_R n68_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n68_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_s2 : SliceProp true n68_R n68_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n68_B n66_B n66_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_s3 : SliceProp true n68_R n68_T (0xffff,5,[0,2,3,1],false) :=
  mkSlice (w := 0) n68_B n67_B n67_L (by decide +kernel)
def n68_Z : List SliceD := [(0xaaaaaaaa,5,[4,2,3,1],true),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xffff,5,[0,2,3,1],false)]
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by
  simp only [n68_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n68_s0
  · exact n68_s1
  · exact n68_s2
  · exact n68_s3
def n68_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(2,[])]
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[],[[],[2]],[1,3,7,11,12,13,14,15,17,19],[0,2,4,5,6,8,9,10,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t :=
  mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [2,8,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000]
def n68_QM : List Nat := [1,4,16,32,64,0x100,0x200,0x400,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 4 4 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_d4_0 : List (List Nat) := [[w54,w158,w181,w208,w224],[w115,w158,w176,w221,w224],[w26,w115,w158,w181,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l4_0 : LevelN true n68_T 4 n68_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n68_cfg (LevelN_nil true n68_T 3) rfl rfl (by decide +kernel)
def n68_d4 : List (List Nat) := n68_d4_0
theorem n68_l4 : LevelN true n68_T 4 n68_d4 := n68_l4_0
def n68_x4 := toC16 n68_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len4 : 3 = n68_d4.length := by decide +kernel
def n68_d5_0 : List (List Nat) := [[w115,w158,w176,w181,w208,w224],[w115,w158,w181,w208,w221,w224],[w37,w115,w158,w181,w208,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l5_0 : LevelN true n68_T 5 n68_d5_0 :=
  levelStep_fast (nl := 3) (nx := n68_x4) (hintWords 8 21 [0x32acd2e0]) n68_cfg n68_l4 n68_len4 rfl (by decide +kernel)
def n68_d5 : List (List Nat) := n68_d5_0
theorem n68_l5 : LevelN true n68_T 5 n68_d5 := n68_l5_0
def n68_x5 := toC16 n68_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len5 : 3 = n68_d5.length := by decide +kernel
def n68_d6_0 : List (List Nat) := [[w115,w158,w181,w208,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l6_0 : LevelN true n68_T 6 n68_d6_0 :=
  levelStep_fast (nl := 3) (nx := n68_x5) (hintWords 16 16 [0,0x1112111111111100,0x222222229654]) n68_cfg n68_l5 n68_len5 rfl (by decide +kernel)
def n68_d6 : List (List Nat) := n68_d6_0
theorem n68_l6 : LevelN true n68_T 6 n68_d6 := n68_l6_0
def n68_x6 := toC16 n68_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len6 : 1 = n68_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 7 :=
  lowSearch n68_B n68_l6 (by decide +kernel)

def n124_T : Nat := 0xfa33f304ae2626
def n124_R : List Nat := [0,1,2,3,4,5]
def n124_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,17,25),(4,3,19),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_B : baseOK n124_T n124_R n124_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s0 : SliceProp true n124_R n124_T (0xaaaaaaaaaaaaaaaa,5,[3,1,4,2,5],true) :=
  mkSlice (w := 1) n124_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s1 : SliceProp true n124_R n124_T (0x3333333333333333,5,[0,5,2,3,4],false) :=
  mkSlice (w := 0) n124_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s2 : SliceProp true n124_R n124_T (0xcccccccccccccccc,7,[3,2,5,0,4],true) :=
  mkSlice (w := 2) n124_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s3 : SliceProp true n124_R n124_T (0xf0f0f0f0f0f0f0f0,6,[5,0,4,1,3],false) :=
  mkSlice (w := 4) n124_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s4 : SliceProp true n124_R n124_T (0xffff0000ffff,8,[5,2,0,3,1],false) :=
  mkSlice (w := 0) n124_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s5 : SliceProp true n124_R n124_T (0xffff0000ffff0000,7,[1,0,2,5,3],false) :=
  mkSlice (w := 16) n124_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s6 : SliceProp true n124_R n124_T (0xffffffff00000000,5,[3,1,4,0,2],true) :=
  mkSlice (w := 32) n124_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s7 : SliceProp true n124_R n124_T (0x9999999999999999,7,[5,2,0,4,3],false) :=
  mkEqSlice (src := 0) (dst := 1) n124_B n68_B n68_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s8 : SliceProp true n124_R n124_T (0x444400004444,4,[3,2,5],true) :=
  mkSlice (w := 2) n124_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s9 : SliceProp true n124_R n124_T (0x5000500050005,4,[1,4,5],false) :=
  mkSlice (w := 0) n124_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s10 : SliceProp true n124_R n124_T (0xa0a0a0a,3,[3,1,4],true) :=
  mkSlice (w := 1) n124_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s11 : SliceProp true n124_R n124_T (0xa0a0a0a0a0a0a0a0,4,[3,1,4,5],true) :=
  mkSlice (w := 5) n124_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s12 : SliceProp true n124_R n124_T (0x55005500550055,6,[5,2,1,4],false) :=
  mkSlice (w := 0) n124_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s13 : SliceProp true n124_R n124_T (0x5500550055005500,5,[1,5,2,4],false) :=
  mkSlice (w := 8) n124_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s14 : SliceProp true n124_R n124_T (0x555500005555,6,[5,2,3,1],false) :=
  mkSlice (w := 0) n124_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s15 : SliceProp true n124_R n124_T (0x5555000055550000,5,[1,2,5,3],false) :=
  mkSlice (w := 16) n124_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s16 : SliceProp true n124_R n124_T (0xaaaaaaaa00000000,4,[3,1,4,2],true) :=
  mkSlice (w := 33) n124_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s17 : SliceProp true n124_R n124_T (0x303030303030303,4,[0,5,3,4],false) :=
  mkSlice (w := 0) n124_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s18 : SliceProp true n124_R n124_T (0xc0c0c0c0c0c0c0c,4,[3,5,0,4],true) :=
  mkSlice (w := 2) n124_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s19 : SliceProp true n124_R n124_T (0xcc00cc00cc00cc,6,[2,5,0,4],true) :=
  mkSlice (w := 2) n124_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s20 : SliceProp true n124_R n124_T (0xcccc0000cccc,5,[3,0,2,5],true) :=
  mkSlice (w := 2) n124_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s21 : SliceProp true n124_R n124_T (0xcccc0000cccc0000,6,[3,2,5,0],true) :=
  mkSlice (w := 18) n124_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s22 : SliceProp true n124_R n124_T (0xcccccccc,4,[3,2,0,4],true) :=
  mkSlice (w := 2) n124_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s23 : SliceProp true n124_R n124_T (0xf000f000f000f,7,[0,4,1,5],false) :=
  mkSlice (w := 0) n124_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s24 : SliceProp true n124_R n124_T (0xf000f000f000f00,5,[1,0,5,4],false) :=
  mkSlice (w := 8) n124_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s25 : SliceProp true n124_R n124_T (0xf0000000f,4,[0,5,1],false) :=
  mkSlice (w := 0) n124_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s26 : SliceProp true n124_R n124_T (0xf0f00000f0f0,4,[5,0,3,1],false) :=
  mkSlice (w := 4) n124_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s27 : SliceProp true n124_R n124_T (0xf0f00000f0f0000,4,[1,0,5,3],false) :=
  mkSlice (w := 16) n124_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s28 : SliceProp true n124_R n124_T (0xf0f0f0f,6,[1,4,0,3],false) :=
  mkSlice (w := 0) n124_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s29 : SliceProp true n124_R n124_T (0xf0f0f0f0,4,[0,4,1,3],false) :=
  mkSlice (w := 4) n124_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s30 : SliceProp true n124_R n124_T (0xf0f0f0f00000000,4,[3,1,4,0],true) :=
  mkSlice (w := 32) n124_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s31 : SliceProp true n124_R n124_T (0xff000000ff,7,[5,2,0,1],false) :=
  mkSlice (w := 0) n124_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s32 : SliceProp true n124_R n124_T (0xff000000ff00,5,[0,5,2,1],false) :=
  mkSlice (w := 8) n124_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s33 : SliceProp true n124_R n124_T (0xff000000ff0000,5,[0,2,5,1],false) :=
  mkSlice (w := 16) n124_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s34 : SliceProp true n124_R n124_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n124_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s35 : SliceProp true n124_R n124_T (0xff00ff00,5,[0,1,4,2],false) :=
  mkSlice (w := 8) n124_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s36 : SliceProp true n124_R n124_T (0xff00ff00000000,4,[1,4,0,2],true) :=
  mkSlice (w := 32) n124_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s37 : SliceProp true n124_R n124_T (0xff,4,[0,2,1],false) :=
  mkSlice (w := 0) n124_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_s38 : SliceProp true n124_R n124_T (0xffff0000,4,[1,0,2,3],false) :=
  mkSlice (w := 16) n124_B n46_B n46_L (by decide +kernel)
def n124_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[3,1,4,2,5],true),(0x3333333333333333,5,[0,5,2,3,4],false),(0xcccccccccccccccc,7,[3,2,5,0,4],true),(0xf0f0f0f0f0f0f0f0,6,[5,0,4,1,3],false),(0xffff0000ffff,8,[5,2,0,3,1],false),(0xffff0000ffff0000,7,[1,0,2,5,3],false),(0xffffffff00000000,5,[3,1,4,0,2],true),(0x9999999999999999,7,[5,2,0,4,3],false),(0x444400004444,4,[3,2,5],true),(0x5000500050005,4,[1,4,5],false),(0xa0a0a0a,3,[3,1,4],true),(0xa0a0a0a0a0a0a0a0,4,[3,1,4,5],true),(0x55005500550055,6,[5,2,1,4],false),(0x5500550055005500,5,[1,5,2,4],false),(0x555500005555,6,[5,2,3,1],false),(0x5555000055550000,5,[1,2,5,3],false),(0xaaaaaaaa00000000,4,[3,1,4,2],true),(0x303030303030303,4,[0,5,3,4],false),(0xc0c0c0c0c0c0c0c,4,[3,5,0,4],true),(0xcc00cc00cc00cc,6,[2,5,0,4],true),(0xcccc0000cccc,5,[3,0,2,5],true),(0xcccc0000cccc0000,6,[3,2,5,0],true),(0xcccccccc,4,[3,2,0,4],true),(0xf000f000f000f,7,[0,4,1,5],false),(0xf000f000f000f00,5,[1,0,5,4],false),(0xf0000000f,4,[0,5,1],false),(0xf0f00000f0f0,4,[5,0,3,1],false),(0xf0f00000f0f0000,4,[1,0,5,3],false),(0xf0f0f0f,6,[1,4,0,3],false),(0xf0f0f0f0,4,[0,4,1,3],false),(0xf0f0f0f00000000,4,[3,1,4,0],true),(0xff000000ff,7,[5,2,0,1],false),(0xff000000ff00,5,[0,5,2,1],false),(0xff000000ff0000,5,[0,2,5,1],false),(0xff00ff,5,[0,4,1,2],false),(0xff00ff00,5,[0,1,4,2],false),(0xff00ff00000000,4,[1,4,0,2],true),(0xff,4,[0,2,1],false),(0xffff0000,4,[1,0,2,3],false)]
theorem n124_Z_ok : ∀ s ∈ n124_Z, SliceProp true n124_R n124_T s := by
  simp only [n124_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n124_s0
  · exact n124_s1
  · exact n124_s2
  · exact n124_s3
  · exact n124_s4
  · exact n124_s5
  · exact n124_s6
  · exact n124_s7
  · exact n124_s8
  · exact n124_s9
  · exact n124_s10
  · exact n124_s11
  · exact n124_s12
  · exact n124_s13
  · exact n124_s14
  · exact n124_s15
  · exact n124_s16
  · exact n124_s17
  · exact n124_s18
  · exact n124_s19
  · exact n124_s20
  · exact n124_s21
  · exact n124_s22
  · exact n124_s23
  · exact n124_s24
  · exact n124_s25
  · exact n124_s26
  · exact n124_s27
  · exact n124_s28
  · exact n124_s29
  · exact n124_s30
  · exact n124_s31
  · exact n124_s32
  · exact n124_s33
  · exact n124_s34
  · exact n124_s35
  · exact n124_s36
  · exact n124_s37
  · exact n124_s38
def n124_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(18,[]),(17,[]),(26,[]),(36,[]),(15,[]),(27,[]),(22,[]),(6,[]),(20,[]),(2,[]),(3,[]),(24,[]),(33,[]),(12,[]),(34,[]),(32,[]),(13,[]),(7,[]),(5,[]),(4,[]),(10,[]),(8,[]),(16,[]),(11,[]),(23,[]),(28,[]),(30,[]),(35,[]),(37,[]),(2,[(1,2,3)]),(20,[(1,1,3)]),(15,[(2,0,2)]),(12,[(0,0,2)]),(21,[(1,2,3)]),(9,[]),(32,[(1,0,1)]),(2,[(1,2,3),(3,0,5)]),(15,[(2,2,3)]),(4,[(1,0,2)]),(2,[(1,2,3),(3,4,5)]),(19,[]),(21,[]),(12,[(3,0,2)]),(5,[(2,0,3)]),(31,[]),(29,[]),(2,[(1,1,3)]),(28,[(0,0,2)]),(12,[(2,0,2)]),(13,[(2,0,2)]),(15,[(2,0,1)]),(38,[]),(2,[(1,1,2)]),(5,[(1,2,3)]),(13,[(1,1,2)]),(20,[(1,1,2)]),(15,[(2,1,3)]),(23,[(1,0,2)]),(24,[(3,1,2)]),(21,[(2,1,2)]),(21,[(1,1,2)]),(21,[(3,1,2)]),(2,[(3,1,3)]),(23,[(3,0,2)]),(19,[(1,0,2)]),(23,[(3,0,2),(1,1,2)]),(21,[(1,1,3)]),(2,[(2,3,4)]),(12,[(1,2,3)]),(13,[(1,0,3)]),(23,[(3,0,2),(1,1,4)]),(19,[(2,2,3)]),(12,[(3,2,3)]),(25,[]),(12,[(1,0,2)]),(2,[(3,2,3)]),(23,[(3,0,2),(1,3,4)]),(12,[(1,0,2),(3,1,4)]),(2,[(3,2,3),(1,1,5)]),(7,[(1,2,3)]),(15,[(1,0,2)]),(4,[(1,1,2)]),(4,[(3,1,4)]),(33,[(3,0,3)]),(31,[(3,2,3)]),(4,[(3,0,4)]),(4,[(1,0,1)]),(14,[]),(24,[(1,1,2)]),(30,[(3,0,3)]),(2,[(1,1,3),(3,0,5)]),(9,[(3,1,2)]),(13,[(2,1,3)]),(35,[(2,1,3)]),(34,[(2,2,3)]),(23,[(1,0,3)]),(21,[(1,1,3),(1,2,3)]),(4,[(1,1,2),(1,0,2)]),(23,[(1,1,2),(1,0,3)]),(23,[(3,1,2),(1,0,3)]),(23,[(2,2,3),(1,0,3)]),(23,[(1,0,3),(0,2,4)]),(23,[(1,0,3),(3,2,4)]),(31,[(1,1,2),(1,0,2)]),(28,[(2,2,3)]),(23,[(1,0,3),(0,1,4)]),(23,[(1,0,3),(3,1,4)]),(4,[(1,0,2),(1,1,2)]),(35,[(2,0,2)]),(28,[(3,1,2)]),(15,[(2,1,3),(2,0,1)]),(20,[(2,1,3)]),(24,[(2,1,2)]),(32,[(2,0,1)]),(32,[(3,2,3)]),(15,[(2,0,1),(2,1,3)]),(38,[(2,0,2)]),(21,[(1,1,3),(3,0,4)]),(8,[(3,0,1)]),(13,[(0,0,2)]),(33,[(3,2,3)]),(23,[(1,1,2)]),(34,[(1,0,3)]),(35,[(1,0,3)]),(15,[(0,1,3)]),(24,[(1,0,3)]),(9,[(1,0,1)]),(31,[(1,1,2)]),(23,[(3,1,2)]),(23,[(2,2,3)]),(33,[(1,0,1)]),(35,[(1,1,2)]),(14,[(2,1,2)]),(31,[(1,1,2),(1,0,4)]),(4,[(1,1,2),(3,0,5)]),(20,[(3,0,3)]),(2,[(3,1,3),(1,2,5)]),(8,[(3,0,2)]),(19,[(1,1,2)]),(31,[(1,0,2)]),(31,[(3,0,3),(1,0,2)]),(31,[(3,0,3)]),(2,[(3,0,3)]),(24,[(1,1,2),(3,3,4)]),(23,[(1,0,1)]),(4,[(3,1,4),(1,0,2)]),(33,[(3,1,3)]),(5,[(2,0,2)]),(19,[(1,1,2),(3,3,4)]),(4,[(3,0,4),(1,0,2)]),(15,[(2,0,2),(2,2,3)]),(4,[(1,0,2),(2,4,5)]),(2,[(1,2,3),(0,0,5)]),(15,[(0,2,3)]),(4,[(1,0,2),(3,3,5)]),(4,[(1,0,2),(0,4,5)]),(31,[(1,0,2),(2,3,4)]),(8,[(0,0,2)]),(21,[(1,2,3),(3,0,4)]),(35,[(0,0,2)]),(15,[(1,0,2),(3,1,4)]),(31,[(1,0,2),(0,3,4)]),(20,[(3,0,2)]),(4,[(1,0,2),(1,1,5)]),(25,[(1,0,1)]),(4,[(1,0,2),(3,1,5)]),(12,[(0,0,3)]),(31,[(1,0,2),(3,1,4)]),(2,[(1,0,2)]),(34,[(2,0,1)]),(23,[(0,2,3),(1,0,3)]),(33,[(1,0,2)]),(13,[(0,1,3)]),(14,[(2,0,2)]),(4,[(2,0,3),(1,0,2)]),(12,[(2,0,3)]),(4,[(3,0,2)]),(28,[(1,0,1)]),(37,[(3,1,2)]),(28,[(2,0,1)]),(32,[(3,0,1)]),(19,[(2,1,2)]),(33,[(3,0,2)]),(28,[(2,1,3)]),(21,[(2,1,3)]),(19,[(2,0,2)]),(31,[(3,1,3),(1,2,4)]),(23,[(3,1,2),(1,0,2)]),(23,[(1,2,3)]),(4,[(3,1,4),(1,0,5)]),(19,[(2,0,1)]),(5,[(2,0,2),(1,3,5)]),(31,[(3,1,3),(1,0,4)]),(5,[(2,0,2),(3,3,5)]),(19,[(1,0,1)]),(31,[(3,1,3)]),(4,[(3,3,4)]),(5,[(2,0,3),(1,2,5)]),(28,[(3,0,1)]),(31,[(1,0,1)]),(28,[(1,0,1),(3,3,4)]),(31,[(1,1,3)]),(31,[(1,0,3)]),(21,[(2,2,3)]),(19,[(3,0,1)]),(21,[(1,0,2)]),(23,[(0,2,3)]),(31,[(3,0,3),(1,2,4)]),(21,[(3,0,2)]),(4,[(2,0,3),(2,4,5)]),(4,[(2,0,3)])]
def n124_t : Tabs := (n124_C.map (mkCut true n124_Z),[],[[]],[1,2,5,9,10,13,17,18,19,21,23,26,32,33,36,37,38,39,40,41,44,45,49,51,52,53,54,55],[0,3,4,6,7,8,11,12,14,15,16,20,22,24,25,27,28,29,30,31,34,35,42,43,46,47,48,50,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_tp : TabsP true n124_R n124_T n124_t :=
  mkTabsP (cutsGood n124_Z_ok (by decide +kernel)) (by decide +kernel)
def n124_PM : List Nat := [2,4,32,0x200,0x400,0x2000,0x20000,0x40000,0x80000,0x200000,0x800000,0x4000000,0x100000000,0x200000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x100000000000,0x200000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000]
def n124_QM : List Nat := [1,8,16,64,0x80,0x100,0x800,0x1000,0x4000,0x8000,0x10000,0x100000,0x400000,0x1000000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x400000000,0x800000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x1000000000000,0x4000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n124_C16 := toC16 n124_t.cuts
def n124_K16 := toC16 (n124_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_cfg : DagCfg true n124_R n124_T n124_E n124_t 213 213 68719476735 28 36 68719476736 0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n124_PM n124_QM n124_C16 n124_K16 := mkDagCfg n124_B n124_tp (by decide +kernel)
def n124_d5_0 : List (List Nat) := [[w38,w55,w224,w233,w235,w247],[w24,w38,w55,w224,w235,w247],[w12,w38,w55,w158,w224,w247],[w38,w55,w158,w224,w247,w257],[w12,w38,w181,w224,w233,w247],[w158,w181,w213,w224,w235,w247],[w12,w24,w38,w181,w224,w247],[w38,w157,w158,w181,w224,w247],[w28,w43,w158,w181,w196,w235],[w28,w33,w42,w153,w158,w181],[w108,w181,w208,w233,w241,w247],[w115,w181,w208,w224,w230,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l5_0 : LevelN true n124_T 5 n124_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 9 [0x13da]) n124_cfg (LevelN_nil true n124_T 4) rfl rfl (by decide +kernel)
def n124_d5_1 : List (List Nat) := [[w12,w108,w181,w208,w230,w247],[w110,w153,w181,w208,w224,w247],[w12,w153,w197,w208,w224,w247],[w28,w115,w154,w158,w180,w208],[w25,w28,w115,w181,w208,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l5_1 : LevelN true n124_T 5 n124_d5_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 8 [0xa635]) n124_cfg (LevelN_nil true n124_T 4) rfl rfl (by decide +kernel)
def n124_d5 : List (List Nat) := (n124_d5_0 ++ n124_d5_1)
theorem n124_l5 : LevelN true n124_T 5 n124_d5 := (LevelN_append n124_l5_0 n124_l5_1)
def n124_x5 := toC16 n124_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_len5 : 17 = n124_d5.length := by decide +kernel
def n124_d6_0 : List (List Nat) := [[w43,w115,w153,w158,w181,w224,w235],[w28,w43,w115,w158,w181,w235],[w62,w101,w125,w158,w208,w224,w235],[w55,w105,w115,w158,w208,w224,w235],[w115,w181,w208,w224,w233,w235,w239],[w24,w115,w181,w208,w224,w235,w239],[w38,w115,w158,w181,w226,w235],[w43,w115,w158,w181,w226,w235],[w38,w115,w153,w158,w181,w224,w235],[w28,w38,w115,w158,w181,w235],[w55,w198,w208,w224,w233,w235,w247],[w24,w55,w198,w208,w224,w235,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l6_0 : LevelN true n124_T 6 n124_d6_0 :=
  levelStep_fast (nl := 17) (nx := n124_x5) (hintWords 256 8 [0x40409161c012701,0x3a01190119161601,0x390224d519165b01,0x3d6]) n124_cfg n124_l5 n124_len5 rfl (by decide +kernel)
def n124_d6_1 : List (List Nat) := [[w12,w55,w158,w198,w208,w224,w247],[w38,w55,w158,w224,w235,w247],[w12,w181,w198,w208,w224,w233,w247],[w38,w158,w181,w224,w233,w235,w247],[w40,w158,w181,w198,w224,w235,w247],[w12,w24,w181,w198,w208,w224,w247],[w24,w38,w158,w181,w224,w235,w247],[w12,w38,w158,w181,w224,w247],[w38,w153,w158,w181,w224,w235,w247],[w38,w83,w158,w181,w224,w235,w247],[w43,w83,w158,w181,w198,w224,w235],[w41,w158,w198,w224,w235,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l6_1 : LevelN true n124_T 6 n124_d6_1 :=
  levelStep_fast (nl := 17) (nx := n124_x5) (hintWords 256 8 [0x5b2f60195a2fd724,0x1919d72fd6d52f2f,0x20d9192f19192fd8,0x5b2f2f5bd9d5da5a,0xdbd65b2fdb025a5a,0x5b3a5b5b2f2f5a5b,0xdbd9d75b5b5b5b5b,0x5b195b2f5b5b5b5b,0x1c1c5b192f5b5b2f,0x19195a2f2f2f1c19,0x2f06072f2f2f622f,0x62f0619]) n124_cfg n124_l5 n124_len5 rfl (by decide +kernel)
def n124_d6_2 : List (List Nat) := [[w38,w158,w181,w224,w247,w257],[w38,w158,w181,w222,w235,w247],[w28,w38,w158,w181,w224,w235,w247],[w28,w38,w158,w181,w235,w247],[w28,w43,w158,w181,w198,w224,w235],[w28,w43,w158,w181,w198,w235],[w46,w158,w181,w198,w224,w247],[w28,w158,w181,w196,w208,w235,w247],[w56,w158,w198,w208,w224,w235],[w7,w38,w55,w158,w224,w235],[w38,w55,w115,w224,w233,w235],[w24,w38,w55,w115,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l6_2 : LevelN true n124_T 6 n124_d6_2 :=
  levelStep_fast (nl := 17) (nx := n124_x5) (hintWords 256 8 [0x5b5b5b5a5b5a5b5b,0x2f5b5b5b5b5bdcd8,0x5b01015b165b5b2f,0x5b5b255b16252519,0x2f015b0125165b5b,0x1255b1625165b5b,0x5b16195b01015b16,0x1c251c27015b5b5b,0x1c0101191cdd0127,0x1c1c1c011c1c1619,0x1c1c185a5a5a5a5a,0x1c1c1c06061c621c,0x5d061c1c1c1c0606,0x2022f022fdd0735,0x2f2f192f162f2f34,0x47575750470705b,0x4700470d5700470,0xd604040475047004,0x70]) n124_cfg n124_l5 n124_len5 rfl (by decide +kernel)
def n124_d6_3 : List (List Nat) := [[w12,w38,w55,w115,w158,w224,w235],[w38,w55,w115,w146,w158,w224,w235],[w12,w38,w115,w181,w224,w233,w235],[w115,w140,w198,w208,w224,w233,w235],[w115,w158,w179,w198,w208,w224,w235],[w115,w158,w181,w198,w213,w224,w235],[w115,w158,w181,w213,w224,w235],[w40,w115,w158,w181,w224,w235,w254],[w115,w158,w181,w208,w224,w232,w235],[w115,w150,w181,w208,w224,w233,w235],[w17,w40,w115,w158,w181,w224,w235],[w12,w24,w38,w115,w181,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l6_3 : LevelN true n124_T 6 n124_d6_3 :=
  levelStep_fast (nl := 17) (nx := n124_x5) (hintWords 256 8 [0x113a051cd90477d7,0x115c5c3ada3a3a3a,0x207110e0d7f3a3a,0xdb0406010d0503]) n124_cfg n124_l5 n124_len5 rfl (by decide +kernel)
def n124_d6_4 : List (List Nat) := [[w24,w115,w140,w198,w208,w224,w235],[w38,w115,w146,w158,w181,w229,w235],[w38,w115,w158,w181,w229,w235],[w53,w158,w181,w208,w224,w247],[w28,w43,w51,w158,w181,w235],[w28,w153,w158,w181,w208,w216,w235],[w33,w42,w153,w158,w181,w224,w247],[w28,w33,w153,w158,w181,w208,w235],[w28,w33,w42,w158,w181,w247],[w108,w158,w181,w208,w224,w241,w247],[w115,w181,w208,w224,w233,w241,w247],[w24,w115,w181,w208,w224,w241,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l6_4 : LevelN true n124_T 6 n124_d6_4 :=
  levelStep_fast (nl := 17) (nx := n124_x5) (hintWords 256 8 [0x8777f3a853a3a04,0x1c081c2108081c5a,0x1c010127161c1c1c,0x272727dede1c1616,0xde05055b5b052705,0xe0dfdf2f2f160505]) n124_cfg n124_l5 n124_len5 rfl (by decide +kernel)
def n124_d6_5 : List (List Nat) := [[w24,w115,w181,w208,w224,w235,w248],[w43,w55,w115,w181,w224,w233,w235],[w55,w115,w181,w208,w224,w230,w235],[w24,w43,w55,w115,w181,w224,w235],[w12,w43,w115,w181,w224,w233,w235],[w12,w115,w181,w208,w224,w230,w235],[w12,w43,w115,w181,w224,w233,w247],[w12,w115,w181,w208,w224,w230,w247],[w2,w43,w115,w181,w224,w233,w235],[w2,w115,w181,w208,w224,w230,w235],[w43,w61,w115,w158,w224,w235],[w115,w139,w181,w208,w224,w233,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l6_5 : LevelN true n124_T 6 n124_d6_5 :=
  levelStep_fast (nl := 17) (nx := n124_x5) (hintWords 256 8 [0x21c03e0021c0404,0x2119a21e198988e,4]) n124_cfg n124_l5 n124_len5 rfl (by decide +kernel)
def n124_d6_6 : List (List Nat) := [[w40,w65,w115,w158,w181,w224,w235],[w43,w115,w158,w181,w224,w230,w235],[w115,w158,w181,w205,w224,w235],[w39,w115,w158,w181,w224,w230,w235],[w24,w117,w181,w208,w224,w235,w247],[w12,w24,w43,w115,w181,w224,w235],[w12,w24,w117,w181,w208,w224,w247],[w12,w24,w43,w115,w181,w224,w247],[w2,w24,w43,w115,w181,w224,w235],[w28,w43,w115,w149,w158,w181],[w66,w115,w153,w208,w224,w235],[w43,w66,w115,w158,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l6_6 : LevelN true n124_T 6 n124_d6_6 :=
  levelStep_fast (nl := 17) (nx := n124_x5) (hintWords 256 8 [0x505050111052706,0x9f11988b08161111,0x7676090916161e16,0x8b26]) n124_cfg n124_l5 n124_len5 rfl (by decide +kernel)
def n124_d6_7 : List (List Nat) := [[w12,w108,w153,w181,w208,w224,w247],[w12,w43,w83,w115,w181,w224],[w12,w28,w43,w115,w158,w181],[w84,w115,w153,w181,w208,w224,w235],[w84,w115,w181,w208,w224,w235],[w67,w115,w153,w208,w224,w235],[w45,w115,w153,w158,w181,w224,w235],[w28,w115,w153,w158,w181,w208,w255],[w28,w42,w115,w153,w158,w181,w208],[w28,w115,w153,w158,w181,w206,w235],[w43,w115,w153,w158,w181,w222,w235],[w28,w43,w115,w153,w158,w181,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l6_7 : LevelN true n124_T 6 n124_d6_7 :=
  levelStep_fast (nl := 17) (nx := n124_x5) (hintWords 256 8 [0x1c9898160921e3e2,0x1c9898a01816091c,0x916dea2a21c]) n124_cfg n124_l5 n124_len5 rfl (by decide +kernel)
def n124_d6_8 : List (List Nat) := [[w28,w115,w153,w158,w180,w181,w208],[w14,w28,w115,w153,w158,w181,w208],[w43,w67,w115,w158,w224,w235],[w115,w158,w181,w207,w224,w235],[w29,w43,w115,w158,w181,w235],[w28,w115,w158,w181,w209,w235],[w43,w115,w158,w181,w225,w235],[w45,w83,w115,w158,w181,w224,w235],[w43,w115,w154,w158,w181,w224,w235],[w115,w154,w158,w181,w208,w222,w235],[w28,w115,w154,w158,w181,w208,w235],[w30,w43,w115,w158,w181,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l6_8 : LevelN true n124_T 6 n124_d6_8 :=
  levelStep_fast (nl := 17) (nx := n124_x5) (hintWords 256 8 [0x1c018b268b261919,0xe40925010916]) n124_cfg n124_l5 n124_len5 rfl (by decide +kernel)
def n124_d6_9 : List (List Nat) := [[w28,w45,w115,w158,w181,w224,w235],[w28,w45,w115,w158,w181,w235],[w28,w115,w158,w181,w208,w223,w235],[w28,w115,w155,w158,w181,w208,w247],[w28,w115,w156,w158,w181,w208,w235],[w28,w43,w122,w158,w181,w235],[w43,w57,w115,w158,w224,w235],[w43,w115,w158,w181,w228,w235],[w8,w115,w181,w208,w224,w233,w235],[w8,w24,w115,w181,w208,w224,w235],[w62,w115,w125,w208,w224,w233,w235],[w24,w62,w115,w125,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l6_9 : LevelN true n124_T 6 n124_d6_9 :=
  levelStep_fast (nl := 17) (nx := n124_x5) (hintWords 256 8 [0xe529070125012501,0x74181616010127a6,0x52774]) n124_cfg n124_l5 n124_len5 rfl (by decide +kernel)
def n124_d6_10 : List (List Nat) := [[w97,w115,w181,w208,w224,w233,w235],[w24,w97,w115,w181,w208,w224,w235],[w115,w116,w181,w208,w224,w233,w235],[w24,w115,w116,w181,w208,w224,w235],[w55,w115,w129,w208,w224,w233,w235],[w55,w115,w179,w208,w224,w235],[w24,w55,w115,w129,w208,w224,w235],[w12,w115,w181,w209,w224,w233,w235],[w12,w115,w181,w208,w224,w231,w235],[w89,w115,w181,w208,w224,w233,w235],[w9,w61,w115,w158,w208,w224,w235],[w61,w158,w199,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l6_10 : LevelN true n124_T 6 n124_d6_10 :=
  levelStep_fast (nl := 17) (nx := n124_x5) (hintWords 32 12 [0x108421104210884,0x7ce722]) n124_cfg n124_l5 n124_len5 rfl (by decide +kernel)
def n124_d6_11 : List (List Nat) := [[w115,w127,w158,w181,w208,w224,w235],[w24,w115,w170,w181,w208,w224,w235],[w114,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l6_11 : LevelN true n124_T 6 n124_d6_11 :=
  levelStep_fast (nl := 17) (nx := n124_x5) (hintWords 4 32 [2]) n124_cfg n124_l5 n124_len5 rfl (by decide +kernel)
def n124_d6 : List (List Nat) := (((n124_d6_0 ++ (n124_d6_1 ++ n124_d6_2)) ++ (n124_d6_3 ++ (n124_d6_4 ++ n124_d6_5))) ++ ((n124_d6_6 ++ (n124_d6_7 ++ n124_d6_8)) ++ (n124_d6_9 ++ (n124_d6_10 ++ n124_d6_11))))
theorem n124_l6 : LevelN true n124_T 6 n124_d6 := (LevelN_append (LevelN_append (LevelN_append n124_l6_0 (LevelN_append n124_l6_1 n124_l6_2)) (LevelN_append n124_l6_3 (LevelN_append n124_l6_4 n124_l6_5))) (LevelN_append (LevelN_append n124_l6_6 (LevelN_append n124_l6_7 n124_l6_8)) (LevelN_append n124_l6_9 (LevelN_append n124_l6_10 n124_l6_11))))
def n124_x6 := toC16 n124_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_len6 : 135 = n124_d6.length := by decide +kernel
def n124_d7_0 : List (List Nat) := [[w12,w115,w158,w181,w208,w224,w247],[w115,w153,w158,w181,w208,w224,w235,w247],[w115,w153,w158,w181,w208,w224,w235],[w43,w115,w158,w181,w224,w235,w247],[w43,w115,w158,w181,w224,w235],[w28,w115,w158,w181,w208,w235,w247],[w115,w117,w158,w181,w208,w224,w235],[w55,w115,w158,w181,w208,w224,w235,w246],[w115,w149,w158,w181,w208,w224,w246],[w12,w115,w158,w181,w208,w224,w246],[w115,w153,w158,w181,w208,w224,w235,w246],[w101,w125,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_0 : LevelN true n124_T 7 n124_d7_0 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 256 8 [0x1c09160906090909,0x909090909060905,0x8182005051c1c06,0x909020909212109,0x109020916090909,0x201002317d52201,0x3000101010101,0x70005000d0003,0x900030200090004,0xe01050905010500,0x101090101251c01,0x260101d509160101,0x16091c01011c091c,0xd601270101110111,0x50d050101270109,0x50d1c0d051c050d,0x127050909050527,0x1270116011c0127,0xd1c010901160127,0x916112727111c0d,0x91c0d1c271c1609,0x601160909161c09,0x11c011101060916,0x1601010101090105,0x7091c2901012309,0xe010505091c0101,0x10109d601050101,0x201000901010001,0xd01050104010301,0x901080107010401,0x109003109210801,0x1606000403030002,0x600120300000008,0x320000,0x600050300000006,0x8090c0900000000,0x90000000021,0x101020001090002,0xd703033300000003]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_1 : List (List Nat) := [[w101,w115,w158,w181,w208,w224,w235,w241],[w55,w62,w101,w115,w158,w208,w224,w235],[w101,w158,w173,w181,w208,w224,w235],[w101,w117,w158,w181,w208,w224,w235],[w105,w115,w158,w181,w208,w224,w235],[w38,w115,w158,w175,w181,w224,w235],[w115,w153,w175,w181,w208,w224,w235],[w13,w115,w158,w181,w208,w224,w247],[w43,w115,w158,w175,w181,w224,w235],[w102,w115,w175,w181,w208,w224,w235],[w13,w96,w115,w158,w181,w208,w224],[w115,w158,w181,w208,w224,w235,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_1 : LevelN true n124_T 7 n124_d7_1 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 256 8 [0xa002f0009002f09,0x10108d8d7041b0a,0x2000001d00030800,0x101080000000800,0x201010600000009,0x304090001020200,0x40707041c0d1c05,0x303d81c03000908,0x10112011201010d,0x1916013a16010101,0x401010d16013a3a,0x12f013a0104010c,0x113010101010116,0x101090116010606,0x9051c0916090109,0x10c010901010916,0x210101012005011c,0x101010102010121,0x112010501010d01,0x2701271601010101,0x2701110116011c27,0x801010109011601,0x835010101060801,0x1608080101010801,0x2010135083c0808,0x9012f2f09210801,0x90009023d0201,0x309020909022f02,0x92f0c0902090109,0x909070909042f09]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_2 : List (List Nat) := [[w115,w158,w168,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w244,w252],[w62,w115,w158,w181,w208,w224,w244],[w115,w158,w181,w208,w224,w244,w253],[w63,w115,w158,w181,w208,w224,w244],[w76,w115,w158,w181,w208,w224,w235],[w16,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w212,w224,w235],[w115,w158,w181,w208,w224,w235,w239],[w49,w115,w181,w208,w224,w233,w235],[w24,w49,w115,w181,w208,w224,w235],[w115,w158,w181,w198,w208,w226,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_2 : LevelN true n124_T 7 n124_d7_2 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 256 8 [0x2001c160108011c,0x10908033f080200,0x8070804081c081c,0x1809090608090103,0x9031c0502090936,0x509090509080909,0x90609090609090a,0x81c081c08090909,0x81c080909080202,0x1802021c081c081c,0x60903090308081c,0x502090936180909,0x50908090909021c,0x90609090a050909,0x202081c081c0809,0x81c081c08090908,0x81c1802021c081c,0x101080902090208,0x908030002010000,0x1c081c0806030808,0x609080804080708,0x208081c24030209,0x2f010109080208,0x903010309000903,0x9040907092f092f,0x9030903172f0909,0x3011201002f0903,0x4010d010d010401,0x116012f011101,0xd000d00030003,0x32f001800040011,0x304030403040304,0x2f040d0d04040304,0x12f0411042f0d0d,0xdad90109010801,0x91c2f0200090000,0x409090903090409,0x9042f09092f0c09,0x404020201010709,0x411040404040404,0x344204340404d934,0x34340434044304,0x11000000,0x30034000400,0x30400da04000000,0x101010103010403,0xa01010019161601,0x1616160616190116,0x1db4701010e0e01,0x116013501070106]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_3 : List (List Nat) := [[w115,w158,w181,w208,w226,w235,w247],[w96,w115,w158,w181,w208,w226,w235],[w115,w158,w181,w208,w226,w235,w252],[w62,w115,w158,w181,w208,w226,w235],[w115,w158,w181,w208,w226,w235,w255],[w42,w115,w158,w181,w208,w226,w235],[w64,w115,w158,w208,w224,w235],[w115,w158,w181,w209,w224,w235],[w2,w115,w181,w208,w224,w233,w235],[w2,w24,w115,w181,w208,w224,w235],[w38,w85,w115,w158,w181,w224,w235],[w43,w85,w115,w158,w181,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_3 : LevelN true n124_T 7 n124_d7_3 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 256 8 [0x3501010606011601,0x100181601010101,0x1601010316160a01,0x4701010e010e1618,0x11e01061606dc01,0x101011606010701,0x13000101450a0101,0xe01470103011601,0x101350135010701,0x3518163518353501,0x1900011601163535,0x3503350316191600,0x716160e19163535,0x1601013503030719,0x4735163500350a00,0x303350707350e35,0x3503353519161616,0x106010618183503,0x190319030a001800,0x70e3535350e350e,0x160101350e0e070e,0x335160300350a00,0x3535350707350e35,0x3535353535161616,0x1c041c041c04350e,0x4041c041c041c04,0x164f2f0909040404,0x1604054f16051650,0x50052f09092f044f,0x417171750040517,0x40517042f09092f,0x2f0909042f09092f,0x116010301120100,0x1110111010d0105,0x300030001090116,0x1100110005000d00,0x5030d0316000900,0x1c0909030d030d03,0x50909050d050d05,0x404080816090916,0x5111045121045151,0x2121212121525121,0x1100000000212117,0x321000000,0x520004000000,0x101010d12012100,0x101160104013a01,0x160111040101db3a,0x1601120101012f01,0x10d05013a3a1916,0x1c01160127010101,0x11110101dc270101,0x1201010116010901,0x2727]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_4 : List (List Nat) := [[w85,w115,w181,w208,w224,w233,w235,w252],[w62,w85,w115,w181,w208,w224,w233,w235],[w24,w85,w115,w181,w208,w224,w235,w252],[w24,w62,w85,w115,w181,w208,w224,w235],[w115,w153,w158,w181,w198,w208,w224,w235],[w38,w115,w158,w181,w224,w235,w247],[w43,w115,w158,w181,w198,w224,w235],[w28,w115,w158,w181,w198,w208,w235],[w55,w158,w198,w208,w224,w235,w247],[w158,w181,w198,w208,w224,w233,w235,w247],[w24,w158,w181,w198,w208,w224,w235,w247],[w12,w158,w181,w198,w208,w224,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_4 : LevelN true n124_T 7 n124_d7_4 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 256 8 [0x404045117040404,0x1601040017040004,0x101190201010004,0x5a161201015add22,0x10011201010d010d,0x12f015b01120112,0x5b012f0101120125,0x1816191601010112,0x11616165c0101dd,0x1110104163a0401,0xd010116de013a01,0x501010d010d0d16,0x1011c0112012401,0x19161c0112010101,0x1627011626010124,0x116012701111616,0x107061606010109,0x101010107010601,0x15d19161c010601,0x1616161901162901,0x1de5e01010e0501,0x2f2f1c2f01090135,0x2f2f2f2f2f062f12,0xdf2f2f1902022f1b,0x2f2f2f1919e12fe0,0x82f082f2f20e25f,0x192f6108031b192f,0xdf192f19192f6219,0x12420e4642f1ce3,0x12f1c1c2fe52402,0x65e6e039011c2f20,0x1c1c1c1c2f2f03e7,0x61c5a1808081c24,0x1ce6e3e11c1c1c1c,0x1c1c621c66181c1c,0x1820e81d1818181c,0x1c1c1c1c081c]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_5 : List (List Nat) := [[w153,w158,w181,w198,w208,w224,w235,w247],[w83,w158,w181,w198,w208,w224,w235,w247],[w158,w198,w208,w224,w234,w235,w247],[w65,w158,w198,w208,w224,w235,w247],[w38,w158,w181,w198,w224,w235,w247],[w38,w158,w181,w224,w235,w247],[w43,w158,w181,w198,w224,w235,w247],[w158,w181,w198,w208,w224,w247,w257],[w158,w181,w198,w208,w222,w235,w247],[w28,w158,w181,w198,w208,w224,w235,w247],[w28,w158,w181,w198,w208,w235,w247],[w7,w55,w158,w198,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_5 : LevelN true n124_T 7 n124_d7_5 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 256 8 [0xe9671c191c2f2f1c,0x681c192f1c1c2f03,0x622f2f6239eb02ea,0x2f2f2f2f062f2f2f,0x2f072f2f2f2f2f1e,0x19192f69ec2f122f,0x2f2f06192f062f1c,0x2f2f2f192f2f2f1b,0x1c2f1c01011c2f06,0x12f242f2f2f2f2f,0x101010101011c2f,0x1012f1c01012f1c,0x5a2f01242f16012f,0x240101242f160101,0x2f2f162f012f182f,0x250101012f2f2f24,0x1011d2f01012401,0x1010d010101242f,0x12f01012f180101,0x5b2f2f5b1d5a1d5a,0x5b5b5a2f255a255a,0x101d01011d5a2f5a,0xe4255be22f2f6a5b,0x2fe85b5b1d2f25e7,0x2f5b2f5bea0101e9,0x15b2f5a2f2f5a2f,0x1d2f5bed5b2f2f01,0x125bf0ef0101ee25,0x1011d015a191c12,0x1c16191c01241c16,0x1c1c1c19011ceb01,0x250101011c1c1c61,0xd010101011c0101,0x1f10101161c0101,0x1c1c62621c011cf2,0x1c1c1c1c061c6906,0x251825181c1c241c,0x241c181c1c0606ed,0x1c5a1c1c1c1c1c1c,0x1c1c1c2f2f1c1cf3,0x1c39011c16636319,0x6b1c1c1c191c1901,0x1010101011c1c1c,0x11c010125ee2501,0x161c01011e010101,0x11c0163161c0101,0x1c061c2f24012f1c,0x161cf107011eef6c,0x631c16f401061c6d,0x19011c1c16191c01,0x1071c1c6c1c1c1c,0x1f06e0101010101,0x1016f010101011c,0x1cf2016c0101161c,0x2f242f02f5021601,0x2f122f2f1c2f2f19,0x34342f2f2f2f2f06,0x82f71f6332f2f2f,8]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_6 : List (List Nat) := [[w7,w38,w158,w181,w224,w235],[w55,w115,w198,w208,w224,w233,w235],[w24,w55,w115,w198,w208,w224,w235],[w12,w55,w115,w158,w198,w208,w224,w235],[w38,w55,w115,w158,w224,w235],[w115,w158,w181,w208,w224,w235,w249],[w62,w115,w142,w158,w208,w224,w235],[w12,w115,w181,w198,w208,w224,w233,w235],[w62,w115,w158,w198,w208,w224,w233,w235],[w38,w115,w158,w181,w198,w224,w233,w235],[w38,w115,w158,w181,w224,w233,w235],[w115,w158,w181,w208,w224,w233,w235,w254]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_6 : LevelN true n124_T 7 n124_d7_6 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x16c2c5b0b16c2c5b,0x48b62f090bcb616,0x74245b0b16c2c5b,0xbc5e5b091c82472,0x16c5e731d0e8e45b,0x3d85e2f1216c5e5b,0x16c5e731d0e8e65b,0xbc5e5b1796c5e5b,0xbcb65b178bc5e2f,0x86804010080402,0x1008346f8d00802,0x100804023dce804,0x201004020906804,0x1068041a0d00834,0x106804020d06804,0x100804020100834,0x1008347000c0604,0x10ec04023e0e804,0x3843608040200824,0x641a040603008f9,0x11f40d2e034660d,0xbc1a5f178101a74,0x34180c060101804,0x105e04020100804,0x64081919864662f,0x3d866e20c8bc0833,0x11f0787b970082f,0x10ee0417be4b82f,0x1048040c2f,0xc3805010041200,0x341203048244809,0x140a09048101209,0x1c1209020141209,0xc18790e0700000,0x1008160b0702c03,0x1e9c604040101209,0x3f408067e0d414fb,0x34fc7d3e0104804,0x4408160201008fe,0x4422011d004483a,0xe8740d1d034747f,0xe8743a1d3fc7411,0x17074e4008e8023a,0xe808117b810b804,0xe82cfb2e0100804,0xe8183a02058080d,0x10042f0c0e85e3a,0x44220e80014081c,0x2008060207]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_7 : List (List Nat) := [[w17,w115,w158,w181,w208,w224,w233,w235],[w40,w115,w158,w181,w198,w224,w235],[w121,w158,w181,w198,w208,w224,w235],[w12,w24,w115,w181,w198,w208,w224,w235],[w24,w62,w115,w158,w198,w208,w224,w235],[w24,w38,w115,w158,w181,w198,w224,w235],[w24,w38,w115,w158,w181,w224,w235],[w24,w115,w158,w181,w208,w224,w235,w254],[w17,w24,w115,w158,w181,w208,w224,w235],[w38,w115,w158,w181,w224,w235,w250],[w12,w38,w115,w158,w181,w224,w235],[w41,w115,w158,w198,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_7 : LevelN true n124_T 7 n124_d7_7 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0xbc12020481a0402,0x341a0d818145e1c,0x38480d068341a0d,0x3940402010180406,0x86002180c01a06,0x18fa0d030180c06,0x220700040180e07,0x180201008040601,0x32160e0040201,0x580c160c8042c01,0x40e01008042c16,0x1e9cc00020100816,0x1a0a240b0180904,0x474040b0480204,0xe80804021f84801,0xe802011d0347411,0xe82c04020580804,0x44222f1d0605e3a,0x1e074e71d0e8223a,0x4474047c010f004,0x4002400c10f004,0x44220e000101401,0x1400048bc0007,0x741a18068902c06,0x170023a008e8b65b,0xbc302f0e9e0b85c,0x58080d0c0585e2f,0xe8083a020303004,0xe81a180e8343018,0x102c2f178e80201,0x60083a1d0102c04,0x1a8305b7416c3018,0xbc3a1817c11f6f9,0x35080d030180c06,0x301804020301884,0x35082f020180c04,0x181806030180c2f,0x185e0403018080c,0x10080c178180cec,0x1e05e0403018080c,0xbc0804020105e44,0xbc0806020105e04]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_8 : List (List Nat) := [[w115,w140,w158,w198,w208,w224,w235],[w38,w115,w158,w160,w181,w224,w235],[w38,w115,w146,w158,w181,w224,w235],[w38,w115,w158,w181,w224,w235,w257],[w115,w154,w158,w181,w208,w224,w235],[w45,w115,w158,w181,w224,w235],[w115,w150,w158,w181,w208,w224,w235],[w46,w115,w158,w181,w198,w224,w235],[w10,w115,w158,w181,w208,w224,w235],[w12,w115,w158,w181,w208,w224,w240],[w115,w151,w158,w181,w208,w224,w235],[w115,w151,w158,w181,w208,w224,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_8 : LevelN true n124_T 7 n124_d7_8 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x10381c0180c0c06,0x180c0d068301804,0x305e2f82bf05e2f,0x1701a5c068341a0c,0x74023a008e82412,0x44225c068341a12,0x30085c020342c0d,0x605e041d0e80816,0x34b80d2e0345e18,0x474011d0441a0d,0x581a0d090742412,0x41c7506020580804,0x60302f08810223a,0xe81a1108be81a2f,0xe83c3a088e8740d,0xe8023a1d16dda5b,0x170743a3b9dcd401,0x105e04020580816,0x40004020bc5e2f,0x201008040202,0x14000d0000c0003,0x1200020000e00,0xc1800048000602,0x340a01008341803,0x7008040e0141a05,0x24122f020340a04,0x4380109004242f,0xbc0211008100204,0x7008040e0041201,0x24122f020442204,0x245e0402010082f,0x5e09048100809,0xbc2c16000042c01,0x600018000000,0x10000700014000d,0x240102010041200,0x341a2f0180c5e00,0x600a0d028341a0d,0x1c0e070301c0c0e,0x1101a060e3cc3806,0x180c06448603044,0x180e07030601a06,0x402001a8241235,0xc0203000000016,0xe00028000a00,0x4216048240004,0x240c090b0240000,0x14121c04810122f,0x240809030240a09,0x241809048241209,0x240409048844208,0x5e22008080200,0x3400030000c0000,0x800038000a00,0x400000301200,0xbc0c16178000009,0x10082f048245e22,0x180805179685e2f,0x24128a178bc082f,47]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_9 : List (List Nat) := [[w10,w115,w158,w181,w208,w224,w240],[w12,w51,w158,w181,w208,w224,w247],[w51,w153,w158,w181,w208,w224,w235,w247],[w43,w51,w158,w181,w224,w235,w247],[w28,w51,w158,w181,w208,w235,w247],[w53,w115,w158,w181,w208,w224,w235],[w12,w158,w181,w208,w216,w224,w247],[w153,w158,w181,w208,w216,w224,w235,w247],[w28,w158,w181,w208,w216,w235,w247],[w115,w156,w158,w181,w208,w224,w235],[w11,w115,w158,w181,w208,w224,w235],[w12,w115,w158,w181,w208,w224,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_9 : LevelN true n124_T 7 n124_d7_9 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x245e090b0242c09,0x141205048701204,0x241209020240c09,0x251409048844216,0xbc5e080e4202c08,0x7038060e168381c,0x80401d0e870301c,0x70381c10884382c,0x70382f18870381c,0x438120e0582c5a,0x702c1c0e0584a01,0x22c381c0b0702c1d,0x702c1c0e070381c,0x58381c848704e1c,0x4021c030702c06,0x1bc38160e0700c16,0x1c381c0e0583816,0x70bc1c0e0583807,0xc02010b0703909,0x100200000080400,0x200808068200a03,0x201209040201007,0x42010160b0581808,0x141008108201008,0x200a05028580a16,0x2300a05028183008,0x600a2c0c0140a8e,0x1410050c0800a05,0x61422028142c05,0x142c01128142c1e,0x40a160b004030a,0x40a05028040a16,0x40201028040201,0x205008041c01,0x40201008040401,0x1a00018000600,0x2400040001c0002,0x24000d0000c0400,0x6008040000,0x140000018000600,0x1c000004000020d,0x240011020000006,0x242009030240021,0x240c0904814121c,0x201206048241209,0x241202048244221,9]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_10 : List (List Nat) := [[w12,w33,w158,w181,w208,w224,w247],[w33,w153,w158,w181,w208,w224,w235,w247],[w33,w42,w158,w181,w224,w247],[w28,w33,w158,w181,w208,w235,w247],[w35,w115,w158,w181,w208,w224,w235],[w69,w115,w158,w181,w208,w224,w235],[w115,w153,w181,w202,w208,w224,w235],[w18,w115,w158,w181,w208,w224,w247],[w115,w158,w181,w201,w208,w224,w235],[w3,w115,w158,w181,w208,w224,w235],[w43,w115,w158,w181,w202,w224,w235],[w115,w158,w181,w208,w224,w241,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_10 : LevelN true n124_T 7 n124_d7_10 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x142005030201005,0x180a052d0140a5a,0x14301d330140a05,0x144221028404020,0x140a050296cb605,0x5a1822858140a10,0x1684e5a138580a05,0x9cb4270b09cb416,0x58205a2d0944e27,0x580a5a0b0142c05,0x140a1602858b405,0x942c5a2d058485a,0x22c0a05858944e27,0x140a162d0584e16,0x4344e05028944a16,0x640a06028180c06,0x140a05030040206,0x16c0b0c029b80a06,0x140a6c02815225b,0x141c0502c340a05,0x200201030140a05,0x101003000080400,0x200808068040003,0x201009048201007,0x1002011a8841008,0x101203000080400,0x4101c1a8700a03,0x100609048200807,0x703807038fc3804,0x1c06030180c0201,0x241209048000003,0x1438090b0240c09,0x241209048240c09,0x644005028bc5e0c,0x812090b87c1208,0x241209020241409,0xc0603158242e09,0xc0003018040401,0xc00010180c0601,0x10060701814060d,0x42e17010241203,0x4020d018040201,0x402030080c0200,0x41c05008041a05,0x440801008180e01,0x24061f018041201,0x44e05068141a16,0x7038190e0340227,0x9c221906a2c4c1c,0xbc2c09048582227,0x240c19870140a2f,0x92210f048bc1209,0x700a09000240009,0x10120904824121c,0x181209048141209,0x24000c048241209]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_11 : List (List Nat) := [[w115,w158,w181,w208,w224,w235,w248],[w115,w158,w181,w190,w208,w224,w235],[w55,w115,w181,w208,w224,w233,w235,w247],[w24,w55,w115,w181,w208,w224,w235,w247],[w12,w55,w115,w158,w181,w208,w224,w247],[w55,w115,w153,w181,w208,w224,w235],[w43,w55,w115,w158,w181,w224,w235],[w19,w115,w158,w181,w208,w224,w247],[w115,w158,w181,w208,w217,w224,w235,w247],[w115,w158,w181,w208,w217,w224,w235],[w4,w115,w158,w181,w208,w224,w235],[w28,w36,w115,w158,w181,w208,w235,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_11 : LevelN true n124_T 7 n124_d7_11 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0xa2202008040401,0x80201068040009,0x40609048080a01,0x40a0c008080201,0x101a0102804020e,0x180207008042201,0x80402010640209,0x80001000040001,0x804010100c0402,0x10040701014040d,0x10050f000241202,0x25008023207126df,0x38028981c0912,0xccae000446200a,0x244807024512804,0x402e1010240424,0xc0000008340000,0x619000001200,0xc32000380c0000,0x340a0d0c80c3203,0x9c0201138341a05,0x9c4e1106864381c,0x343216048242c11,0x3629120e034321c,0x181209048641a74,0x1812050e0242c09,0x700c09048241209,0x241025128140a1c,0x241205048240409,0x81216090880209,0x802062d1684617,0x80202000483e01,0x3844050200c0803,0x10b45a09000020d,0x81209040100e07,0x40001010040201,0x340a010080c0204,0x1c0201070140201,0x240211020040206,0x242c11028240a01,0xbc0e4b004025e]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_12 : List (List Nat) := [[w94,w158,w181,w208,w224,w235,w247],[w12,w115,w181,w208,w224,w233,w235,w247],[w12,w115,w181,w208,w224,w233,w247],[w2,w115,w181,w208,w224,w233,w235,w247],[w61,w115,w158,w208,w224,w235,w247],[w65,w115,w158,w181,w208,w224,w233,w235],[w40,w115,w158,w181,w224,w235,w247],[w43,w115,w158,w181,w224,w233,w235,w247],[w43,w115,w158,w181,w224,w233,w235],[w20,w115,w158,w181,w208,w224,w247],[w115,w158,w181,w208,w224,w230,w235,w247],[w115,w158,w181,w208,w224,w230,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_12 : LevelN true n124_T 7 n124_d7_12 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x4020100818022f,0x40208008040206,0x802180b0180201,0x1802010b0602c16,0x42c01038040216,0x454f4080f0840408,0x2010088b0586a0a,0x23042e304008421e,0x8442214b8844221,0x5c4221108201021,0x5c42218ba304221,0x8a41e040863021,0x8634210bc651899,0x1004040c8645e2f,0x200c06030183202,0x7c3e1f040201006,0x641c8c460083202,0x1a36193a038e80e,0x1c0807050640806,0x123802030180c06,0x103804030700402,0x34b45a2d01a3a24,0x39180e068381a12,0x181006030180ce5,0x83e1f0e8201008,0xa00022d168041f,0x1c2217030180d1d,0x480c06030180e06,0x9a2e01092713605,0x242c27088643919,0x1fc221113804031e,0x144e050689c1a27,0x9c4e271389e3e27,0x9c2312130044e01,0x722a26138444e27,0x46c4e190e09c1a27,0x242c09048584e27,0x701216048181209,0x241209048181205,0x180a050e0700c09,0x241202048241006,0x40c9d0481c1209,0x23024058d07e301f,0x812160305c031e,0x80206030180c06,0x800060fc4c3e01,0x4583e028d004221f,0x142e060200c0803,0x36400d028341c8c,0x180001038442e04,0x409048200c06]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_13 : List (List Nat) := [[w5,w115,w158,w181,w208,w224,w235],[w121,w158,w181,w208,w224,w235,w247],[w12,w24,w115,w181,w208,w224,w235,w247],[w12,w24,w115,w181,w208,w224,w247],[w2,w24,w115,w181,w208,w224,w235,w247],[w24,w65,w115,w158,w181,w208,w224,w235],[w24,w43,w115,w158,w181,w224,w235,w247],[w24,w43,w115,w158,w181,w224,w235],[w115,w149,w153,w158,w181,w208,w224,w247],[w115,w149,w158,w181,w206,w224,w247],[w43,w115,w149,w158,w181,w224,w247],[w115,w149,w158,w181,w208,w222,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_13 : LevelN true n124_T 7 n124_d7_13 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x40001010040201,0x340a010080c0204,0x1c0201070140201,0x240211020040206,0x180c01178042c09,0x40201008200201,0x400180b0040206,0x42c180b0042c16,0x40e01008580c01,0x580052908580216,0xd415223d0d41400,0x282e2110c8c2c17,0x844221108844221,0x84428e10b982e21,0x842f24470d46a21,0x2782e002914a421e,0x10001c000842f25,0x40806000284816,0x22c0201138242c12,0x9c4e1192a2e489b,0x9c0201138340a05,0x9c38270c8702227,0x442216048242c27,0x444e278a22c4e27,0x82e0904c891627,0x7820160b0582c16,0x703809048582c16,0x582c160b26c2c10,0x582c1608058209a,0x582c102d0582c1d,0x582c160f0582c16,0x582c270e0701209,0x5940160b0982c16,0x2842c160b0582d26,0x7012090b0582c20,0x582c160f0584a1c,0x782c16050583c1e,22]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_14 : List (List Nat) := [[w28,w115,w149,w158,w181,w208,w247],[w98,w158,w181,w208,w224,w235,w247],[w115,w153,w181,w208,w224,w235,w250],[w66,w115,w158,w208,w224,w235,w247],[w43,w115,w158,w181,w224,w235,w250],[w117,w158,w181,w208,w224,w235,w247],[w12,w115,w153,w181,w208,w224,w235],[w12,w43,w115,w158,w181,w224,w235],[w12,w117,w158,w181,w208,w224,w247],[w12,w113,w158,w181,w208,w224,w247],[w12,w115,w153,w158,w181,w208,w224,w247],[w12,w115,w153,w181,w208,w224,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_14 : LevelN true n124_T 7 n124_d7_14 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x582c1e030583c16,0xd46a6e0b0582c16,0x582c5e0e0701209,0x582c160b0a42c16,0x40a0117c982c6e,0x41201008044a01,0x582e1f060040201,0x243801010040209,0x42c09008040a09,0xd46a01008041201,0x701209048581209,0x245e2f000024e09,0x140a0204824081c,0x201209048643220,0x243e090f85c3e09,0x241409010241327,0x141209150240a05,0x2812040b8265009,0x24122b0485c1209,0x240227028241205,0x2412090ea2c4c01,0x24120d048701216,0x9c120908ca0121c,0x940a01178041209,0x40201008240201,0x24112104004020c,0x241208008040200,0x40208048040208,0x1008000209,0x3000041800,0x1a8601209,0x240a09028241200,0x7012160489c0201,0x242209138243809,0x48a2a18048141209,0x243a09048741209,0x241008048201208,0x203808048241208,0x48c1009048204005,0x241209048241209,0x241209040201208,0x20300804014101c,0x241209048841009,0x24041f0b0241209,0x24120904824121f,0x60312902814381c,0x2412090f8844209,0x1209]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_15 : List (List Nat) := [[w12,w83,w115,w181,w208,w224,w247],[w12,w115,w158,w181,w206,w224,w247],[w12,w43,w115,w158,w181,w224,w247],[w12,w115,w158,w181,w208,w222,w247],[w12,w28,w115,w158,w181,w208,w247],[w115,w153,w181,w208,w224,w235,w251],[w115,w153,w158,w181,w208,w224,w235,w254],[w65,w115,w153,w158,w181,w208,w224,w235],[w115,w153,w158,w181,w208,w224,w247,w255],[w42,w115,w153,w158,w181,w208,w224,w247],[w115,w153,w158,w181,w206,w224,w235,w247],[w115,w153,w158,w181,w206,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_15 : LevelN true n124_T 7 n124_d7_15 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x841209048242c09,0x140a1c0e0243e21,0x241202048203020,0x241209950240a09,0x70121604a6c1209,0x24120904a6c1205,0x780a050e0704809,0x24128e460242018,0x2412050e014129a,0x9c1209048141209,0x2412270e0242c09,0x140a05090241209,0x243018470703809,0x4a81226048264917,0x24132b04a801209,0x1438090b0240c09,0x241209048242e09,0x60400502870380a,0x2812090b85c1218,0x1812090b8241209,0x242c09030241209,0x241209048240a1c,0x242e211088c3006,0x24121802814381c,0x2412090e0245209,0x148a40100cac1205,0x4380100cb4032c,0x4120100804032e,0x8c2f2f110040202,0x88001c000083800,0x8a6009080643804,0x5a6222858140a16,0x28daa01008253409,0x402014d8053732,0x64321c008044422,0x26c3c05090880a1c,0x642c09048583c9b,0x884409048884419,0x4422]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_16 : List (List Nat) := [[w115,w153,w158,w181,w208,w224,w235,w256],[w43,w115,w153,w158,w181,w208,w224,w235],[w43,w115,w153,w158,w181,w224,w235,w247],[w43,w115,w153,w158,w181,w224,w235],[w115,w153,w158,w181,w208,w222,w235,w247],[w115,w153,w158,w181,w208,w222,w235],[w28,w115,w153,w158,w181,w208,w235,w247],[w28,w115,w153,w158,w181,w208,w235],[w115,w153,w158,w173,w181,w208,w224,w235],[w115,w153,w158,w181,w208,w219,w224,w235],[w115,w153,w158,w181,w208,w224,w235,w255],[w67,w115,w158,w208,w224,w235,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_16 : LevelN true n124_T 7 n124_d7_16 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x80a001185daa32,0x141a0d028000a00,0x40209130242c22,0x140a0d028366933,0x40201138044e05,0x4438190c8700201,0x5812090b0444e27,0x5940a0048243219,0x4cd4601008241409,0x40201030040c23,0x143804020700201,0x100c17020142211,0x5c32190b0241216,0x582e170b8241217,0x4d26401008245209,0x8c3c071181c4623,0x40201030040c23,0x64320700806190a,0x246a052f1780a07,0x4d412090c8646a09,0x80201004c66136,0x1205000000201,0x701201178400009,0x800a01010040204,0x40201008240201,0x4b8021f048582e1f,0x14120a008080201,0x40a01008a80205,0x41401020581337,0x209158042e01]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_17 : List (List Nat) := [[w43,w115,w158,w181,w224,w235,w251],[w44,w115,w158,w181,w224,w235,w247],[w29,w115,w158,w181,w208,w235,w247],[w115,w158,w181,w209,w224,w235,w247],[w115,w158,w181,w208,w225,w235,w247],[w2,w83,w115,w181,w208,w224,w235],[w2,w115,w158,w181,w206,w224,w235],[w2,w43,w115,w158,w181,w224,w235],[w2,w115,w158,w181,w208,w222,w235],[w2,w28,w115,w158,w181,w208,w235],[w83,w115,w158,w181,w208,w224,w235,w254],[w65,w83,w115,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_17 : LevelN true n124_T 7 n124_d7_17 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x4021c00ce00205,0x700226048591626,0x4dc021c008041a01,0x44e01008440211,0x240a01028041339,0x40a01008340205,0x24020112870020e,0x7c1216008040201,0x404090e0080201,0x4402110b0243801,0x4122b0085c0201,0x180207048580c01,0x700211008180201,0x40201048040a01,0x802010f8242c01,0x24380100808121c,0x140201070040a05,0x43801008267201,0x40209008044a05,0x40200048580201,0x700201018243826,0x4020e008140a09,0x42216048340205,0x267401500040211,0x40c05008700201,0x580201008041201,0x243829008040009,0x140a090e0040203,0x4ec0205008041c01,0x40211008182c09,0x7c0201048180207,0x402010e004032d,0x244221048040201,0x243801100140216,0x44401008040a09,0x6700500870021c,0x783c01008393601,0x153c8c028041201,0x4540500814121c,0x70021c00b540201,0x4402019d89c0201,0x5813258c8240211,0x408010b8040201,0x4021102804021c,0x24022b0b8043c05,0x282e010b0242e17,0x43801118040201,0x4033a028040207,0x844601048041c05,0x1412090e0140221,0x4f06468008040609,0x806000e008560a,0x321c0e011141c]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_18 : List (List Nat) := [[w43,w83,w115,w158,w181,w224,w235,w247],[w43,w83,w115,w158,w181,w224,w235],[w95,w158,w181,w208,w224,w235,w247],[w41,w115,w158,w181,w224,w235,w247],[w43,w115,w158,w181,w224,w234,w235],[w21,w115,w158,w181,w208,w224,w247],[w115,w154,w158,w181,w208,w224,w235,w247],[w43,w115,w158,w181,w224,w235,w254],[w45,w115,w158,w181,w224,w235,w247],[w115,w158,w181,w208,w222,w235,w254],[w28,w115,w158,w181,w208,w224,w235,w254],[w28,w115,w158,w181,w208,w235,w254]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_18 : LevelN true n124_T 7 n124_d7_18 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x402096a858129a,0x140a0d02835408b,0x40227008044e05,0x9c4e110e064321c,0x981212048982c11,0x64328b758040216,0x45f2a048981226,0x40201030040206,0x581801008040208,0x583004008582c18,0x1c02010b0180201,0x168b45a030042c01,0x641c0d07034320d,0x180c2f760bc0c0e,0xbc5e2f030bc0c06,0x16948190c88c461d,0x180c04038100e5a,0x180e04038443204,0x141a27068180c06,0x9c4e272589c0a27,0x984e27500044e01,0x704e0d138704e1c,0x241216048242c1c,0x143809118240c09,0x241209048240c09,0x180c05028bc5e0c,0x24120902024122f,0x400090b0240e09,0xcce01008240401,0x14393f9f4f4ce0c,0x67a01008900205,0x701209048704c01,0x42201088581201,0x140209a00044e01,0x41a01028240a01,0x945e01070040a01,0x40201008240201,0x72780100cbc1216,0x581204008043809,0x68201008440204,0x100801008041342,0x10380405004033e,0x40a01020241209,0x24220102804021e,0x40209378040804,0x43d41071b14a4b,0x12c0343528040e01,0x4033f008040a01,0x24d8090e0700a29,0x40a05048043809,0x26840102804020e,1]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_19 : List (List Nat) := [[w30,w115,w158,w181,w208,w235,w247],[w43,w65,w115,w158,w181,w224,w235],[w65,w115,w158,w181,w208,w222,w235],[w28,w65,w115,w158,w181,w208,w224,w235],[w28,w65,w115,w158,w181,w208,w235],[w115,w139,w158,w181,w208,w224,w235],[w28,w115,w158,w181,w208,w235,w255],[w115,w155,w158,w181,w208,w224,w247],[w28,w115,w158,w181,w208,w247,w255],[w115,w145,w158,w181,w208,w224,w247],[w28,w42,w115,w158,w181,w208,w247],[w28,w115,w158,w181,w206,w235,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_19 : LevelN true n124_T 7 n124_d7_19 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x180207048580c01,0xbc0211008100201,0x40201048040a01,0xac0201118242c01,0x2408010081c121c,0x140201070040a05,0x70380d008268001,0x7002010b0700a05,0x4402010e0643819,0x48121c0e0704e1c,0x643801008703809,0x102c1c04870121c,0x70081c020700201,0x1038040e0100201,0x2a01204020100804,0x103801008700809,0x101204020100804,0x10061c020100809,0x700e070c870082f,0x5832070e01d4e06,0x1c02010b07032a7,0x1402010e0643819,0x18121c0e070321c,0x1b02c010081c3809,0x70121c04870321c,0xc2c010b0040016,0x601018000000,0x10000700014000d,0x4700003040001200,0x240e25048941c00,0x240206558241c09,0x2ac1209558255601,0x1438090481c3809,0x241209028241209,0x94b45a092b00c06,0x703809048402025,0x1686410030182c5a,0x9431440f048205a,0x14381c048181225,0x241209030255605,0x70380904d101330,0x240a09048240a09,0x200a09048181209,0x940a050906c1006,0x703816028201025,0x2300a05028181205,0x140a8e460140a1b,0x580a05028142405,0x144a052f0942c05,0x700a16028142c05,0x582c0502824121c,0x146b0d028580a05,0x380a050b0140b31,0x7812160f0040a05,0x40a010e0043c01,0x242c01008040209,0x7038054b0040332,0x14121c008043809,0x104b580205]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_20 : List (List Nat) := [[w28,w115,w158,w181,w206,w235],[w115,w156,w158,w181,w208,w224,w235,w247],[w28,w115,w158,w181,w208,w235,w256],[w31,w115,w158,w181,w208,w235,w247],[w28,w43,w115,w158,w181,w208,w235],[w115,w144,w158,w181,w208,w224,w235],[w43,w115,w158,w181,w224,w247,w257],[w27,w43,w115,w158,w181,w224,w247],[w43,w115,w158,w181,w222,w235,w247],[w43,w115,w158,w181,w222,w235],[w43,w115,w158,w181,w224,w235,w258],[w28,w43,w115,w158,w181,w224,w235,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_20 : LevelN true n124_T 7 n124_d7_20 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x26c1c9b00838029b,0x71360e0e039360e,0x24121602a6c1c05,0x438014d8053616,0x39360e008140216,0x643801048042c01,0x580a0e070143819,0x701c0e0e0581209,0x143809048700a0e,0x242c0e028241c09,0x40209010040200,0x784a01a28441a22,0x5802010e0043c01,0x40e29008068a09,0x412d6008143801,0x180207048580c01,0x700211008180201,0x40201048040a01,0x2580201118242c01,0x2438010081c121c,0x140201070040a05,0x1c0a07008241a01,0x144e5e02894dc5e,0x1780a5e028040206,0x402070c8140e05,0x14bc6c028241205,0x14bc5e028044e01,0x140a1c0c8700a6e,0x40c01000141209,0x600018000000,0x400008340a00,0x440800000180e00,0xa00040001200,0x140a0d028002200,0x241212048141205,0x9c12271389c381c,0x254009500241209,0x241227048703809,0x242209048242c09,0x582c160b1682c09,0x24121c0e2802c12,0x582cad0b09c2c16,0x582c160b09c2c16,0x442c270b0582ca0,0x141205008142c16,0x402250e0043c01,0x2713801008040209,0x71160100ccc1216,0x58121c008043809,0x4220104b58029c,0x700a11028440a01,0x142205088702205,0x2b802ae028241205,0x422010b0043801,0x700209008580211,0x442211088703219,0x702c09048582211,0x7012090e0443811,0x142216048441216,0x402270e0043c01,0x980201500242c01,0x35802270e004021c,0x441216128040209,0x5381604805389b,1]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_21 : List (List Nat) := [[w28,w43,w115,w158,w181,w224,w235],[w28,w43,w115,w158,w181,w235,w247],[w28,w43,w115,w158,w181,w235],[w43,w115,w158,w161,w181,w224,w235],[w43,w115,w144,w158,w181,w224,w235],[w43,w115,w158,w181,w224,w235,w257],[w46,w115,w158,w181,w224,w235,w247],[w46,w115,w158,w181,w224,w247],[w47,w115,w158,w181,w224,w235,w247],[w28,w122,w158,w181,w208,w235,w247],[w28,w115,w158,w181,w208,w211,w235,w247],[w12,w115,w152,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_21 : LevelN true n124_T 7 n124_d7_21 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x44e27068140a27,0x9c4c271389c021d,0x4021c1386438a0,0x9c0a5e0b0241216,0x538271389de205,0x2804e275009c0227,0x58321c1387140a0,0x242c9c008581209,0x240a0102844029c,0x24021c008380205,0x4d01216008040201,0x438090e2800201,0x140a27008243801,0x2704e01a30044e5e,0x9c321c5009d4027,0x44e16048242c1c,0x700a5e029780a01,0x141209028703205,0x3c8021c0089c0227,0x412010b0061216,0x264c160e064321c,0x7012090e05a5609,0x9c0a05028141a05,0x442205068040a01,0x51c1a05028343805,0x240a0513814221c,0x140a05028140a09,0x44e01028141a0d,0x143805068701a05,0x44220502d204e05,0x242211028241205,0x141209068240a05,0x240227138243c09,0x9812090f0243a01,0x9c3809048703809,0x2412090b0241209,0x140a09048140a05,0x381205048241a09,0x24120603018381c,0x243a091a8741206,0x7112090488c3a09,0x701209038701209,0x441206030241206,0x2412060481c1209,0x1680a5a030140c06,0x70b4050e014b405,0x242405028180a06,0x180c06030900a09,0x183806033cc0c1c,0x180c06030180c06,0x180c1c11a2c381d,0x7116090488c0c06,0x7012090e0183806,0x140c06048256006,0x41a01028240a01,0x183801070040a01,0x40201008240201,0x7116010088c1216,0x58121c008040e09,0x40e01008440206,0x182c01030041206,0x180216008780206,0x580201008046a01,0x582c2b008044618,0x382c180b0040207,0x518026e008041c01,0x38bc06008440216,0x1780201070242c5e,0x3000000b0000000,0x241200000180000,0x240000000006a16]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_22 : List (List Nat) := [[w12,w115,w158,w183,w208,w224,w235],[w56,w115,w158,w181,w208,w224,w235],[w7,w117,w158,w181,w208,w224,w235],[w102,w115,w181,w208,w224,w233,w235],[w24,w102,w115,w181,w208,w224,w235],[w111,w115,w158,w181,w208,w224,w235],[w12,w96,w115,w181,w208,w224,w233],[w61,w96,w115,w158,w208,w224,w235],[w20,w96,w115,w158,w181,w208,w224],[w12,w24,w96,w115,w181,w208,w224],[w46,w96,w115,w158,w181,w224],[w115,w118,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_22 : LevelN true n124_T 7 n124_d7_22 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 256 8 [0x4092f0906091609,0x609050905091c09,0x2121180909090409,0x201011609500909,0x202020900090200,0x4020d0205060302,0x1602090100020702,0x20216160202f502,0x1602170202333402,0x101090900000809,0x909087305082f08,0x400040821082108,0x3521080208080800,0x808853508080101,0x111000008080000,0x2108000800010100,0x3504000000000300,0x202000201010600,0xd08050304080301,0x909080100080408,0x808350808060808,0x2108082108080808,0x3508088535080835,0x8082f0204020808,0x874080802020806,0x80808040807080e,0x3508b40808080608,0x1608080806080808,0x2090935083c0808,0x835170808080702,0x3521350808353508,0x3c06060606353cb8,0x63c3c3c3cb83cb8,0x1d35061d06063535,0x35353c351d351d35,0x606060606063535,0x8b3c063535060606,0x3506063535063cb9,0x100090101010635,0x105010401030102,0x10801070104010d,0x81817080109]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_23 : List (List Nat) := [[w8,w55,w115,w158,w181,w208,w224,w235],[w24,w55,w115,w125,w181,w208,w224,w235],[w8,w115,w158,w181,w208,w224,w235],[w115,w125,w181,w208,w224,w233,w235],[w24,w115,w125,w181,w208,w224,w235],[w62,w115,w125,w158,w208,w224,w235],[w24,w55,w115,w181,w208,w224,w235,w241],[w97,w115,w158,w181,w208,w224,w235],[w115,w181,w208,w224,w233,w235,w241],[w24,w115,w181,w208,w224,w235,w241],[w12,w115,w158,w181,w208,w224,w241],[w66,w115,w158,w208,w224,w235,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_23 : LevelN true n124_T 7 n124_d7_23 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x240608000240400,0x100802000085e02,0x80008008041203,0x241208048240009,0x240a09028240c03,0xbc5e01008101207,0x243805a55240201,0xd06802010080809,0x80802010080402,0x97749010080402,0x82e34a58080402,0x804341a0086802,0x100804020100000,0x5317abc5e52a2204,0x1004020b0cc381c,0x24121c0d859ae04,0xc08000100a994b,0x202008040204,0x41a01018040801,0x2402040081c0205,0xbe9d4d048041001,0x3057e2f178585e18,0x804c0a6809670f,0x80408010080402,0x804c0608280402,0x804020101004c1,0x281402010080802,0x1d96ac2a74456b10,0xf408043b1d80804,0x320000010080a,0x18000000,0x83009060240000,0xc0a09000000000,0x241202178081209,0x245e2f048240409,0x812021e8085e09,0xbc1209178081209,0x1209178241204]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_24 : List (List Nat) := [[w115,w116,w158,w181,w208,w224,w235],[w1,w115,w181,w208,w224,w233,w235],[w1,w24,w115,w181,w208,w224,w235],[w55,w62,w115,w208,w224,w233,w235],[w24,w55,w62,w115,w208,w224,w235],[w55,w115,w129,w158,w208,w224,w235],[w115,w117,w181,w208,w224,w233,w235],[w2,w12,w115,w181,w208,w224,w233,w235],[w115,w181,w184,w208,w224,w233,w235],[w1,w12,w115,w181,w208,w224,w233,w235],[w115,w128,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w243]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_24 : LevelN true n124_T 7 n124_d7_24 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x40801008000201,0x40601010040009,0x10020d008140204,0x41201040040e01,0x53c2c160b032a14f,0xd80804020201004,0xd98804618100402,0xd86c04618201004,0x11000000000,0x18000150,0xc0804003040004,0x8100a040080803,0x20100204010094b,0x1010083a022a202,0x80552040201008,0x101008021d8ec04,0x1008043b0100808,0x10080a020101008,0x10ec0402010094c,0x1008043a012a604,0x30381c010080603,0x10085f0c820100c,0x101a0d010081008,0x204353a880c1004,0x201008040204221,0x201008040101004,0x202e21040201002,0x286a7aaa0204208,0x55810b3020209b55,0x201008040118e04,0x200408040200808,0x32006030402008c7,0x40201008201002,0x40202008000401,0x14020c010040203,0x40e01020041a01,0x300402008240208,0xbc1216010080e02,0x120200824022f,0x241202178080009,0x812090480c1202,0x105e09048bc1809,0x90481c1209]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_25 : List (List Nat) := [[w61,w115,w128,w158,w208,w224,w235],[w61,w115,w158,w208,w224,w235,w243],[w61,w115,w158,w185,w208,w224,w235],[w40,w115,w158,w181,w224,w235,w252],[w115,w129,w158,w181,w208,w224,w233,w235],[w115,w140,w181,w208,w224,w233,w235],[w115,w158,w179,w181,w208,w224,w235],[w115,w119,w158,w181,w208,w224,w235],[w15,w115,w158,w181,w208,w224,w235],[w12,w24,w115,w117,w181,w208,w224,w235],[w24,w115,w117,w181,w208,w224,w235],[w24,w115,w181,w184,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_25 : LevelN true n124_T 7 n124_d7_25 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x80402010081802,0x82c07010300402,0x380402010080404,0x80e0202008e802,0x85e020155c0408,0xbc3202010080408,0x8040217808042f,0xbc0402178080402,0x80404038080404,0x8040201008042f,0x5600419010301002,0x81019010180406,0x1d00402010080402,0x80802038081c02,0x341a0d068341a08,0xd804366501a0006,0x201008010200402,0x780402038440e11,0x5640e11288080224,0x40181ca88040401,0xd43cb37e144101d,0x81008040100808,0xd41808020201008,0x201000000201085,0x38fd00820021c,0x101008040080002,0x2410080300c1152,0x2008080e0203803,0x2010090480c1000,0x40009008040208,0x1402040080c0202,0x40e01020041a01,0x241035008240208,0x1203000bc0201,0x245e09018000609,0x24120404820122f,0x200008018245e09,0x201021108d41523,0x10080410c840000,0x20060301884a404,0x100000018100604,0x3020100603]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_26 : List (List Nat) := [[w24,w115,w129,w158,w181,w208,w224,w235],[w24,w115,w140,w181,w208,w224,w235],[w115,w130,w158,w181,w208,w224,w235],[w66,w115,w130,w158,w208,w224,w235],[w12,w115,w158,w182,w208,w224,w235],[w6,w117,w158,w181,w208,w224,w235],[w12,w52,w115,w158,w181,w208,w224,w235],[w34,w115,w117,w158,w181,w208,w224,w235],[w12,w115,w158,w181,w209,w224,w235],[w2,w113,w158,w181,w208,w224,w235],[w89,w115,w158,w181,w208,w224,w235],[w115,w120,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_26 : LevelN true n124_T 7 n124_d7_26 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x281401008004801,0xc00002a600,0x5681000040000003,0x180e0a00,0x40201000d40800,0x40401000080201,0x41802008040601,0x1c0204008340205,0x80401048041001,0x8040c010302e02,0x8040201030041c,0x701802060080402,0x80402010080802,0x5c04040117c0405,0x5c0402048241002,0x30003200,0x1400050000c0003,0x241200020000c00,0x240000000004218,0x56c1000,0x201000040001200,0x402050e0201208,0xc0040200,0x1400050000c0003,0x241200088014000,0x24000000002a818,0x56c1000,0x41009048000000,0xc02000080c0201,0x40a01068040601,0x200209008100207,0x407560180c0601,0x40401000240201,0x340205008100203,0x41001038040801,0x178d40209]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7_27 : List (List Nat) := [[w103,w115,w129,w158,w181,w208,w224,w235],[w103,w115,w158,w181,w208,w224,w235],[w74,w115,w129,w158,w181,w208,w224,w235],[w23,w115,w129,w158,w181,w208,w224,w235],[w115,w158,w170,w181,w208,w224,w235],[w115,w158,w174,w181,w208,w224,w235],[w115,w158,w172,w181,w208,w224,w235],[w115,w131,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l7_27 : LevelN true n124_T 7 n124_d7_27 :=
  levelStep_fast (nl := 135) (nx := n124_x6) (hintWords 512 7 [0x80201000040202,0x600018000201,0x10000700014000d,0x201010001200,0x402010b070380c,0x40001008040804,0x40200040040201,0x4080101d681002,0x1c0204008340205,0x40001048041001,0x402000b0040201,0x40a01020040602,0x20020700810020d,0x40201000041201,0x200401008001001,0x40a010200406d1,0x20020700810020d,0x100201008041201,0xc0202008000204,0x41a01028040801,0x2402080081c0204,0x7038300e01]) n124_cfg n124_l6 n124_len6 rfl (by decide +kernel)
def n124_d7 : List (List Nat) := ((((n124_d7_0 ++ (n124_d7_1 ++ n124_d7_2)) ++ ((n124_d7_3 ++ n124_d7_4) ++ (n124_d7_5 ++ n124_d7_6))) ++ ((n124_d7_7 ++ (n124_d7_8 ++ n124_d7_9)) ++ ((n124_d7_10 ++ n124_d7_11) ++ (n124_d7_12 ++ n124_d7_13)))) ++ (((n124_d7_14 ++ (n124_d7_15 ++ n124_d7_16)) ++ ((n124_d7_17 ++ n124_d7_18) ++ (n124_d7_19 ++ n124_d7_20))) ++ ((n124_d7_21 ++ (n124_d7_22 ++ n124_d7_23)) ++ ((n124_d7_24 ++ n124_d7_25) ++ (n124_d7_26 ++ n124_d7_27)))))
theorem n124_l7 : LevelN true n124_T 7 n124_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n124_l7_0 (LevelN_append n124_l7_1 n124_l7_2)) (LevelN_append (LevelN_append n124_l7_3 n124_l7_4) (LevelN_append n124_l7_5 n124_l7_6))) (LevelN_append (LevelN_append n124_l7_7 (LevelN_append n124_l7_8 n124_l7_9)) (LevelN_append (LevelN_append n124_l7_10 n124_l7_11) (LevelN_append n124_l7_12 n124_l7_13)))) (LevelN_append (LevelN_append (LevelN_append n124_l7_14 (LevelN_append n124_l7_15 n124_l7_16)) (LevelN_append (LevelN_append n124_l7_17 n124_l7_18) (LevelN_append n124_l7_19 n124_l7_20))) (LevelN_append (LevelN_append n124_l7_21 (LevelN_append n124_l7_22 n124_l7_23)) (LevelN_append (LevelN_append n124_l7_24 n124_l7_25) (LevelN_append n124_l7_26 n124_l7_27)))))
def n124_x7 := toC16 n124_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_len7 : 332 = n124_d7.length := by decide +kernel
def n124_d8_0 : List (List Nat) := [[w85,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w247],[w12,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w194,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w246],[w55,w101,w115,w158,w181,w208,w224,w235],[w101,w115,w149,w158,w181,w208,w224,w235],[w12,w101,w115,w158,w181,w208,w224,w235],[w101,w115,w158,w181,w208,w224,w235,w252],[w62,w101,w115,w158,w181,w208,w224,w235],[w115,w158,w175,w181,w198,w208,w224,w235],[w115,w158,w175,w181,w208,w224,w235,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_0 : LevelN true n124_T 8 n124_d8_0 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 256 8 [0xd010606000a0a01,0xe010d030c010c03,0x11010e130d010d12,0x130a060114061306,0x1301171610011511,0x6060a0106001016,0x60106011601030a,0x1601160106010601,0xa000300030001,0xa06000606000a,0x319031903160018,0xa16031603190306,0x16161818160a0606,0x1c01060106161806,0x1d0105010f161b01,0x106011e06011d06,0x100106091006161e,0x51c19191c101001,0x161f06061e051212,0x1d7d616d509091b,0x1c191c0a1f13010a,0x9241c191c061c05,0x10c010d1c1c2409,0x5120506050c1c0d,0xf0e051205091209,0xd80d050e010d010f,0x1e061609060916d9,0x611010601152811,0x60006060914da06,0x100006081300db08,0x30c000c030d0010,0x80d000d080e000d,0x80600060811000e,0x808000a0a0911,0x51d1805032c1803,0x9d50908182c180a,0x800030003001b08,0x82d000b08000800,0x3100a080a091000,0x30a032d0305031d,0x80a051d05080909,0x308090908080909,0xc04040603030619,0x30c040c04060303,0x60604190619060d,0x324032f06192f04,0x30c032403030c03,0x3300312030d030c,0x32f033003040306,0x412030c04030c0c,0x24030406030c0403,0xc040e030c040304,0xc0411030c040d03,0xc0410030c040603,0x40606040c042403,0x2f0406042f24122f,0x1c06181c18061806,0x606060605061805,0x606180609090606,0x1f1c101806090f09,0x617051212051cdc,0x1fde0909dd311f06,0x101f13090a09d7df,0x171c061c051c121c,0xd1c1c240909241c,0x6050c1c0d090c09,0x1205091209051205,0xd050e090d090e05,0x1117060609060917,0x609060611090609,0x1b00000c000006,0x2400000600000c00,0x6060000e0,0x6002400120003,0x2003100e1000a,0x300000c03000000,0x170024000d001b,0x192f00dc0004,0x3000000032400,0x303330b0000340b,0x600000800e2030a,0x60000d70000,0x3000300000010,0xa00350010001d,0x10080000dd3100,0x1600060006e30022,0x2222000000,0x24001200030003,0x30a000a0006,0x6000000000b,0x600001300001b,0x6060000e42c00,0x12000300030000,0xa000a00060024,0x3000300000008,0xa00170005001d,0x181b080000de0900,0x212c2c000000,0x1c161636360b0000,0x4050d0d051c0404,0x2f09092f042437,0xc09000c09240616,0x6163636161b1624,0x380a000a00240624,0x2431243103240338,0x3060a060a122412,0x8e5241c0c000803,0x24240606001c0c24,0x242431000a0a0006,0x30a06060a241212,0x4241c1616080803,0xd0d101b1c24040c,0x1c1c080435350410,0x2424241608081608,0x1300124033103e2,0x101010201010101,0x616010139240101,0x101240130191601,0x24160106060a0102,0x240101010c040101,0x1010c01010c0101,0x60104010d01240d,0x1901160116012f01,0xf24011616160616,0x6010a01e6120101,0x11f010116010801,0x200f011601010101,0x601010101080101,0xe7011f1816060601,0x16011c0a01020101,0x6011e0112010501,0xe80901011b160101,0x10a01011b010101,0x216161001011301,0xf01241618160101,0xa1606e901120101,0x162b010601010a01,1]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_1 : List (List Nat) := [[w96,w115,w158,w175,w181,w208,w224,w235],[w58,w115,w158,w181,w208,w224,w235],[w13,w115,w158,w181,w208,w224,w235],[w115,w158,w175,w181,w208,w224,w235,w252],[w62,w115,w158,w175,w181,w208,w224,w235],[w115,w158,w181,w188,w208,w224,w235],[w115,w158,w188,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w244],[w115,w158,w181,w208,w224,w244],[w115,w158,w166,w181,w208,w224],[w72,w115,w158,w181,w208,w224,w235,w252],[w62,w72,w115,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_1 : LevelN true n124_T 8 n124_d8_1 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 256 8 [0x1010a0201010101,0xa0101100101ea08,0x1601db0101100101,0x601240112010201,0x101080108010a01,0x108080101010101,0x12f011608080608,0x135011e01120110,0x1eb080101100801,0xc04080608181608,0xc0206020c043b02,0xc020d020c020a02,0x20c040d020c040c,0x20c0406020c040e,0x20c04ec020c0411,0xc04021602020b10,0x4162416243b0204,0x22f16162f042416,0xb020b0a02020c02,0x2f022b0a0b020402,0x2a020c0402020b02,0x20c0402040a0204,0x242a040c0402043b,0x42b042f242a2f04,0x81309db0806092f,0x806090a080b0906,0x80c090c080d0910,0x80d090d080e090d,0x80609060811090e,0x1608080b0a0a0911,0x52c16051c16161c,0x9e80908162c160a,0x805080b081ceb08,0x82b0a0b080a080b,0x2a1c0a08090a0908,0x9080a1c2b1c051c,0x9080a052a050809,0x3616080909080809,0x116011616161616,0x21902163e361636,0x50d16051c04041c,0x2f09092f04371604,0x9160c09011b1616,0x80216190a16010c,0x1619191608080802,0x108020216190616,0x808080202081601,0x80c01080a01080c,0x240812081608ed08,0x81602020a080608,0x808161608160808,0x81b1c083f080808,0x80d0810080c0408,0x808080808350804,0x1902020608020802,0x24020c040c040602,0xd020c040c040602,0x406060419061906,0xc020b022f06192f,0xc020d020a020c02,0x212020b0a020c02,0x20b022f02060204,0x20c0424020c0c02,0x20c040a020c0412,0x20c0424020c0406,0x20c040e020c0424,0x20c0411020c040d,0x20c0410020c0406,0x2f040606040c0424,0x62f0406042f2412,0x6240c0c060b060a,0x606060606120612,0xb0a0c0c0b0f060f,0xb0a06060a0a120a,0xa0c120c240a0b0a,0xa0c240c240c060c,0xa122412240a0606,0x1c18080806060a06,0x6050618051c0618,0x90f090608060606,0x90f0906080f0806,0x5080b081c100806,0x80806080a081208,0x80a080b090a090b,0x1c0a080b090a0910,0x80a1c061c051c12,0x8ef082409ee0924,0x50c080d090c090d,0x9120924080a0506,0x90d090e08120824,0x906090a080d080e,0x90609110806080a,0xa06060609060811,0x1206240624060b06,0xf06060606061206,0xa0b0a0b0a0b0f06,0xa0b0a06060a0a12,0x60a241212240a0b,0x60af124f0240a06,0x60a122412240a06,0xf060b060a06060a,0x1206240624061006,0xa10060606061006,0xa100a0b0a0b100b,0x1b100a06060a1012,0x610101010102410,0x60a101212100a06,0x24360a0606100a06,0x36040c04361c1616,0x3704050d0d051b1c,0x3609ee09362f0436,0xc09360616021b2f,0x16361b16360c0902,0x236240624063616,0x802080238380236,0x60a122412240808,0x80c02080202060a,0x602080c0808f208,0x802020806082408,0x608240812083608,0x808240802020a08,0x1b1c08080c040808,0x408350810080d08,0x10080808ef080808,0x808242408160808,0x8020802]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_2 : List (List Nat) := [[w115,w158,w181,w191,w208,w224,w235],[w49,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w214,w224,w235],[w32,w115,w158,w181,w208,w224,w235],[w85,w115,w158,w181,w208,w226,w235],[w115,w158,w181,w208,w226,w235],[w85,w115,w136,w158,w181,w208,w235],[w115,w158,w181,w208,w224,w235,w245],[w2,w115,w158,w181,w208,w224,w235],[w85,w115,w158,w181,w198,w208,w224,w235],[w85,w115,w158,w181,w208,w224,w235,w247],[w85,w96,w115,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_2 : LevelN true n124_T 8 n124_d8_2 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 512 7 [0x300803019002c03,0x3008060185c0604,0x902c240580c1804,0x585e04120580816,0x3006030b80c5e16,0x30060c0183c0603,0xc80032000c1a03,0x10006040b80c2e40,0x10060c0600c5e03,0xc08030200c0803,0x30080e018100604,0x102203060101a03,0x40060c02018060c,0x1018047980c1804,0xbc4841178104817,0xec1801178102e04,0x4180c018901800,0x3002f406830180c,0x10180107838180c,0x30080c008500c0c,0x5ea2f060042a11,0x46001000405e0c,0x900224008100203,0x45e01120040801,0x600018000216,0x1ec30000c00030,0xc5e000c00008f7,0x1006042080c1804,0x1006042080c0803,0x605e0412110080c,0x485e040c0105e18,0x341a0d068482412,0x34240d068341a0d,0x481a06068341a06,0x482412088442211,0x3c1a0d068341a12,0x341e0d068341a0d,0x44220e068181a0d,0x343a1d0e8742211,0x341a0d068341a0d,0x34180d06834180d,0x341a0d068341a0d,0x341a0d068341a0d,0x341a0d068343a0d,0x341a06068181a11,0x343a0d06834200d,0x34021108844220d,0xc1a01120340012,0x341a0d01830020c,0x500c0d06834020d,0x42a11068340c01,0x402c0d008742c0d,0x580203008480200,0x42201068041a01,0x216008580211,0x34000d0000c0003,0x3000088002200,0x34060d018340616,0x342c030b00c1a03,0x581a0d0b0341a0d,0x1148a010b0442216,0x5c0613008180c00,0x4c1c010b80c2601,0x4c260e0984c0217,0x42e16098042a17,0x11402060005c2c13,0x42c01019140c06,0x180206008180206,0xc00010b0042c01,0x8a00228000600,0x600045030000c06,0xc32030c80c2c00,0x580616018640606,0x6030160b8180c46,0x1140c160c0182c16,0x1890067c0182606,0x180c06030380c46,0xac8a2b7d019f206,0x182e0e249141c45,0x388a2b228ac8a06,0x500c060a0389048,0x180c0e7e121f648,0x1828fe073f41c0e,0x4c260a050040c14,0x4c024a098002817,0x49603098042e03,0x782611008442613,0x5826010b8582601,0x4c000125004141e,0x4060a098281401,0x58024a009280216,0x282e0a000042c01,0x2806190c80c2e00,0x5830180b1281417,0x1400018000600,0x64061600060000a,0x582c030b00c3203,0x589a16260583018,0x1302c050e0582c1c,0x242c16260589805,0x240c160b8581217,0x134380b0b018120a,0x5c0a17268143817,0x5c2c4d0b85c2e4d,0x241e160b05c1209,0x13838100b018120a,0x702e1c0b8700a1c,0x6c2e0d0e0701209,0x5c181c068241809,0x240a170285c0aff,0x241a09070140a09,0x5812090b0340a0e,0x582209030242216,0x36c26010984c1206,0x30060d00b5c2600,0x141c010680c1801,0x4c0a0d00c001a13,0x182613088041e0e,0x542213098180214,0x43e010005c2609,0xb00205008580203,0x42c01160045801,0x600018000209,0x2021f00014001f,0xc2c00048003f02,0x640619018140619,0x1446050e0241203,0x242c05048240a17,0x40c01008042c09,0x902c01008300801,0x41801008340201,0x34020b008041801,0x5f006008044801,0xbc02160094c0801,0x40601180040201,0x642c16008040201,0x414010084c0200,0x5832010b0180c0b,0x3c48010b0582c06,0x41401818480201,0x40216008580206,0x700216008180201,0x180201028042401,0x402280f00402f9,0x42e16008042e09,0x4020a008042001,0x40201058040213,0x41e0f00858021f,0x180201008042c01,0x42601000602c06,0xc2c16058041401,0x448160c0580201,0x1a080109004020f,0x1802010b8041416,0x400201008585601,0x426010082c0201,0x40c01008042001,0x40021200858022f,0x7802017d0d40201,0x402170b004021e,0x280201008042008,0x58021300004020b,0x44801090040601,0x40216008280206,0x182c01008041001,0x5830160b0602c06,0x2c06]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_3 : List (List Nat) := [[w55,w85,w115,w158,w181,w208,w224,w235],[w85,w115,w181,w208,w224,w233,w235],[w24,w85,w115,w181,w208,w224,w235],[w85,w115,w149,w158,w181,w208,w224,w235],[w12,w85,w115,w158,w181,w208,w224,w235],[w85,w115,w158,w181,w208,w224,w235,w252],[w62,w85,w115,w158,w181,w208,w224,w235],[w85,w115,w158,w181,w208,w224,w235,w255],[w42,w85,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w198,w208,w224,w235,w247],[w158,w181,w198,w208,w224,w235,w247],[w7,w158,w181,w198,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_3 : LevelN true n124_T 8 n124_d8_3 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 512 7 [0x1e00000300200,0xd008001800,0x1e06000042601,0x9000120000c0000,0x3000050000c00,0x80016,0x2e03000001803,0xac2e0000090000d,0x2e002a0100000,0xc32000c800002f,0x64000b018000000,0x280c19018640603,0x5dec510b85ca206,0x180c062a9442e55,0x182a060b8180c06,0x404a2170b9440c17,0x180c06030180c17,0x180c06030180c06,0x180c06030180c06,0xa85455030180c06,0x180c06030180c55,0x10e0a43030180c06,0x5c0c06030180d06,0x1540c06030180c06,0x180c06030a8aa2a,0x180c06030180c06,0x18000f078180000,0xc06030000c00,0xc0003000180c06,0x180c06030000c00,0x181406030000c00,0x6f70005c0600,0x180c06001540017,0x5c2e000305c0c00,0xc0c060185e0400,0x180c06030180c06,0x1580606030180c06,0xc0c030300caa03,0x180c06034200707,0x180c062b154ac55,0x2000008200006,0x13000041e00,0xc0003000000006,0xd40000080003a00,0x1e05000002b,0x2008000002e16,0x41e000b04c0001,0x2c16000580000,0x4800030000c0000,0x1400030004800,0x16000001616,0x1e000004c0200,0x10008000c00,0x1e06000042601,0x4800030000c0000,0x1400030004800,0xc0000000200018,0xa000e8000600,0x15c1400000ac2e00,0x2000000b8240000,0x6030000c0000017,0x582c0000000000b,0x7008040e0902c16,0xdc2c04028581a05,0x245e58020582cfb,0x242c130b0045e09,0x5c2c1606024020c,0x5802161b0582c16,0x5800190041e0a01,0x582c030b00c2c19,0x182c160c8642c16,0x3002080180c2c19,0x7018160405c2c1c,0x2c01008582601,0x482c160b0002c0a,0xc1416030584816,0x702c240b0201003,0x58380c02058081b,0x3f06a16020402c0d,0x7038080f0102c35,0x582c080b0202c08,0xc2c03844183216,0x10438120c0603016,0x440a0d068143818,0x442218073f41c18,0x402001080241210,0x601a09008341218,0x6024180c0602010,0x1585401030040c18,0xc3203050003000,0x582c160c0582419,0x203018030600c0a,0x5810170b0141a01,0x40216098040a0d,0x5806000b0280016,0x580c160c0580616,0x482c08040582c0a,0x342c050b0bc5e16,0x582c10028582c0d,0x2022110b0d5fc35,0x202c080b0200a05,0x3cac2a0b0582c16,0x44816090582c12,0x3c5e010e0040224,0x44801120040201,0x45e01008900224,0x642c0100804481c,0x42430160f8040224,0x5832010b0c00201,0x582c240b0582c06,0x40801008900216,0x48020107814020c,0x4020600890030a,0x44809008044816,0x41801008900201,0x58300c008041a01,0x41a01008900224,0x4a601020580d0b,0x700216860040c01,0x4481c868bc5e1b,0x18c4861308904801,0x70381b1798e1f0e,0xbe240100c445f10,0x6c3861178701e0f,0xbc361c898bc382f,0x905e2f3086c482f,0x4021b06870362f,0x740261124505e0d,0x7848018b0762a24,0x40482f0f0044801,0x900210008905e01,0x40020d00804361b,0x184382f31890d224,0x402611206c5e1c,0xbc39180e0be2e61,0x46e340100c64c61b,0x5838160e090481c,0x90382f120bc1a1c,0x58382412058360d,0x702c1c0b0702c1c,0x4705e2f120703624,0x484824178bc481c,0xbc2e060305c4812,0x700c06178bc381c,0xbc382f09070242f,0xbc482f178183806,0x485e241206c5e2f,0x90482f8e8484812,0xbc202f0f0bc0c2f,0x480c06120405e2f,0x70382f17870382f,47]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_4 : List (List Nat) := [[w55,w115,w158,w198,w208,w224,w235],[w115,w142,w158,w181,w208,w224,w235],[w115,w158,w181,w198,w208,w224,w233,w235],[w24,w115,w158,w181,w198,w208,w224,w235],[w115,w158,w181,w198,w208,w224,w235,w250],[w12,w115,w158,w181,w198,w208,w224,w235],[w115,w158,w198,w208,w224,w234,w235],[w62,w115,w158,w198,w208,w224,w235],[w38,w115,w158,w181,w198,w224,w235],[w38,w115,w158,w181,w224,w235],[w115,w158,w181,w208,w224,w235,w254],[w17,w115,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_4 : LevelN true n124_T 8 n124_d8_4 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 512 7 [0x301804060301804,0x101804120301806,0x10160c06010080c,0x10080c06010240c,0xbc1804020300806,0x6460191206c5e04,0x64481912030360c,0x434322f020903204,0x30080c060be3824,0x1086024060281804,0x123e178f0c00830,0x10180c17c80602f,0x1009210d030180c,0x6c5e0c02010080a,0x908804060105e04,0x110082f120685e04,0xc04824030005e04,0xc04830000340006,0x90060c0600c2600,0x904824120904824,0x301800120904824,0xc18000600c1a00,0x34000d12038000d,0xc24088001c24,0x4884810000444806,0x300600080904800,0xc000300000c1800,0x6000180006000,0x304803120300630,0x3048030600c1803,0x9048241248c1803,0x5c8817120904824,0x80c02030180c31,0x180206030180402,0x1060041801a1c01,0x10600a02008611e,0x100806020c004f6,0x1088406034906004,0x580824030580c06,0x3885253d8300c04,0x2001d2708c98220e,0x180c070301c1406,0x181802008900c24,0x4a0100c030040c02,0x900c240b8181129,0x180d2a030340c06,0x40c06178600c2f,0x10082403018032b,0x300806020182c06,0x300206030180016,0x181424030300200,0x605e06030900c0d,0x180606030185e06,0x102e068780c0603,0x28080a0047c0817,0xc00c04053dc0800,0x2050206034b02e04,0x381c8196a080c06,0x1c0c0e978465c11,0x606b31980d40c07,0x703802010083002,0xc06030008180206,0xbc6017180083002,0x1083040178bc5e18,0x602c180c05c2e42,0x601818020580824,0x16641d0c0605405,0x2412080c05c300a,0x301201120603008,0x901818008281218,0x18080602034300d,0xbc0c01008183018,0x60080c020602c2f,0x410240c0004816,0x90300806004000c,0x180c04120341a18,0xc30030c0603004,0x6039100e0600603,0x490100004002401b,0x60582f180605f2c,0x6030180d9103683,0x16661d0c0605405,0x2412080c0b4300a,0x181806030180c08,0x180806030180c0c,0x10080c030300806,0x1a260617830180c,0x2101804020305e06,0x100c06022108817,0xbc180c02010880c,0x30080c060bc8817,0x10080606010080c,0x3c180c02030080c,0x105e0c020300804,0x30080603010082f,0x30240c02030080c,0x18082f422045f34,0x6c5e2f02018080c,0x581804060105e04,0x30080606058080c,0x1018049a830080c,0x101e0c06010080c,0x10080c06010240c,0x90182f020300806,0x3036160b0902c24,0x902c040b1f42c7c,0xbc36160d8585e04,0x1f0180c02012460c,0x125b25021f0fa7d,0x10180c17860302f,0x10080402010180c,0x6c182f06010182f,0x1f05e043e1f40804,0x345e040c0105e7c,0x901a24068480201,0x302c0c020102416,0x101a240203c1824,0x48021217834302f,0x41804060482c01,0x48020406034020c,0x448168a8045e01,0x302c0c020104816,0x90180c008300224,0x60302f024ba4c04,0x30080406030082f,0xbc0824178104804,0x101801088101804,0x30021d178300224,0x10300406004482f,0x4d81a12068481a2f,0x341a0c060366e0d,0x741a1d068441a11,0x30180d81849cc12,0x428241109218220d,0x30340d0ec742516,0x465f2708836420c,0x34180d0ecce641d,0x4e0220c068301a0c,0x700224008903a11,0x44801028040801,0x24022f008900204,0x10081c0606c0201,0x4a00805309840a1c,0x305e09048bc0930,0x28180c008300339,0x10081b0e030081c,0x24360c178100804,0x301804060101809,0x24122f020150e04,0x30020f060380a2f,0x12740c068141801,0x541811020bc1209,0x300c04060041801,0xbc0c09060901214,0x901206178341224,0x26762f05024142f,0x30120f060905e0d,0x345e0e04834482f,0xbc2209070bc1a09,0x301211178181206,0xbc381612058480c,0x900a240b014382f,0x244809178584816,0x14382f17870482f,0x2226329440144824,0x905e1c17824122f,0xbc382f0e0bc481c,0x305e0906024482f,0x245e24028900a1b,0x5e09048bc5e09]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_5 : List (List Nat) := [[w115,w158,w181,w198,w208,w224,w235,w257],[w115,w141,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w240],[w115,w158,w181,w208,w224,w240],[w115,w158,w181,w193,w208,w224],[w51,w158,w181,w208,w224,w235,w247],[w12,w51,w115,w158,w181,w208,w224,w235],[w158,w181,w208,w216,w224,w235,w247],[w12,w115,w158,w181,w208,w216,w224,w235],[w115,w158,w181,w208,w224,w235,w256],[w115,w147,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_5 : LevelN true n124_T 8 n124_d8_5 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 512 7 [0x180e07038180e06,0x18020603072301c,0x283018221103601,0x2040c06180180c44,0x182c180c0180c1b,0x601806020580824,0x1670110c0441c05,0x2412350301c0e06,0x301201120183035,0x901806008181206,0x4f00c0d030184806,0x105e2f178105e04,0x182c0a0b0180004,0x180c16030001600,0x3c0616078580600,0x182c060b0182c06,0x3000160b0582c16,0x30000c01834000c,0x1a12070001a03,0x180c1100038480d,0x5820000885c0c00,0xc00100b4f40017,0x240001830000c,0x1000c00030180040,0xc18030b0008000,0x58060c01830060c,0x582406030902c03,0x582e060b0584812,0xbc5e1c0b0182c06,0x580c05030580a1c,0x241e09030bc2c06,0x3c12061783c5e06,0xbc5e1c080bc0c09,0x182e05090480a1c,0x242e090d8bc2e06,0x28133f1785c5f3e,0x705e1c050be7a09,0x905e2f0e0bc382f,0xbc182f120241809,0x305e0d04830120d,0x24482f090140c05,0x385e12178901212,0xbc1a2f070241a09,0x185e17048181217,0xbc220903024222f,0x181e06060301206,0x480c24060300c0f,0x180c06030182406,0x90180c1203c0c0f,0x180c17120482424,0x304817a085e8017,0x901806060901812,0x480c0612030480c,0x5c0c17090902424,0x300c0f0303c0c06,0x6c1e0607890180f,0x400c12030401e06,0x301824030180c06,0x4820100d85c2024,0x403c06030782012,0x30240c08030480c,0x402010060181824,0x18201e030182010,0xbc2c2f0b0bc2406,0x745e1d0b0bc360f,0x782c2f0b0785e16,0x3c5e2f078bc202f,0xbc381b078583610,0x5c481209090382f,0x70381b1785c0c06,0x702e1c0e50c5f42,0xbc382f0e0bc382f,0x705e24178bc482f,0x18482f068705e0d,0xbc38120e0bc2406,0x510241c0e03c4812,0x5c0c2f0e018382f,0x183945030703859,0x5182c08060100006,0x181804044f42c00,0x102c2f178182c16,0x10480d068902c04,0xc0640200100c06,0x143018000201000,0x285817050143a1d,0x2058099f0245808,0x7058030c060061b,0x1005e21108b03942,0x142c190c8585e40,0x7402010e814b45a,0x143a1612a351825,0x2300201a405a8e05,0x74021602858b405,0x942c190b03c2c01,0x582c5a02814b416,0x143a1d2d0580201,0x14b405029680a5a,0x4020f07014b405,0x94021e128740a0e,0x1402100e8583a01,0x3c1e1d00840021d,0x142c10008380201,0x51a250e8580a8d,0x18241202d251a01,0x642c160b0180201,0x1c0d068382c19,0x4000d008204818,0x180c1112060100d,0x1430050c0603011,0x600b47028600a05,0x591e2a040001000,0xb00618018583a18,0x20302c0c028301d,0x42401090201209,0x34020500858021c,0x42c01088042201,0x34380d080040209,0x440a0d06814380d,0x5812090b0442211,0x341a0106806940d,0x3438050e034380a,0x703809048701a1c,0x30380d00830020d,0x241205068141a05,0x242cd9068340a05,0x42a0d088342c09,0x501a06068340206,0x292006000343a09,0x2400c00058000c06,0xc0c24018000c06,0x180c06090181a06,0x18001d0303c0c06,0x30000c018340006,0x1a0d070001a03,0x5c0c1100039200d,0x442e11030002806,0x52c00170b8400015,0x60001800201d,0x180090068001a0d,0x12000088180006,0x18060d01834061d,0x443a032080c2203,0x343a0d0e8340c06,0x183006030440c11,0x340a1c030603818,0x180c06030180a06,0x180c10030241206,0x702010030241e09,0x141a0d02870c217,0x243a10088180c11,0x28121d0e8429809,0x701a1c050769609,0x3438110e0183805,0x241a1c0e0341209,0x180a0c0e034120c,0x241a090e8141a05,0x243a0e028741a05,0x3643a0d02838120d,0x440c06048181211,0x180c11048181211,0x180c09]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_6 : List (List Nat) := [[w33,w158,w181,w208,w224,w235,w247],[w12,w33,w115,w158,w181,w208,w224,w235],[w33,w42,w115,w158,w181,w224,w235],[w115,w158,w181,w208,w224,w227,w235,w252],[w62,w115,w158,w181,w208,w224,w227,w235],[w115,w158,w181,w186,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w236],[w22,w115,w158,w181,w208,w224,w235,w252],[w22,w62,w115,w158,w181,w208,w224,w235],[w86,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w202,w208,w224,w235,w247],[w55,w115,w158,w181,w208,w224,w235,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_6 : LevelN true n124_T 8 n124_d8_6 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 512 7 [0x184b4060e8183a06,0x183a1d2d1683a06,0x180c1e030180c1d,0x402010030140a10,0x14b4610b9682010,0x940c0612814b45a,0x538214d028143a10,0x168b40f0285c0a05,0x1684a06031680a1d,0x14b4102d0140a5a,0x14b40503014c205,0x74b405029680a1d,0x140a0f078380b4f,0x140c05128740a0e,0x180a052c8940c06,0x180c00030180b50,0x22961d005443a08,0x400c2c160180c06,0x741c0d41a0c1a10,0x44480e160341a0d,0x140a1d480440c06,0x750603000201000,0x283a17050603003,0x203a09a60243a08,0x1458050c0600a1b,0x2402021108740b4d,0x583a1d0e8b0201d,0x581a276c8341a0d,0x9c1a27080344e0d,0x344e16138342c0d,0x341a160889c4e27,0x582c0d0b0344e1d,0x581a1606858240d,0x582c0d0b0342c0d,0x581a16138581a16,0x582c270b09c3a0d,0x584e16138582c16,0x482d4f0e8482c16,0x442c0d068582416,0x583a1d0b0444e27,0x582c16068584e16,0x102c160889c2c16,0x580216020100816,0x642c360b0587c01,0x70081c0b0642c19,0xd46a35038d40e04,0x382216068142c05,0x1c22070b0584816,0x5c2c1617824122f,0x418090b0301201,0x402350381c0c16,0x586a3f1a8286a16,0x1c0e35070d42235,0x18021c060d41035,0x1c2e350e0300208,0x106a040b0582c07,0xd4103f0c8580804,0xd40e040e0103808,0xd41a351a8406a07,0x640c080e0701035,0x3008040301c3206,0x30080c020180e07,0x101c060c8181a07,0xbc0c19178100e07,0x1c0e0c020104807,0x280e0c020300824,0x1c0e0407048240e,0x30082f1585c5e04,0x102407060100e0c,0x1c0806020300804,0x380e0c0201c0824,0x1018040681c1804,0x30080602030080d,0x104807060102007,0x485e040381c080c,0x180e04038105e0e,0x700c180e0600c18,0xd43c06028183005,0x2412061a8780c35,0x241e09030d46a06,0x7056170e0406a06,0xd46a1e028482405,0xd45609048ac6a1e,0xd45609050245635,0xd438050e048380a,0x901209120703c1c,0x34120c04834381c,0x141c051a814181c,0x380a12028242409,0xd41a05070241a09,0x500c3504818126f,0x441206049bc2235,0x180c090a0500c35,0x707c361b0900804,0x141a0d028700804,0x1c5e09048bc2c16,0x240e0c048900c16,0x582c040d858480c,0xf86e24030900c04,0x1c7038050f8146f,0x441c351a8d40e35,0x5c2c110b058220e,0x1c0e060b01c2207,0x1ea41c1a8301007,0x10080c040d40c1c,0x106a1c1f8201035,0x346a1b0e0d4080c,0x7038081a8d42035,0x286a061a8906a08,0xd42235120d47e35,0x1c0e350381c6a0e,0x9008161a8104824,0xd40e35038786a3f,0x1408030006a35,0xc0600018100b,0x34060c00030060d,0x201a00068201c00,0x18000604044000e,0x1408080002208,0x20100600040100b,0x1806060c00c0006,0x180c06030400c18,0x1e080303c3008,0x2000080000c0003,0x1006000181000,0x480610040001010,0xc3c030300c2003,0x480c06080200618,0x600c08040402008,0x40c01030bc5e08,0x6410190c8802e19,0x70321c0f8201008,0xc3e1f0b87c381c,0x2832020180aa619,0xc08030c8643219,0x183c05090640a04,0x64121b0b0643206,0xaaa190185aa809,0x6405560080c1801,0x34541912231180c,0x102e17ab8641a19,0xac3217020641419,0x700c0100818324d,0x14321202864321c,0x2432160f0180c19,0x64001b0b0641358,0x300200ac804040c,0xbe1a2f0cd683202,0xbc3219499843219,0x7c321c178bc5e19,0x64015d0dd72b61c,0x64161901000055e,0x64c21b0c8642e1b,0x1006040d8640619,0xa832240d9841819,0x6c475f0c834320d,0x652a040c9503204,0x64482b]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_7 : List (List Nat) := [[w115,w158,w181,w208,w220,w224,w235,w247],[w36,w115,w158,w181,w208,w224,w235,w247],[w115,w158,w181,w208,w224,w233,w235,w247],[w24,w115,w158,w181,w208,w224,w235,w247],[w115,w149,w158,w181,w208,w224,w247],[w115,w158,w181,w208,w224,w235,w247,w250],[w12,w115,w158,w181,w208,w224,w235,w247],[w12,w115,w158,w181,w208,w224,w247],[w115,w153,w158,w181,w208,w224,w235,w247],[w115,w153,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w247,w251],[w2,w115,w158,w181,w208,w224,w235,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_7 : LevelN true n124_T 8 n124_d8_7 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 512 7 [0x1802062d1682461,0x202408090944a01,0x140a120287c1008,0x83e020f87c3a05,0x8b45a0c870321c,0x168b412091840461,0x481a0e0683c1e0e,0x582412030183c0d,0x482d6004848121b,0x4240d0080ac561,0x443a17068480563,0xac460e088382217,0x140c01008182412,0x48241c0c8643805,0x482c5a0f0180c12,0x48001609024b409,0x34020015004240d,0x168b412308a91812,0x402012080484a25,0x2303a050f8480a10,0xcb45a050001400,0x168b412079840661,0x481a0e0683c1e0e,0x38228d08874460d,0x18241215d901c11,0x180c064601a1c06,0x41e06030180c28,0x181006b28180206,0x183f5b0f8201008,0x7c3e1f0307c0c06,0x7c141f0107ecf66,0x1836060e00a0368,0x8c864b4818321c,0x180a17035a80528,0x232d606090140c0f,0x441c11072301c8c,0x180c060301adb6c,0x180c070301c1417,0x5b812060486c2c06,0x180202b85bc0c16,0x180c06015c40206,0x180372008180c06,0x18321c0f0181e06,0x180c05030480a1c,0x181206048182c06,0x280206030180016,0x181417030180200,0x180c064681a1e06,0x5c6a351a8186a06,0x5c2e060f8180d5c,0x282e0a005d2e617,0xcca650540aea00,0x2341c8d46dd80730,0x1af17708838220e,0x1c0c070505c0c06,0x580c16030180c06,0x583e16110580c16,0x402c1b0b06c2c16,0x783c160e8743a16,0x4020160f0584416,0x582c240b354361b,0x482c12080584816,0x780c16030782c10,0x58361f0b05c2e16,0x5c3e1e080743a10,0x283e160505af21f,0x583616080583a16,0x7420160b0582c1e,0x742c16bd0403a10,0x5f446160b5f03d7b,0x60302002814381c,0x240c09040241209,0x7efc0900824020f,0x243e09048243e17,0x58140901024137f,0x701209010243809,0x2438090486c121c,0x245409028141380,0x241205c08240a09,0x2414090505c1205,0x24121e158242e09,0x25aa09048241206,0x24120a048041e09,0x41209098240206,0x58120f030240382,0x240a090e0243809,0x24121e048181205,0x1401048181200,0x70380b048242601,0x2412180c0780a05,0x5cecc090406c1218,0x121f0486c121b,0x2c1208000270609,0x2412030e024121c,0x240a05048240a1c,0x5f080902824122a,0x24ae090506c1209,0x241209158245a09,0x1b0c1804e143006,0x2438240486c361b,0x48121202824481c,0x5c0c090308c1205,0x2c1209050240c09,0x70301f0c0b0160f,0x600a1ca10b22018,0x612e2c02d345947,0x70361b0c25c302c,0x15181f02872ba1f,0x61c3f740bd9c3e17,0x624141f048281388,0x70461c02870cc1c,0x8c0a1c048243817,0x141209c50142e05,0x634460904e302f8b,0x4440201008180206,0xc4449d4ed3a9143,0x700201188c46222,0x142412028703219,0x6c2d790f0180c1e,0x7c3e16030244409,0x270e09bc864320a,0x4c0200c70043f88,0x640078f0199cce1f,0x8b2b94c988b2591,0x6642e2311e632f96,0x8b399b1185c479a,0x183e1bce8180022,0x3ee70f8002000,0x884403114240613,0x882e220b8884422,0x2613000c444d6,0x34060c00030060d,0x881a0006e781c00,0x18000611844000e,0x1edf080002217,0x2a603000403e06,0x3e000f800075e,0x2fe1f0007c001f,0xc44033380c3f83,0xc406310185c0623,0x8b3e220b8884622,0x7002310b88c2e31,0x41201008800a01,0x7efc01008040201,0x71c010f8242c17,0x2438010f8280202,0x6c021c0e0040202,0x1413a0008700201,0x40a01008a80205,0x140201078040ba1,0x28020a0b0274401,0x43c2b0085c0201,0x274601030040228,0x4c0201740041201,0x7002d600e080201,0x74805008043801,0x6940c010083c0a01,0x5c1201140780201,0x14021c008280201,0x40201048040299,0x400090b5d6d001,0x2439a60087c0213,0x140a090e0040203,0x6a00205008074e01,0x403a90085c2c09,0x104ea80223]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_8 : List (List Nat) := [[w83,w115,w158,w181,w208,w224,w235,w247],[w115,w158,w181,w208,w224,w234,w235,w247],[w115,w158,w181,w208,w224,w235,w247,w254],[w65,w115,w158,w181,w208,w224,w235,w247],[w65,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w247,w255],[w115,w158,w181,w208,w224,w247,w255],[w42,w115,w158,w181,w208,w224,w247],[w115,w158,w181,w206,w224,w235,w247],[w115,w158,w181,w208,w224,w235,w247,w256],[w43,w115,w158,w181,w208,w224,w235,w247],[w43,w115,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_8 : LevelN true n124_T 8 n124_d8_8 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 512 7 [0x700201030040206,0x142412028703219,0x243e160f0180c1f,0x3583e1b0b07c120f,0x5d18178900402d7,0x201032040c84020,0x243e090f8643208,0x43e0a008083f89,0x6b005ab011a0d1a6,0xc9182a460c9188c,0x5c14170bebb5a8c,0x13456230b8282e0a,0x640c2f898bc0c32,0x41e06030180c06,0x185e06d78180206,0x7c0c06118bc5e2f,0x7014190c88c461b,0x6432060c8183806,0x3c0c050201c0807,0x6d1bb0030480a06,0x641a0e06838320e,0x6408060307039b1,0x180c06038100e4b,0x5b6409030243616,0x1818010212c3206,0x180c0c030109601,0x402a5028045e01,0x40201008040209,0x6ac0201c78242c1b,0x7038050f80403b3,0x6c021c04824c209,0x24021c060040801,0x140201308040a05,0x4020f008176801,0x4081604ed40205,0x7b7001db80403b6,0x6e40206008045001,0x40224008240209,0x45e01078585e0d,0x438190e0643810,0x70321c0c8700a01,0x241e090e0703806,0x41a1c0e090381c,0x29cc216008be282f,0xbc5e2f0e0bc2c16,0x7039900e058321c,0x70c2090e02439ac,0x7036010e0300204,0x184381c308704816,0x6ec38040b073741c,0x7039bd0e6f0081c,0x7018040d8701804,0x30080a0e0300806,0x30080c060137c1c,0x101c1c060101a1c,0x44080c02018080c,0x101e0f060bc1804,0x902c24068305e0c,0x6c3804060103816,0x902c040b0902c24,0x6c382f0e0705e04,0x184c2240e0300804,0x705e04bb5a80824,0x10081c020705e1c,0x30080c178100804,0x9152040206c182f,0x70082f0e0705e04,0x940a050e0705e04,0x242009080242025,0x42009030242010,0x241210080240209,0x2420aa048273e10,0x703809048702009,0x7012090e0701209,0x142409028241205,0x341205048242009,0x442009048941205,0x6fc120e048242209,0x241209030241210,0x341201080241209,0x481c09008181209,0x48c2180e0602418,0x168b45a2d0143812,0x944a120c0944a05,0x242006080402010,0x185181c080400c09,0x2304a052d1680a1c,0x41180904e444a8d,0x16838100902413c0,0x704a1c468700a1c,0x2412240e0701209,0x14b4052d0143812,0x480a0e048241e0e,0x24128d128482405,0x94120604897828d,0x24120f0803c1206,0x140c5a0b0381206,0x14241603014b416,0x580a120b7080a16,0x142c12090144805,0x902405028182c06,0x6c2c160b0482c12,0x1682c12028582416,0x944a05a7968245a,0x402016128582416,0x168b4050b06d1816,0x17242546a304a05,0x580a162d0151805,0x580a050b0942c1b,0x14245a029681e05,0x141c050283c1e0e,0x70d1a0502a344a12,0x184021c008900224,0x901e01028041e16,0x448010f090020f,0x44809080902c1e,0x64321c080400210,0x2303c050783c0a1c,0x6281209bd0583c8d,0x69c022a00e532616,0x3c380f0c870548c,0x9038190e0643805,0x4481c0e0901209,0x780a610e0900261,0x14120f048143c05,0x242cd96c03c0a0f,0x2343c1e46858128d,0x391a1e00838022e,0x700224120278bc4,0x41201008940a01,0x582001008040201,0x78c8c008072a09,0x4021c048703e01,0x14121c00804381c,0x3402050083c0205,0x4221604b600205,0x7b8e01468040211,0x7200206008045001,0x40224008240209,0x40a010e8180a0e,0x700a12028480a10,0x142401008703205,0x141212028140a06,0x1841c05028140c09,0x14241d028040a12,0x140a1212894021d,0x142412028142005,0x71180502e580a1d,0x141a052d0143819,0x14240509014c205,0x480a05048481205,0x141a010283c0a05,0x440a110e8141e01,0x140bc902a340a05,0x141a0d090140c0d,0x341a0a028341a06,0x341805068379405,0x341a0d028340a0c,0x440a06068180a0d,0x140c050e8141a05,0x341a1209048240e,0x341a0d090141a0d,0x442211088480a0d,0x341a0d080140a10,0x341a0d0683c0a0d,0x402211088441e05,0x341a0d028400a05,0x341a0d068141a0d,0x440a0d028141a0d,0x141a0d088141a0d,0x340a1d028340a1d,0x88140a11]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_9 : List (List Nat) := [[w43,w115,w158,w181,w224,w235,w247],[w43,w115,w158,w181,w224,w235],[w115,w158,w181,w208,w224,w235,w247,w257],[w115,w158,w181,w208,w224,w247,w257],[w27,w115,w158,w181,w208,w224,w247],[w115,w158,w181,w208,w222,w235,w247],[w115,w158,w181,w208,w224,w235,w247,w258],[w28,w115,w158,w181,w208,w224,w235,w247],[w28,w115,w158,w181,w208,w235,w247],[w28,w115,w158,w181,w208,w235],[w115,w152,w158,w181,w208,w224,w235],[w115,w158,w181,w183,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_9 : LevelN true n124_T 8 n124_d8_9 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 512 7 [0x480a1d008043a12,0x7032050e0142405,0x242405028480a12,0x3c1e0f028142409,0x45c021c008480212,0x48029c090068816,0x48121d090593801,0x64381d0e8043a01,0x593977b62703819,0x6632e16c5824137b,0x735dadd40074201,0x2412610e0643819,0x76801068703861,0x2796090b6e8380d,0x79dcd08a739816,0x74fa5d1e804403cf,0x481a12068482409,0x341a0dea837a80d,0x741a11068441a0d,0x360812748483a0d,0x4424af08834250b,0x57eae0d0e849b012,0x6043a11bc5b4220d,0x34220dd88343b84,0x7423d6088741a6a,0x180c0602814381c,0x246a1e048181209,0x240209008781206,0x24461e048243c1e,0x703e09048781409,0x701209038701209,0x2412050e024121c,0x141209070240a05,0x24120f04817ac09,0x1812090375c1205,0x24121e048180c09,0x2412090b0181207,0x24021e048241209,0x441201030241206,0x4600c1c030180c06,0x191a06028700c06,0x180c06030180a06,0x180c060f0180c06,0x5c3806030181209,0x180a230b8143823,0x5c1209118180c06,0x700c06048244606,0x1838060e014388d,0x24481c0e024121c,0x180a06028700c09,0x179605048251a05,0x182405048181206,0x181209140180dd8,0x3c1206030180c06,0x181206048241e06,0x182c16030580c16,0x182c06030581e06,0x902c160b0182c23,0x180c060b0480c16,0x580c17030580c06,0x182c1b0b0582c06,0x580c060e8580c16,0x580c060b0180c06,0x6c2e16080182c06,0x180cad0e8755a16,0x582e160b08c0c06,0x182c060b2b42c1d,0x180c060b0582c16,0x7303a160b2355a06,0x182c160a8a00c06,0x7002a800aa00c06,0x40a012c85a3201,0x43c1e00965508d,0x243ca80b07802a8,0x703c1e0087802a8,0x151a17028703219,0x583c280b8a02e1e,0x66b3216c6024137c,0x701417d48041401,0x6438190e0143819,0x70386b04824d61c,0x6ec384b00ed8024b,0x23412050f0143c05,0xb91a1e02a340a09,0x73422050f0042201,0xa02c09140242dce,0x2a150090a3685028,0x40206028043801,0x40201008040209,0x5c0201118242c1e,0x1c121c0f8040223,0x7002010e0700201,0x4020e008140a09,0x41e0102f3c0205,0x182c09ec8040a01,0x180c01038045001,0x5c020900825b401,0x6c0206030440201,0x183e060f0180c01,0x480a1c030643823,0x182c06008040a06,0x780c16030240c09,0x180c064681a3411,0x185006008180228,0x1846351a8d40c35,0x8c2e231188c4606,0x1b0d8190e0183817,0x140c05de01f6e07,0x2341c8d072351a28,0x240c16e8f411a0e,0xa00c060b0181206,0xa00206030040e28,0x1803da008180c06,0x6438230308c0c28,0x580a06ed8143806,0xa05016030241206,0x700206008182a28,0x40a01a285a3601,0x1bc0c1600d400d49,0x1bcde01378040c09,0x59046050e064321c,0x5b1a0904df42c05,0x8f540115807399b,0x1b038050e064382b,0x4de1c0e1b01209,0x240bbd0e1bc03b8,0x7101c05e181413c1,0x7240a0e00f1c03c5,0x180c0603027a7d2,0x1828060a0180c14,0x380c14030500c14,0x1828060a0181c06,0x1bc0d0c030ac0c2b,0x19b406070196206,0xac1c6f158acde6f,0x38de2b159bc1c2b,0x1bcde6f37838de6c,0x580c003783b7e0e,0x18000b000182c0a,0x582c03000180c16,0x580c16030580c03,0x582c0f0b0582c06,0xc1a0003018000f,0x38000d01830000c,0x1c24068001a12,0x442e06000180c11,0x5826000b8582000,0x4800030000c0010,0x180006030009a00,0x5bb8000b934004d,0xc0c031200c2403,0x184816018580617,0x582c24090582406,0x580c16030582e06,0x701804060100c1c,0x30080c020183824,0x102c060b0181a1c,0xbc381c178100c16,0x70180406010481c,0x30080c020903824,0x10481209090141c,0xbc381c178100c06,0x3008240e0301804,0x10480406010241c,0x905e0c02018080c,0x701804120bc1804,0x30080d0e030080e,0x100c04060102204,0x905e0c020345e0c,0xbc0806030101804,0xbc081c020bc381c]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_10 : List (List Nat) := [[w115,w158,w183,w208,w224,w235],[w7,w55,w115,w158,w181,w208,w224,w235],[w7,w12,w115,w158,w181,w208,w224,w235],[w102,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w215,w224,w235],[w96,w115,w158,w181,w208,w224,w233,w235],[w24,w96,w115,w158,w181,w208,w224,w235],[w12,w96,w115,w158,w181,w208,w224],[w96,w115,w158,w181,w208,w224,w255],[w96,w115,w158,w181,w208,w224,w257],[w90,w115,w158,w181,w208,w224,w235],[w18,w115,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_10 : LevelN true n124_T 8 n124_d8_10 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 512 7 [0x301806078181e06,0x180c12030480c24,0x901e06078180c06,0x90241212090180c,0x7742e1b0b8180c17,0x30480c090304817,0x901824060901806,0x484812120480c06,0x3000090305c0c17,0x580c0204f780416,0x80400178bc1800,0x90080c020900600,0x10480d068903603,0x580c190c8104817,0x149a4d0e0700c16,0x780c060f0142412,0x4705e240b0241216,0xbc2e2412090482f,0x709a4d0e0bc3219,0x902e24198cc6834,0x2c120903000121b,0x242600048181209,0x24120b040240008,0x27ba1c04827b800,0x1412050486c0609,0x3541209050242e09,0x181209ef8581209,0x70121c048581206,0x240c09028240a09,0x140a1c0e024121e,0x84121804824301e,0x180009268241221,0xc0809801b608,0x1803068002010,0x34100e00034060c,0x202200070201a00,0x180011040180006,0x2008058001408,0x6c061300021d408,0x78201d0e840062c,0x20581b040785817,0x1000018000600,0x23c200f00200008,0xc2008000202000,0x78061b01840061d,0x403a100400c3603,0x78100808040101d,0x34241209048101e,0x341a0d068341a0d,0x341a0d03034200d,0x442211088401a06,0x342010080402010,0x341a0d068341a0d,0x341a0d06834200d,0x402011088442210,0x341a0d068342010,0x341a0c068341a0d,0x341a0d06834180d,0x341a0d068341a0d,0x341a10068341a0d,0x340c0d088341a0d,0x341a10068341a06,0x442211030341c0d,0x280408040181011,0x216602f00201002,0x20100e040441002,0x41435040200c07,0x80206010202008,0x201008f10201006,0x41001030d40c06,0x216608040181008,0x201008040201035,0x2036080b78c1008,0xd56608f20205e08,0x481008080202085,0xd41035040783a08,0x201008080201008,0xd46a060080011e5,0x400235030d4000a,0xd43c35030040235,0x406a121a8585e2f,0xd46a06040d41008,0xd400061a8200c35,0xfc2001a8d4140a,0x386a111a80c6ab5,0x186a351a81c0e35,0x2d42e35030d46a06,0x5c6a351a8201035,0xd46a1e5a8d7cc35,0x200c180b85c1035,0x602010040181018,0x202024040601024,0x181018040483012,0x21aa1b0c0200c18,0x6c1008050201408,0x202008080203608,0x60100816078101e,0x7430100c0b0302c,0x203618160603c10,0x78101d04040101b,0x742008f305fc608,0x403c1b0d878201d,0x40241008074201d,0xf020101e0402010,0x2d81c101e0f01c10,0x482010082d82010,0xf024181e0602418,0x4830b6080f07810,0x400c3c1e01820b6,0xf078101e06d6e3c,0x4020b60f0796c10,0xf0783c08048783c,0x4078b61e078783c,0x2d878b61e048783c,0x1878b608040783c,0xd40c1e030196c3c,0x786a1e1a8786a1e,0xd40c355c0d42035,0x180c1e1a8186a35,0x180c06030180c06,0xd46a06030180c06,0x180c351a8180c06,0x743ab80b86c2e1b,0x780c061a8d40cb8,0x743ab8030186a35,0x900c061a8d40cb8,0xd46a06030186a35,0x186a061a8180c06,0x40c061af9c0c12,0x4140305804180c,0x30060d00818060d,0x5c1c010300c1801,0x44020e12034020d,0x4220a030040c17,0x402d560085c2c10,0xc020a050280203,0x44801060581801,0x580224008280224,0xc060b018042c01,0xc14030500c060b,0x60060a0b80c160a,0xc18030600c2c03,0x58061601830060c,0x603016050902e0a,0x1812160c0602c16,0x240c08ab027d008,0x40060d04828060b,0xc18090600c1a09,0x34120d04038120d,0x240c08088241c08,0xc180c048441006,0xc5e2f0180c1008,0x5c300a0285c3005,0x6c1009aa0241018,0xc10030180c0603,0x205603058200608,0xc1408048281203,0xbc062f018bc062f,0x141808048301203,0x201209040280a2a,0x3608048ac1208]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_11 : List (List Nat) := [[w55,w115,w125,w158,w181,w208,w224,w235],[w115,w125,w158,w181,w208,w224,w235],[w55,w107,w115,w158,w181,w208,w224,w235],[w55,w115,w158,w181,w208,w224,w235,w241],[w115,w158,w181,w208,w224,w235,w241],[w1,w115,w158,w181,w208,w224,w235],[w55,w115,w181,w208,w224,w233,w235],[w24,w55,w115,w181,w208,w224,w235],[w12,w55,w115,w158,w181,w208,w224,w235],[w55,w62,w115,w158,w208,w224,w235],[w92,w115,w158,w181,w208,w224,w235],[w19,w115,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_11 : LevelN true n124_T 8 n124_d8_11 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 512 7 [0x81801000301800,0x80402010180402,0x30040c01030040c,0x2060082c02,0x8040c010300000,0x80403000080400,0x8481b01808040c,0xbc049501010040d,0x804020100bd202,0x8180201033d402,0x5c02406030020c,0x5818010104c0202,0x90022400890020c,0x42c010b0044801,0x40c02050043602,0x30040c00818040d,0xec1a01070901a01,0x1802110b838020d,0x42016088040cba,0x8041000fac2d59,0x5c04bb010900402,0x82c02f685fd802,0xec043b060080418,0xec040c01030040c,0x917424f70580416,0x602c160c0602c17,0x30003b010082c18,0x8040c06000040c,0x30040c010300402,0x81802060081802,0xc0002010000000,0x6c0602010300402,0x832020c8081a02,0x2f010640404,0x8040201030040c,0x8040c1a0080402,0x85e0217830040c,0xbc042f010080402,0xbc0002178085e02,0x8040206024000c,0x85e2f0c8085e10,0x80402010085e02,0x800020000001ef,0x8040217808042f,0xc041b0100c182f,0xbc0402178300402,0x3840000178080404,0x85e2f010600402,0xf430bf02af83005,0x6c5e09ac0245e18,0xbc0c09ac8240c2f,0x80a020100805f0,0x7c87bf1010f404c0,0xbe6090486c5e02,0x81a09050243602,0xbc36025f0bc0410,0x243602178085e02,0x34041b060bc120c,0x30040d04830121b,0xbd7e051e81417f4,0x34120e178bc1209,0x24122f068bc1c09,0x441206048445e2f,0x30000c060240c2f,0xc0c06003ea0c,0x30000c0600c360c,0x1c05060001a05,0x44080c00018080c,0x6c190006c1809,0x20c3205018100803,0x245e041f0640805,0x600018005e09,0x3ec36000140036,0xc5e000480009f7,0x1006040d80c1804,0x1012090d80c0803,0x245e04028f8080c,0x105e09048105e09,0x2804027b013d802,0x44080202008080a,0x2c9602088080802,0x805f6027c40404,0xa8687b010123c04,0x2540e072a0112834,0x56c6834010086804,0xa8042a020096634,0x280802020280404,0x3404020d82c1a02,0x1004043d8081602,0xa808074a81c09f8,0x2501694010081694,0x101695038a9282a,0x816020581c0807,0x34001b0d8280000,0x68001a0002200,0x34140300028060d,0x2c16074a0012800,0x7b7d400050001400,0x140a018d1ee00,0x25408110025000c5,0x7cbde00089500800,0x123e0401ad7ee00,0x112834628d10403,0x2d4695c1a0100e07,0xc08c501b140803,0x208060a0200c080a,0x1c0e04fc8100604,0x1c08b54a3152804,0xc000000e04,0x30000006800001b,0x120003200,0x6c0600000300600,0x12a00120001a00,0xb00018000080004,0x3a00018000000,0xa000b40005,0x480360800003e609,0xc00000006eba03,0x2c1600,0x20060a0180c542f,0x30080b060300808,0x3009ee060101808,0x1018040d830180c,0xbc100402010080c,0x20180806010360c,0x20100c06023f40c,0x20180806020140c,0x30100c06020340c,0x6c1808050101004,0x17c32600c82010e2,0x6410041f8640860,0x10105f04180101b,0x201008fc8fff008,0x2008602f8101008,0x2008b404020c060,0x28140b008341a01,0x581a01030481c01,0x38020d0b030020c,0x40c12068041a0d,0x442206008182411,0x5ac601090582001,0x4140a050042410,0x340212008580216,0x42401088041a0d,0x643216008580216,0x28220a068342416,0x582c180c058220a,0x442c190b0342c0d,0x441a110b0582c16,0x602c160c0342c0d,0x243a08030242c11,0x28100b048181163,0x201a09080201c09,0x38120d04030120c,0x241c08068241a08,0x441006048181011,0x601008090341a09,0x341a050e048301c,0x241011090602205,0x2c101c0e8201360,0x202208068200a08,0x20120a04820100a,0xac38050e034380a,0x14100904820221c,0x241a09040340a0d,0x1009048201a08]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_12 : List (List Nat) := [[w0,w115,w158,w181,w208,w224,w235],[w94,w115,w158,w181,w208,w224,w235],[w12,w115,w181,w208,w224,w233,w235],[w61,w115,w158,w181,w208,w224,w235],[w61,w115,w158,w208,w224,w235],[w115,w158,w181,w208,w224,w233,w235,w252],[w62,w115,w158,w181,w208,w224,w233,w235],[w40,w115,w158,w181,w224,w235],[w20,w115,w158,w181,w208,w224,w235],[w115,w121,w158,w181,w208,w224,w235],[w115,w158,w181,w187,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_12 : LevelN true n124_T 8 n124_d8_12 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 1024 6 [0x34000480d01800,0x10034000180d,0xc0c0000c00c0d,0x34000340d0140d,0x440d018000180d,0x48180001d03409,0x14030340d00c00,0x4411044050340d,0x40090480904011,0x30000300012,0x11000050000d,0xc100000900011,0xc0d00c0500c0d,0x141c0240900c0d,0x24090140d0140d,0x4110240904405,0x180602c0101806,0x34010180604401,0x18160300103016,0x34010180603801,0x18060180101806,0x18060180105006,0x4060581000406,0x28010180605971,0x58010580101806,0x18010180101801,0x18060180600406,0x18165940105801,0x38160641905801,0x18060180e02c0a,0x58160601805806,0x58060580e05819,0x18160581605806,0x38180580601806,0x84160180605816,0x2cc08405fc7ec08,0x1e8087d9fe7f408,0x2011028080a808,0x2c1e0201102035,0x85240840a02808,0x847a0842a084b3,0x84210b4350d457,0x59d660202102008,0xa82a1e9e302021,0x2c0a0d4350287a,0x200b02c080200b,0xb4351e8082ccb3,0x200b1e82a1e835,0x1e81e0200b1e808,0xd40802c2d0d408,0x20080400802035,0x7fc020300404008,0x30020180203004,0x34020300202802,0x80c0100c03002,0x100e0080c0100d,0x80c010060080c,0x12000080c0100d,0x802018100080c,0x100c0100600819,0x18190187b0080c,0xbc0401c070100e,0x80b0082f01819,0x380a0080c0080c,0x1c020100202c02,0x80202c020bc02,0x102a0080c0100e,0x80c0100a0080c,0x107b0080c01006,0x100c0107b0080c,0x382a0bc0401c07,0x3007010070102f,0x300a0300603201,0x300e0302a0300b,0x32020300a03006,0x180b0180a01a03,0x18060180e0182a,0x39e40196901806,0x18060280e02c0a,0x380a02c0a02c0a,0x382a0380e01806,0xd806028060282a,0xd8160903716105,0x10b30192801816,0x10040d8040d804,0x10020d8b30d804,0x310027d8040d80a,0x700406c36070c4,0x8080080c0d804,0x14c40dc0802008,0xd80d0140d32436,0xdc110381103a04,0xbc070440704436,0x6c160d82f02409,0x30090d80c02402,0x20020080605802,0x8080200602205,0x2206020080080a,0x200e0201102036,0x30080203502007,0x30020200600808,0x200200a0702008,0x9035078b349506,0x20080201602008,0x2008010087e004,0x201c0200802008,0x3008010080201b,0x214350200202002,0x34080201002010,0x20080203507408,0x180d0380602008,0x340d0380d0380d,0x44060180d0340d,0x28060380d0380d,0x34064a80602c06,0x5ac060180601806,0x340b0280d07406,0x281d0440601811,0x44060180d0280b,0x18110740d8100d,0x820080180901811,0x2c09018085c409,0x40080440902808,0x30090300803409,0x34080380903408,0x44090380803409,0x44080180901808,0x20080180601809,0x141c0181807018,0xd4350180501818,0x20095b80902006,0x140802c08071e5,0xd4080280802c08,0x20090280902008,0x70050702a0700a,0x24090200a07035,0x200e0143501408,0x18090200802409,0x18060040602009,0x28010180101806,0x4060592b00416,0x4060040600406,0x4160040601806,0x18060040605972,0x44010180602801,0x30160300101816,0x34010180603401,0x18060380101806,0x18010180601801,0x18160280101816,0x58190641604001,0x18060380a0280e,0x58180601601806,0x18160381606416,0x58160581601816,0x60160180601806,0x5806018160580e,0x100300c0606403,0x30040180300c04,0x640605c0303004,0x100701c0403806,0x28030bc060642f,0x280300c0c00c03,0x34030300303003,0x1c030380302803,0xbc030280301003,0xc0400c0c03003,0x18030300400c04,0xc0400c0400c04,0x100d00c0c0100e,0xc0c0100d00c0c,0x101000c0c01006,0x100c0120900c0c,0x38cb0bc0401c07,0x1807010070102f,0x18180701801818,0x1805018180141c,0x24090d4060d435,0x240a024060d435,0x280a070170d406,0x28050280a0141c,0x240a0d40a0d435,0x240a0d43502809,0x70100d4110240a,0x703507005070cc,0x701c024090700a,0x700d0240c0240d,0x140e014350140c,0x240e0140502409,0xd40d0140e0240d,0xd4060d40901809,0xd4110240602411,0x180602406]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_13 : List (List Nat) := [[w12,w24,w115,w181,w208,w224,w235],[w24,w115,w158,w181,w208,w224,w235,w252],[w24,w62,w115,w158,w181,w208,w224,w235],[w115,w158,w173,w181,w208,w224,w235],[w115,w158,w181,w208,w218,w224,w235],[w98,w115,w158,w181,w208,w224,w235],[w66,w115,w158,w181,w208,w224,w235],[w66,w115,w158,w208,w224,w235],[w6,w12,w115,w158,w181,w208,w224,w235],[w12,w115,w117,w158,w181,w208,w224,w235],[w115,w117,w158,w181,w208,w224,w235],[w2,w12,w115,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_13 : LevelN true n124_T 8 n124_d8_13 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 1024 6 [0x1b0281b00000,0x82e0a0001000011,0x830030002140800,0x8f000037dc00,0x2d0d4110007a,0x280a0281115c0a,0xc000840008400,0x1e8001e80000c00,0xd4100000b02c35,0xc10028350000a,0x848f084030852c,0xd4210d4350847a,0xde60d4215d173,0xc3500c7a00c8f,0x1e83500cb500c0a,0x1e81e0d47a0d435,0x90350d4350d435,0x70040102405816,0x340d0141c01004,0x24090bc360d805,0x240a018160002f,0x580a030090000c,0x1930019070f80a,0xd83601004010b5,0x100a000b52d404,0x3240a7dc040000a,0xd43500c3500cb5,0x44110381103835,0x300c0704407,0xa0703503008,0xd40c020350181c,0x7004010240d416,0xd40d0d41c01004,0x701c0200802010,0x60d60d0d408,0x350d40a02835,0xd4110d4370d60e,0xc3501c070d40e,0x2d4b54b5080fc03,0x20047e4040fc04,0xd4030d43501008,0x7c0138c220d403,0x58100400104c01,0x400106c1606c01,0x78010741d07401,0x581e004220041e,0x674100041600410,0x7c130040a004d7,0x40160641905806,0x5c1f078100741d,0x5816060180581f,0x40c0580c0040d,0x740d0040e0400d,0x4110780e0040d,0x58110040608c06,0x4060580f00410,0x58100581905810,0x58160581905819,0x581d0401d04016,0x60180581604010,0x34120481204816,0x340d0340d0340d,0x340d034060340d,0x44110441003406,0x40100481004011,0x340d0340d03410,0x340d0340d03410,0x340d0340d03410,0x4011044110440e,0x340d0341004010,0x340c0340d0340d,0x340d0340c0340d,0x340d0340d0340d,0x340d0340d0340d,0x340d0340d0400d,0x180d0180d0440d,0x340d0400d0340d,0x44110340d0380d,0x40a0280104411,0x2c100040a0280b,0x40c0580d00406,0x5c0e0040d0580c,0x40e1300d0040d,0x28060040605c11,0x4170581000411,0x280102c0605813,0x5801058010280a,0x28011300113001,0x5f8010580113001,0x64190580105c16,0x280a02c0a02c16,0x580a05c0a02c0a,0x581602c180600b,0x58190581905819,0x28160581605819,0x60180580a13017,0x10160601805816,0x80c0120f0080c,0x80a0080c00806,0x300c0080d0080c,0x30040340203004,0x18020300403802,0x30040440203004,0x34020300406c02,0x5c02064020080b,0x6c020300403004,0x64040641706417,0xbc1c0702f01017,0x30020300202c02,0x80b0080b02802,0x82b0280b00804,0xa8020081c0082f,0x30040a80203004,0x6c020300402802,0x300406c0203004,0xa8040300406c02,0xbc1c0702f0102a,0x8400c0bc0407004,0x2c0c0280c05c0c,0xac0c0a80c0a80c,0x6c0c7d00c0280c,0xa81702c0a0280b,0x281705c0a0a817,0x280b06c1760017,0x280b0280a0280b,0x280b0280b0282b,0xa82a0282a0a80a,0x6c0a0ac0a0a82a,0x80001300000,0x844030000077000,0x140006c0300000,0x280005c0001400,0x84818000de02400,0x180600000,0x140000c0000c00,0x5c000180001400,0x210600902400,0x60000240000000,0x200804c0100212,0x20160200801808,0x20180201802019,0x20080201802018,0x24180000000000,0x20080000802585,0x140384c0800c00,0xb4080280807408,0x240a0240802008,0x220a0201b02008,0x4c130040802008,0x4c01020013902c,0x42c0041600416,0x42c0042c0042c,0x5df0598200408,0x18080280106c08,0x30010341604001,0x382c0340103016,0x38010361403401,0x18cd0180104417,0x28010180804401,0x20160400102c08,0x20b70202c02019,0x220b05dfb02017,0x64160200802008,0x64160641606416,0x3342c0201605808,0x20180600805c2c,0x201806008,0x60c000000800006,0xc0000c00,0xa8050000085405,0xac2d00000,0x170240015c0a,0x858180001300400,0xc0000c0000000,0x8c000140001400,0x60090240005c00,0x240000000001fc]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_14 : List (List Nat) := [[w12,w113,w115,w158,w181,w208,w224,w235],[w12,w115,w158,w181,w184,w208,w224,w235],[w115,w158,w181,w184,w208,w224,w235],[w1,w12,w115,w158,w181,w208,w224,w235],[w12,w115,w158,w181,w208,w210,w224,w235],[w115,w158,w181,w208,w210,w224,w235],[w0,w12,w115,w158,w181,w208,w224,w235],[w12,w115,w158,w181,w208,w224,w235,w255],[w115,w137,w158,w181,w208,w224,w235],[w95,w115,w158,w181,w208,w224,w235],[w41,w115,w158,w181,w224,w235],[w21,w115,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_14 : LevelN true n124_T 8 n124_d8_14 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 1024 6 [0x1806000db02008,0x20088581800008,0x20180201802018,0x20060201802018,0x20000000002008,0xc080600300008,0x60080140806008,0x2c090200806008,0x6c0802009,0x20080258602418,0xc080200802021,0x300c0800c08,0xc0c00c0006c03,0xc0800c0d00c03,0xc0800c0800c08,0x200800c0306008,0x807003,0xc030200300003,0x24000000800c03,0xc0800c0800c09,0x240900c0800c08,0xc030200800c08,0xc1b00c0403004,0xc0c0200c02006,0x101920c1933a17,0x701c020040fc19,0x300300c1b00c08,0xc0c00c1b00c03,0xc0800c0d00c0c,0x830037f40800c08,0xc0800c0800c08,0x1003010030300c,0x10030100301003,0x38030201b00c0c,0x30080340303008,0x18030300804403,0x30080340303008,0xfc040300802c03,0x201c07008010ce,0x200407008,0x18000180000d,0x140000c0006c00,0x28000b40001400,0x19001f302400,0xc000000000018,0x140006c030000c,0x10000f80001400,0x1fe0600902400,0xc050240000000,0x20050200502409,0x20050200502008,0x34050002a01400,0x20050380802008,0x74050200802005,0x20050140802005,0x20000200000000,0x20080200823c08,0x140302003,0x20050240907405,0x20090240802005,0x340d0480802012,0x340d048050340d,0x3408018050140d,0x44110480501808,0x14120140804411,0x200d0200d04808,0x200d034080a805,0x3408034080a808,0x20110201103808,0x34050200802008,0x3008034050140d,0x340d0300503408,0x2005014080340d,0x34110140d03405,0x34050200d03405,0x20110140807405,0x200d0200601406,0x201d0200d0200e,0x8014050200d,0x60000600003800,0x30001000000,0x2d0000800003,0x60000a8090000a,0xc000000006000,0x34050000000c00,0xcf0002a01400,0xa8180240900011,0x24090000000000,0x24100241802418,0x14090241c0241c,0x2410014090240d,0x9024110240e,0xd0240903809,0x24100240903409,0x78100240904010,0x9040090241e,0x24080000904009,0x141c0240900c10,0x24090200902409,0x24100240904010,0x40b0401000409,0x4160040a0280a,0x410004170581b,0x280a0041d0741d,0x4016028010c801,0x180b0400105801,0x2c010280a02801,0x30160300103416,0x34010381003401,0x5c0a038010341d,0x5c170180105411,0x40160440105006,0x40010181603c01,0x28100581906416,0x280a0280a0401d,0x580b0601802c16,0x64160401606416,0x58160581606416,0x40160281007410,0x58180601605810,0x18130040c03001,0x4060180a00406,0x580c0040c0580d,0x4060180e00406,0x1806004060180d,0x4060180600406,0x584b0040605810,0x58010180101806,0x18010301603001,0x18010180101801,0x6bc010580101806,0x300c0580101816,0x180e12c4b03816,0x60180580601806,0x580c0580c05816,0x58160580c0580c,0x58060180601816,0x18060581603818,0x34060340e01816,0x300c0340e0340e,0x3411018060340d,0x182b0180e0340e,0x340c4d00c0182b,0x1806018060181a,0x300c0341d019b0,0x7411018060440d,0x180c0341d0ac2b,0x440c0340c0340c,0xbc060240604406,0x24060bc4b02618,0xbc0a0240a0bc4b,0x240c0bc0d0242b,0xbc0e0240d0bc0c,0x240e0bc0d0240d,0xbc06024060bc11,0x60060300c02411,0x702f0bc1c06006,0xd4060140606005,0x25b20242f01835,0x702f0bc1c06c2f,0xd41e0144b12c05,0xbc090242f07835,0xbc1c0bc1c0bc1c,0x240c0242f0bc1c,0x38050d4050302f,0x242f0bc090242f,0x182f02406]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8_15 : List (List Nat) := [[w115,w129,w158,w181,w208,w224,w235],[w115,w140,w158,w181,w208,w224,w235],[w99,w115,w158,w181,w208,w224,w235],[w115,w155,w158,w181,w208,w224,w235],[w115,w124,w158,w181,w208,w224,w235],[w115,w145,w158,w181,w208,w224,w235],[w100,w115,w158,w181,w208,w224,w235],[w68,w115,w158,w181,w208,w224,w235],[w46,w115,w158,w181,w224,w235],[w115,w122,w158,w181,w208,w224,w235],[w122,w158,w181,w208,w224,w235],[w109,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l8_15 : LevelN true n124_T 8 n124_d8_15 :=
  levelStep_fast (nl := 332) (nx := n124_x7) (hintWords 1024 6 [0x90010900c03001,0x30160300107001,0x741d0740104001,0x4240041e09001,0x41c004100581e,0x86c0a0061a86410,0x406070130040a,0x400d0040c0700c,0x40d0740d0040e,0x87006004110780e,0x4100701100406,0x700d004060700f,0x401c7e80c0301b,0x83605078100741d,0x70160701c0581e,0x700c0700c0700c,0x901c070240700c,0x581d0401d0401c,0x701c058160701c,0x221d0200600016,0x20080001300006,0xc0c4d40c00c00,0x78100741d0401b,0x701c0201e0fc3f,0x34000300c00008,0x34030300003003,0x34000340803800,0x18080440003808,0x34000440801800,0x400802c0002808,0xc0c0000c00c00,0x20000200002000,0x40000220e00206,0x30030400800008,0x30030300303003,0x74100200307003,0x201c0700807410,0x34010201c07008,0x40a040100040d,0x580d0041204010,0x40d0580c0040c,0x400d0040d0340e,0x4060401100406,0x58100041104406,0x48060580e00410,0x58010580104801,0x340d0340104001,0x58010480104401,0x58010401604001,0x340d0401606419,0x58110781e04410,0x580d0581604010,0x5811058190580d,0x440d0441605816,0x58160400d0580d,0x40060001604410,0x10000060421e,0x48d000c00048aa,0x44100340d04003,0x70010040110481e,0x340d0001004010,0x30000300303400,0x340d0380003403,0x44000381003400,0x44110180001810,0x38000401004000,0xc0000c0004010,0x400d0000d03400,0x4000044002a800,0x34030401000010,0x44030780303403,0x34110400304003,0x34100341003411,0x34010401104011,0x5801048010480d,0x14010481606c01,0x34120340d00412,0x4120041104401,0x4050041005811,0x480a0041204810,0x40d058130040a,0x140d0040c0580c,0x48050340101812,0x4411038013640d,0x44010181201801,0x180503c0104005,0x58190641603801,0x230110140d03405,0x5805014160448d,0x64160141603405,0x58050141604416,0x14050340503405,0x58050141601405,0x180887c0801800,0x80200004c00,0x340500c1206c03,0x4412348110140d,0x6c08015c201408,0xc0d0000d03400,0xd00c0c0000c,0x200d0000d0200e,0x6020110000e,0x200e0001102006,0x100200b0000a,0x306c000a803,0x80340003408,0x823c000a808,0xc100200002010,0xc1b00c0500c0d,0x140800c0500c11,0x20d3034050342a,0x14050200801405,0x4c010180600408,0x18060280101806,0x30010301603401,0x18060380101816,0x18010180603401,0x18060180101806,0x44010181604001,0x4060040601816,0x4060041600416,0x18060040600406,0x581e0041600406,0x58190641600406,0x18060381e0780e,0x58180601601806,0x18160381606416,0x58160581601816,0x60160180601806,0x5806018160580e,0x30048800703004,0x28070300401807,0x30040ac0703004,0x100d01c0c0100c,0x100c0100e01c0c,0x100d0100c01006,0x1c0c0101e01c0c,0x1c19018190180d,0x181b01c0403004,0x1c070100e01819,0x1c2f0701c0bc04,0x3807030040101b,0x1c070100e0781e,0x1c2f0701c0bc04,0x30040100401c04,0x300401c0401804,0x1c070100407807,0x102f0701c0bc04,0x340e0180701007,0x340e0340e03406,0x18060340d0340d,0x180e0340e03411,0x193c0182b0182b,0x1806018060180d,0x35e707406761d7,0x18060440d0ac2b,0x341d0ac2b07411,0x34b90341101806,0x406044060441d,0xac010180601806,0x18160ac0101806,0x6c010181606c01,0x18060740101806,0xa0060180603801,0x4060180601801,0x581b0040605806,0x4060181000406,0x5813004060180a,0x40c0580c00406,0x180d004060180d,0x18060180e00406,0x50060180601801,0x3c010181601801,0x64160440101816,0x381d0740e05819,0x60160180601806,0x38160641605818,0x58160181601816,0x18060180605816,0x18160580e04016,0xac060ac0605806,0x740606c0606c06,0x18060a00603806,0x400606c0601814,0x740e06c1b06c1b,0x78060181e0381d,0x740e0401b06c10,0x78060181e0381d,0x180e0401b06c10,0x400e0400e03806,0x3c060181e01810,0x180f0900603c06,0x38060480603c24,0x3c060180601806,0x5c2403c100180f,0x38120480e0901b,0x5c10078060181e,0x38120480e0401b,0x6c100780601824,0x38060180e04024,0x18100400e0400e,0x181e]) n124_cfg n124_l7 n124_len7 rfl (by decide +kernel)
def n124_d8 : List (List Nat) := ((((n124_d8_0 ++ n124_d8_1) ++ (n124_d8_2 ++ n124_d8_3)) ++ ((n124_d8_4 ++ n124_d8_5) ++ (n124_d8_6 ++ n124_d8_7))) ++ (((n124_d8_8 ++ n124_d8_9) ++ (n124_d8_10 ++ n124_d8_11)) ++ ((n124_d8_12 ++ n124_d8_13) ++ (n124_d8_14 ++ n124_d8_15))))
theorem n124_l8 : LevelN true n124_T 8 n124_d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n124_l8_0 n124_l8_1) (LevelN_append n124_l8_2 n124_l8_3)) (LevelN_append (LevelN_append n124_l8_4 n124_l8_5) (LevelN_append n124_l8_6 n124_l8_7))) (LevelN_append (LevelN_append (LevelN_append n124_l8_8 n124_l8_9) (LevelN_append n124_l8_10 n124_l8_11)) (LevelN_append (LevelN_append n124_l8_12 n124_l8_13) (LevelN_append n124_l8_14 n124_l8_15))))
def n124_x8 := toC16 n124_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_len8 : 192 = n124_d8.length := by decide +kernel
def n124_d9_0 : List (List Nat) := [[w101,w115,w158,w181,w208,w224,w235],[w115,w158,w175,w181,w208,w224,w235],[w72,w115,w158,w181,w208,w224,w235],[w85,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w198,w208,w224,w235],[w51,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w216,w224,w235],[w33,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w227,w235],[w22,w115,w158,w181,w208,w224,w235],[w112,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l9_0 : LevelN true n124_T 9 n124_d9_0 :=
  levelStep_fast (nl := 192) (nx := n124_x8) (hintWords 512 7 [0x19aa0f0782c1606,0x6c480f03360480f,0x481e06078481e06,0x3c0c140303c0c0f,0x19b20f078182a06,0x18160f0586c1e0f,0x900c240303c1e0b,0x180c06090182406,0x2c480f0303c0c06,0x5c16120909016da,0x2db80b6d82c0c06,0x180c24120482424,0x1848de123744817,0x5c2424090902406,0x28160f058182e06,0x3c16d50582c160b,0x3c1e0f078ec1edf,0x3dc00f0503c2e0a,0x2c140b0582c14e1,0x28140a05828160a,0x2c140b050ac140b,0x388160b0506c160a,0x2c160a0782c160a,0x2c142b0502c142a,0x28360b05828280a,0xa81e0b0538c160b,0xec142b158281e2a,0x281e2a0539476e4,0x28560a1503c540f,0x2c160a0782c0c2b,0x19cee60582c1606,0x2c0c1a0d82c160b,0x181e12058181e12,0xac0c0b030500c0b,0x19d2e80582c1606,0x2c0cea0d82c160b,0x900c0b0982c160a,0x182406090184806,0x3c0c0f030180c06,0x48140b0502c140b,0x28160a03018140a,0x28481209090140b,0x3b048eb120280c06,0x902424050180c0a,0x2c1606050181412,0x5c36130783c1e0b,0x3c261b0bbb826ed,0x4c1e0f7804dde17,0x5026f20a3c42e15,0x5c36130a855e617,0x3c1e1b0bbd426f4,0x3d81e0b0982c160b,0x3c1e0f0783c820f,0x3e01ef70785c1e17,0xa8160f05be41641,0x2df6177d02c2e0b,0x104820f05bf416fc,0x3f88217158ac2e0f,0x3c2e0f1583dfe41,0xac2e2b0bc041f00,0x6c1e247b091be24,0x6c36240d8901e0c,0x90b224120904824,0x6e082481c084853,0x904905060303424,0x2c48ee0602c1906,0x4220e53120683424,0x3c181b854243653,0x3034240d030480f,0x90181a1242c1824,0x68490c06090181a,0x6a1a240d0305c0f,0x5018151203c190e,0x3036240a8302824,0x204481b06440490f,0x6c36240d090a624,0x301e0f0306ca711,0x4481e0b0602c1e0f,0x3c240f060681e0c,0x181e0c078481e0c,0x3c18150303c1814,0x3c1e0c8a44c1e0f,0x3c0c0f03454360f,0x6c1e24078301e06,0x180c06090182406,0x3c1e068b03c0c06,0x482424120301824,0x5c3617030182e24,0x901812060902f17,0x30480c120300c0c,0x902424090180c24,0x3c24060b8182e12,0x481a12120341e12,0x481e12078341e0f,0x482212078441e0f,0xa81a1d0784a300f,0x90480d068901a1a,0x2c48f00682c1a0f,0x464541d088b85411,0x3c1a0d068341a1d,0x341e0d0d834340d,0x741a1a068441a2e,0x34220d0883c1e0d,0x341e11068741a1d,0x3c3a150683c2214,0x44360d07876340d,0x181e0f03074222e,0x46c1e0b0302c1e0f,0x341e060d0341e06,0x181e060783c1a1b,0x3c0c150303c0c14,0x18361d0781a381d,0x340c240303c0c0f,0x3c1e12078341e06,0x4741e06030180c06,0x343417068741e06,0x180c11120341a24,0x3c1a1d8f05c3a11,0x180c0d068681a0d,0x18221d068681a11,0x343a0d078741a06,0x5c0c0608818231f,0x18b2062c8182e06,0x18280f030380c0f,0x182815030500c0f,0x5c5617159640c59,0x180c17070ac2e0e,0x500c0b030ac2e17,0x382e2b0b8ac1617,0x5c0c060b8385c2e,0x5c28060a0183617,0x181d21494812459,0x182806078381c06,0xb81c2e071641c0f,0x182e060b83c1e06,0x18b2170a0183617,0x3c1e060783c0c14,0x3c0c2b0782c0c0b,0x1836240781a4424,0x3c1c0f0303c1c0f,0x48c1e0f030501e06,0x181e060d83c1e06,0x480c24030900c0f,0x181e06078181c06,0x901e0607818280f,0x382412070905617,0xac5617030500c17,0x3824120705c5617,0x9248240b8180c24,0x481c0e030181d25,0x182e060a85c240e,0x3c1e060783c0c14,0x3c0d260782c0c0b,0x183624078183624,0x3c200f0303c200f,0x181e060a0181e06,0x181e060d83c2015,0x480c24030900c0f,0x3c0c06030182006,0x901e1007818360f,0x402412080903617,0x6c2e100f0180c1e,0x184810090482010,0x4020240d8403c06,0x402010080480c06,0x3dc00f030780c10,0x6e2c0f81c081ef7,0x3c1f1d07c601e0f,0x3c1e281403cb228,0x6c361b0d83c1e1b,0x4a41e1b9449c361b,0x6c512c958a01f2a,0x4ca621b984be5d2d,0x3c17357acd01733,0xa037360d83c3661,0x6c36610d86cc21b,0x4e6701b0dc3e6e1b,0x4ee740f1403d1a0f,0xba7a0f07cf0360f,0x506813f0783e353e,0x5143628a250c3742,0xa029470ad182a28,0x3c1f4aa48529015,15]) n124_cfg n124_l8 n124_len8 rfl (by decide +kernel)
def n124_d9_1 : List (List Nat) := [[w7,w115,w158,w181,w208,w224,w235],[w96,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w202,w208,w224,w235],[w55,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w220,w224,w235],[w36,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w233,w235],[w24,w115,w158,w181,w208,w224,w235],[w115,w149,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w250],[w12,w115,w158,w181,w208,w224,w235],[w82,w115,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l9_1 : LevelN true n124_T 9 n124_d9_1 :=
  levelStep_fast (nl := 192) (nx := n124_x8) (hintWords 512 7 [0x2c1e0f0303c1e06,0x901e06a583c1606,0x3c480f03536980f,0x181e1207818341b,0x500c0f0303c240f,0x3581e0f0a8181e06,0x4104806078181e06,0x181e12030901e06,0x180c0607818240f,0x3c1e0f0783c0cb2,0x484824a705c481b,0x6c2e060305c4812,0x9024121205e9e17,0x9036240b8180c24,0x48481203018481b,0x6c0c170305c2424,0x40161b0d841ac1b,0x6c361b08540360b,0x401e100d86c3610,0x6c200f0806c2151,0x402a1e0a040281e,0x3df00f7083c1e0f,0x403a1d0806c1e1b,0x6c1e100f03cb21e,0x6c361b0d83c1e1b,0x5483c100e874201b,0x550361b0d8403d53,0x6c3c100e8742010,0x6c361b0d8403c1b,0x40201d080742010,0x5583c100d8402155,0x2c140a0586c201e,0x301e0b0d8301817,0xa82f570582c180b,0x5c14170b8285417,0x30360b0586c2f27,0x2c160b0502c140b,0x28160a05028160a,0x30140b0502c142b,0x28182a060a8161a,0x30360c0d830360c,0x30540b058301e0b,0x50140b060ac140b,0x2c160c0d82c160c,0x28542a0502c1958,0x28560a150a8542a,0x3b8195aac83c181b,0x2c181b0d86c1f5b,0x68181a0d03c180b,0x30282b0a8301e2a,0x576b81b06054a814,0x2c16da0d86ebc0c,0x68360c8283036f9,0xac565415068342a,0x6c361ba74a03654,0x2c541b0582c160c,0x580575f058ac162a,0x30540bb082c360b,0x30a81b06068361a,0x6c181a0d950181b,0xa8a82a158aac40c,0x6ca82b0d86c541a,0x48340d058281412,0x3c241206834240d,0x46c61205834160d,0x742529090442417,0x3c160b0682c140d,0x2c160a05828160d,0x2c141d088281411,0x6c1a0d068341a0a,0x34340d05834160d,0x741a1a068441a2b,0x34220d0882c540d,0x345611068741a1d,0x6c3a0b06850220b,0x44160db2074160d,0xa8240f06874222b,0x3c1e0f07849e00d,0x34340d15034360d,0x442a0d0582c1a2a,0x6c1a2a088501a14,0x48541db2834541d,0x34241a068a8240b,0x485611090341a12,0x2c1a1d094a82411,0x2c160d0783c1a2a,0x74222a058441e0b,0x341a0d06874540b,0x34340d08834560d,0x3181a11068a8221d,0x445611068741a1d,0x3e81606058280c1d,0x1854063d81a0e06,0x182806030540c0e,0x181606058181e06,0x281752034ac0d66,0x2c140e0557c160b,0x2816060a02c140e,0x2c140b0582c140b,0x38542a0702ace0b,0x2c360b050180c0a,0x5a0160b0302c0c1a,0x3ad67bb51eed20b,0x3c1c2a070182806,0x381606058185c0b,0xa81c2a075b0162a,0x1814060502c2806,0x1ada0b05818360b,0x500d6e0303c0c0b,0x500c2b0a0281e06,0x18360a0a01ade0a,0x3c1c14030b81c0f,0x5c014140302c1606,0xac14060d8282806,0x2080d08033ec2e06,0x180c06070185c06,0x285753034b00c06,0xa8140e05580562b,0x2c140b03050140e,0x2ae22b158285614,0x180c0a070b85c0e,0x181d73415c9040a,0x285c0e170381c06,0x5d0360f080181406,0x2c16db0d8401e1b,0x74201b0d86c36fc,0x403c2b15878201d,0x6c361b0806e5a1b,0x6c201b0d86c20d7,0x42ea1007840361b,0x503c1b0803c201b,0x2c16100a8782810,0x743a100586c161b,0x2c160b1582c3c10,0x74200b0806c361b,0x403c1b0d878201d,0x74201d08040361b,0x783c10080402010,0x4242e0b050281610,0x2854171505c3617,0x6c2f2e0b8282e17,0x2c160a058281e0b,0x28160a058281776,0xac140b05028140b,0x28160b0d82c160a,0xa8542a0582c140b,0x6c360a0d8ac142a,0x28340b0d82c361b,0x5e017770582c140b,0xa8542a050a8540a,0x2c140b0503c162a,0x28360a15828540b,0x50140b0502c142b,0x5eef40fbc82dae0b,0x6c361b07df5eb7c,0x6ebd80bfdf8361b,0x5970782c083c541b,0xac282b0a95c1e2a,0x370160b05854ae14,0x6e2f0a0dbf4160b,0xac56571547a322a,0x550374f984bc3657,0xa8162a05d84161b,0x2ee22bb382c560b,0x6c160b0582c361b,0x6c561b1506d062a,0xac541b0d86c3657,0x6c362ac20a8ae2a,0x614160b0806cae2b,0x2c160a0782c1610,0x2c16100d82c1610,0x2c202a0802c201b,0x40280a058401e10,0x2c360b080ac140b,0x6c2e1b0b82c140a,0x5c2e0a080743a10,0x2816100b86c200a,0x28201d05040140b,0x2c140b08028140a,0x403a1d0806c160b,0x6c36100506c360a,0x40200a080742010,0x200a0f0402010]) n124_cfg n124_l8 n124_len8 rfl (by decide +kernel)
def n124_d9_2 : List (List Nat) := [[w115,w158,w181,w208,w224,w234,w235],[w115,w158,w181,w208,w224,w235,w252],[w62,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w255],[w42,w115,w158,w181,w208,w224,w235],[w115,w158,w181,w208,w224,w235,w257],[w27,w115,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l9_2 : LevelN true n124_T 9 n124_d9_2 :=
  levelStep_fast (nl := 192) (nx := n124_x8) (hintWords 512 7 [0x42c1806158185606,0x380c2e03068960c,0x301e06030180c06,0x4d80d860303c1814,0x38960c0612c3606,0x12c0c0625838562b,0x12c280c05830564b,0x301c1b158ac360b,0x500c140d92c184b,0x3096140a830280c,0x381c0603038184b,0x3c1814060b8280f,0x385c0ec38505c0e,0x12c0c4b0a0500c1b,0x62096140606c9606,0x6dfceb72374280c,0x324341a6486c180c,0x6c361b2c4924058,0x3c190f0603c361b,0x324360c0606c361b,0x162e56a2c324341a,0x30361b0d86c361b,0x30360b0dd78180b,0x6c181b0606c361a,0x30361b0d86c360c,0x32592580d86c181b,0x3c361b0d86c3658,0x6c361b07830340c,0x50181b0d86c361b,0x6c361b0a06c2a0c,0x6c360cc486c1e0c,0x2c180b0d86c180f,0x3c181b0d833141b,0x301e100d8303410,0x543c14060503c1b,0x3fdd8e56f06c3610,0x40361b06430181b,0x7a4b210f0403a1d,0x30361b0806c3610,0x403a1d0806ec40c,0x6c36100f5ced61e,0x303c0c0e8302010,0x6c360c0d840181b,0x403a100e840361b,0x403c1e080402010,0x48340d800485412,0xb8221006834200d,0x40253b9d0402212,0x3c1b1a0683c2155,0x401a1a150371610,0x445c2a088401a0d,0x371810086105410,0x341a0b085941a0b,0x34220d170341a0d,0x681a1b068401a1b,0x441a110d034360d,0x341e100d83c200d,0x443c110d86c1a1b,0x541a14068542210,0x3c1a0f078402811,0x341e120d8371a12,0x638360b0682c541b,0x34360d0d834360d,0x44360d1706c1a1b,0x3c2015088501a14,0x6c1b01090a8240f,0x47c1a0d170401a12,0x6c2011090b82210,0x6c540d0d840253c,0xa8221006834200d,0x34201b15040222e,0x441a1b068341a0d,0x35a81108034360d,0x6c1a0f083501a11,0x40221e0886c1e10,0x1a2206158185606,0x180c0e030b80c1b,0x780d44a18180c06,0x3c0c140303c0d56,0x38362b1586f1e06,0x780c060f038562b,0x18561e0f0ac561e,0xb81c0b0f0500c0b,0x783c06030781c1b,0x500c1b0f078361b,0x180c0ec80782806,0x3c1c1e070781c0e,0x381e060a0185c14,0x7836140f644282e,0x782814030500c14,0x6482806078182815,0x6501e14030500d93,0x501606058502806,0x500c1b0a0500c2b,0x185c0e078183614,0x4028140303c1c14,0x185606158183614,0x380c1d0306c0c1b,0x180c14030182a06,0x6c361b0801a8a1b,0x781c1d0e838361b,0x40361b080780c06,0x180c1e070743a0e,0x181c100d86c201e,0x40200e080381c06,0x36140f0500c14]) n124_cfg n124_l8 n124_len8 rfl (by decide +kernel)
def n124_d9 : List (List Nat) := (n124_d9_0 ++ (n124_d9_1 ++ n124_d9_2))
theorem n124_l9 : LevelN true n124_T 9 n124_d9 := (LevelN_append n124_l9_0 (LevelN_append n124_l9_1 n124_l9_2))
def n124_x9 := toC16 n124_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_len9 : 31 = n124_d9.length := by decide +kernel
def n124_d10_0 : List (List Nat) := [[w115,w158,w181,w208,w224,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_l10_0 : LevelN true n124_T 10 n124_d10_0 :=
  levelStep_fast (nl := 31) (nx := n124_x9) (hintWords 256 8 [0x1adad91ad8d7d6d5,0x15dedd152edcdb2e,0x1ae4e31ae2e1e0df,0x15e8e7152ee6e52e,0x2e1a1a2eecebeae9,0xef1aee1a151aed15,0xf12ef02e152e2e15,0xf315f215]) n124_cfg n124_l9 n124_len9 rfl (by decide +kernel)
def n124_d10 : List (List Nat) := n124_d10_0
theorem n124_l10 : LevelN true n124_T 10 n124_d10 := n124_l10_0
def n124_x10 := toC16 n124_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_len10 : 1 = n124_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n124_L : LowN true n124_R n124_T 11 :=
  lowSearch n124_B n124_l10 (by decide +kernel)


def raw : Nat := 70425863026255398
def wit : Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [11, 6]⟩, ⟨.not, [10]⟩, ⟨.not, [3]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [17, 12]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n124_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 19) (p3 := 27)
    (by decide +kernel) (by decide +kernel) n124_B n124_L h hlt

end PEqualNP.Outside.V_meta_127724__k13

theorem PEqualNP.Outside.V_meta_127724__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70425863026255398 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70425863026255398 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127724__k13.upper, PEqualNP.Outside.V_meta_127724__k13.lower⟩
