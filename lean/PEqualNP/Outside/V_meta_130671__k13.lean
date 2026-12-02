import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130671__k13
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

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0xf2f2f2f2f2f2f2f2
def w4 : Nat := 0xa8a8a8a8a8a8a8a8
def w5 : Nat := 0x8888888888888888
def w6 : Nat := 0x2222222222222222
def w7 : Nat := 0xfcfcfcfcfcfcfcfc
def w8 : Nat := 0xc0c0c0c0c0c0c0c
def w9 : Nat := 0x4444444444444444
def w10 : Nat := 0xa0a0a0a0a0a0a0a0
def w11 : Nat := 0xa0a0a0a0a0a0a0a
def w12 : Nat := 0xeeeeeeeeeeeeeeee
def w13 : Nat := 0xf4f4f4f4f4f4f4f4
def w14 : Nat := 0xc8c8c8c8c8c8c8c8
def w15 : Nat := 0xfafafafafafafafa
def w16 : Nat := 0xd0d0d0d0d0d0d0d0
def w17 : Nat := 0x8a8a8a8a8a8a8a8a
def w18 : Nat := 0xc0c0c0c0c0c0c0c0
def w19 : Nat := 0x3030303030303030
def w20 : Nat := 0xb0b0b0b0b0b0b0b0
def w21 : Nat := 0x8c8c8c8c8c8c8c8c
def w22 : Nat := 0x5050505050505050
def w23 : Nat := 0xf8f8f8f8f8f8f8f8
def w24 : Nat := 0xa2a2a2a2a2a2a2a2
def w25 : Nat := 0xff00ff00ff00ff00
def w26 : Nat := 0xcc80cc80cc80cc80
def w27 : Nat := 0xf000f000f000f000
def w28 : Nat := 0x7070707070707070
def w29 : Nat := 0x4ccc4ccc4ccc4ccc
def w30 : Nat := 0xaa00aa00aa00aa
def w31 : Nat := 0x5f005f005f005f00
def w32 : Nat := 0x50f050f050f050f0
def w33 : Nat := 0xf050f050f050f050
def w34 : Nat := 0xffa0ffa0ffa0ffa0
def w35 : Nat := 0xa000a000a000a0
def w36 : Nat := 0x30f030f030f030f0
def w37 : Nat := 0xcc00cc00cc00cc00
def w38 : Nat := 0xf030f030f030f030
def w39 : Nat := 0xcc00cc00cc00cc
def w40 : Nat := 0xfcccfcccfcccfccc
def w41 : Nat := 0xccc0ccc0ccc0ccc
def w42 : Nat := 0xc8c0c8c0c8c0c8c
def w43 : Nat := 0x8080808080808080
def w44 : Nat := 0x8800880088008800
def w45 : Nat := 0x7700770077007700
def w46 : Nat := 0xaa00aa00aa00aa00
def w47 : Nat := 0x4c4c4c4c4c4c4c4c
def w48 : Nat := 0xa000a000a000a000
def w49 : Nat := 0x44cc44cc44cc44cc
def w50 : Nat := 0xcc44cc44cc44cc44
def w51 : Nat := 0x2a2a2a2a2a2a2a2a
def w52 : Nat := 0xc000c000c000c000
def w53 : Nat := 0x3f003f003f003f00
def w54 : Nat := 0x22aa22aa22aa22aa
def w55 : Nat := 0xf000f000f000f0
def w56 : Nat := 0xaa22aa22aa22aa22
def w57 : Nat := 0xaaa0aaa0aaa0aaa
def w58 : Nat := 0xaa0aaa0aaa0aaa0a
def w59 : Nat := 0xcc0ccc0ccc0ccc0c
def w60 : Nat := 0xaa80aa80aa80aa80
def w61 : Nat := 0x2aaa2aaa2aaa2aaa
def w62 : Nat := 0xffc0ffc0ffc0ffc0
def w63 : Nat := 0xc000c000c000c0
def w64 : Nat := 0xeeaaeeaaeeaaeeaa
def w65 : Nat := 0x22a222a222a222a2
def w66 : Nat := 0xffccffccffccffcc
def w67 : Nat := 0xfff0fff0fff0fff0
def w68 : Nat := 0xaaa0aaa0aaa0aaa0
def w69 : Nat := 0xffaaffaaffaaffaa
def w70 : Nat := 0xf0c0f0c0f0c0f0c0
def w71 : Nat := 0x80cc80cc80cc80cc
def w72 : Nat := 0x7530753075307530
def w73 : Nat := 0x8a0a8a0a8a0a8a0a
def w74 : Nat := 0x5500550055005500
def w75 : Nat := 0x88aa88aa88aa88aa
def w76 : Nat := 0xaa88aa88aa88aa88
def w77 : Nat := 0xd0f2d0f2d0f2d0f2
def w78 : Nat := 0x3300330033003300
def w79 : Nat := 0x2200220022002200
def w80 : Nat := 0x22002200220022
def w81 : Nat := 0x7350735073507350
def w82 : Nat := 0x8c0c8c0c8c0c8c0c
def w83 : Nat := 0x80aa80aa80aa80aa
def w84 : Nat := 0x88cc88cc88cc88cc
def w85 : Nat := 0xcc88cc88cc88cc88
def w86 : Nat := 0xb0f4b0f4b0f4b0f4
def w87 : Nat := 0x4400440044004400
def w88 : Nat := 0x44004400440044
def w89 : Nat := 0xffff0000ffff0000
def w90 : Nat := 0xf0f00000f0f0
def w91 : Nat := 0xcccc0000cccc
def w92 : Nat := 0xfffff0f0fffff0f0
def w93 : Nat := 0xdd00dd00dd00dd00
def w94 : Nat := 0xaaaa0000aaaa
def w95 : Nat := 0xffffccccffffcccc
def w96 : Nat := 0xaf00af00af00af00
def w97 : Nat := 0x3322ffaa0c0ccc8c
def w98 : Nat := 0xfffffffff0f0f0f0
def w99 : Nat := 0xccdd0055c0d00050
def w100 : Nat := 0xffaaffaaf0a0f0a0
def w101 : Nat := 0xffffffffcccccccc
def w102 : Nat := 0x5500000f5f0000
def w103 : Nat := 0x3322ffaa3322ffaa
def w104 : Nat := 0x3322ffaa3020f0a0
def w105 : Nat := 0x3333ffff3030f0f0
def w106 : Nat := 0xffffffaafffff0a0
def w107 : Nat := 0xcccc0000cccc0000
def w108 : Nat := 0xffaaffaacc88cc88
def w109 : Nat := 0xffff0000f0f00000
def w110 : Nat := 0xffaaffaac080c080
def w111 : Nat := 0xcccc0000cfcf0000
def w112 : Nat := 0x3333333330303030
def w113 : Nat := 0xffffffaaccccc080
def w114 : Nat := 0x55ffff0050f0f0
def w115 : Nat := 0x337700003f7f0000
def w116 : Nat := 0xffaaffffc080cccc
def w117 : Nat := 0x3333ffff0c0ccccc
def w118 : Nat := 0xffaaffaa
def w119 : Nat := 0xcccccc88ccccc080
def w120 : Nat := 0x550055f0f0f0f0
def w121 : Nat := 0xffaaffaa00000000
def w122 : Nat := 0x550000fffff0a0
def w123 : Nat := 0x55ffaa0f5ff0a0
def w124 : Nat := 0xffffffff00000000
def w125 : Nat := 0xffffffaa00000000
def w126 : Nat := 0xfffff0a0
def w127 : Nat := 0xcccccc88fffff0a0
def w128 : Nat := 0x337733330f5f0000
def w129 : Nat := 0xffffcc88f0f0c080
def w130 : Nat := 0xffbb0000f0b00000
def w131 : Nat := 0xffff0044f0f00040
def w132 : Nat := 0xffff0044f0f40044
def w133 : Nat := 0xccdd0000ccdd0000
def w134 : Nat := 0xffffffffc0d0c0d0
def w135 : Nat := 0xffee3322ffee3322
def w136 : Nat := 0xcccc0000ffee3322
def w137 : Nat := 0xcc880000cc880000
def w138 : Nat := 0xcccc0044cccc0044
def w139 : Nat := 0xccddccddc0d0c0d0
def w140 : Nat := 0x44cccc0044cccc
def w141 : Nat := 0x33223322f3f2f3f2
def w142 : Nat := 0xfcfcf0f0fcfcf0f0
def w143 : Nat := 0xffffffffc0c0c0c0
def w144 : Nat := 0xf0f0f0f0
def w145 : Nat := 0x3366ffaa3366ffaa
def w146 : Nat := 0xffaaffaacc880000
def w147 : Nat := 0xffeeffaaffeeffaa
def w148 : Nat := 0xcccccccc
def w149 : Nat := 0x55000000550000
def w150 : Nat := 0xffffffffcccc0000
def w151 : Nat := 0xcc880000ffaaffaa
def w152 : Nat := 0xc3d20f5ac3d20f5a
def w153 : Nat := 0xccdd00553322ffaa
def w154 : Nat := 0xffaa0000ffaa0000
def w155 : Nat := 0xffffffaaf0f0f0a0
def w156 : Nat := 0xffaaffffcc880000
def w157 : Nat := 0xcc880000ffaa3322
def w158 : Nat := 0x3322ffaa3f2affaa
def w159 : Nat := 0xffff0000f0f0
def w160 : Nat := 0xccccccccc0c0c0c0
def w161 : Nat := 0xccdd0055ccdc0050
def w162 : Nat := 0x55005500500050
def w163 : Nat := 0xffeeffaafcecf0a0
def w164 : Nat := 0xcccccc88c0c0c080
def w165 : Nat := 0xffff3333f0f03030
def w166 : Nat := 0xffaaffeef0a0fcec
def w167 : Nat := 0xffaa3322f0a03020
def w168 : Nat := 0xffaa0000f0a00000
def w169 : Nat := 0xffaa0000f0a0
def w170 : Nat := 0xffff0055f0f00050
def w171 : Nat := 0xcccc0000cccc0c0c
def w172 : Nat := 0xffaa0000ffaa0f0a
def w173 : Nat := 0xcc88cc88c080c080
def w174 : Nat := 0xcccc0000c0c00000
def w175 : Nat := 0x3322ffaa3322f3a2
def w176 : Nat := 0xccdcccdcccdcccdc
def w177 : Nat := 0xffffffff00500050
def w178 : Nat := 0xffaf0000ffaf0000
def w179 : Nat := 0xfffaffaaf0f0f0a0
def w180 : Nat := 0xccdcccccccdccccc
def w181 : Nat := 0xffffffff00500000
def w182 : Nat := 0xcfcf0000cfcf0000
def w183 : Nat := 0x55ffaa0f5affaa
def w184 : Nat := 0xffbb0000f3b30000
def w185 : Nat := 0x55ffaa0f5fffaa
def w186 : Nat := 0x3333333300000000
def w187 : Nat := 0xf0a0f0a0
def w188 : Nat := 0xcccccc88cccccc88
def w189 : Nat := 0xffffffff0c0c0c4c
def w190 : Nat := 0xcc88cc88ffaaffaa
def w191 : Nat := 0xffaa0000ffaa
def w192 : Nat := 0xffaa0055f0a00050
def w193 : Nat := 0xffaafffff0a0f0f0
def w194 : Nat := 0xccddccddccdcccdc
def w195 : Nat := 0xffaa0000ffaf0000
def w196 : Nat := 0xcc88cccccc8ccccc
def w197 : Nat := 0xffffcc88ffffc080
def w198 : Nat := 0xffff0044fcfc0c4c
def w199 : Nat := 0x3333332233333020
def w200 : Nat := 0xcc88cc88f0a0f0a0
def w201 : Nat := 0xffaa0f0ff0a0
def w202 : Nat := 0x55000000500000
def w203 : Nat := 0xffffffff0f5f0000
def w204 : Nat := 0x550000f0f0f0f0
def w205 : Nat := 0xffaaffff00000000
def w206 : Nat := 0xccddccccccdccccc
def w207 : Nat := 0xcccc0c0ccccc
def w208 : Nat := 0xffaa0f0affaa
def w209 : Nat := 0x33220000f3f2f0f0
def w210 : Nat := 0xfca80000fca80000
def w211 : Nat := 0x302ffaa0302ffaa
def w212 : Nat := 0xc5d00000c5d0000
def w213 : Nat := 0xc08ffaa0c08ffaa
def w214 : Nat := 0xcc88cccccc88cccc
def w215 : Nat := 0xf3f30000f3f30000
def w216 : Nat := 0xffffffff0c0c0c0c
def w217 : Nat := 0xc0800000f0f0f0f0
def w218 : Nat := 0x3377ffff0044cccc
def w219 : Nat := 0xf5f00000f5f0000
def w220 : Nat := 0x500050f0f0f0f0
def w221 : Nat := 0x550000ffff0000
def w222 : Nat := 0xf0f0f0f0f0f0
def w223 : Nat := 0xffaaffaaffaa
def w224 : Nat := 0xffaa3322ffaa3322
def w225 : Nat := 0x3377000033770000
def w226 : Nat := 0xc0ccccc0c0ccccc
def w227 : Nat := 0xc0c0c0ccccccccc
def w228 : Nat := 0xcc88ffffc080f0f0
def w229 : Nat := 0xc0c0c0c0cccccccc
def w230 : Nat := 0xcccccccccccc
def w231 : Nat := 0xfffff0f0f0f0f0f0
def w232 : Nat := 0xffffffffcc88cc88
def w233 : Nat := 0xffff000033770000
def w234 : Nat := 0xffaa3322ffaa
def w235 : Nat := 0xffff0000cccc0000
def w236 : Nat := 0x3377337730703070
def w237 : Nat := 0xffffcc88ffffcc88
def w238 : Nat := 0xffbb0000ffbb0000
def w239 : Nat := 0x3366ffee3366ffee
def w240 : Nat := 0xffbbffbbf0b0f0b0
def w241 : Nat := 0xffff0044ffff0044
def w242 : Nat := 0xf3f2f3f2f3f2f3f2
def w243 : Nat := 0xffff3322ffff3322
def w244 : Nat := 0xf3f2f3f2
def w245 : Nat := 0xc0d0c0d0c0d0c0d0
def w246 : Nat := 0x3322332233223322
def w247 : Nat := 0xffffffff33223322
def w248 : Nat := 0x33223322
def w249 : Nat := 0xfca8f0a0fca8f0a0
def w250 : Nat := 0xffffffaaffffffaa
def w251 : Nat := 0x3030f0f03030f0f0
def w252 : Nat := 0xf3a2ffaaf3a2ffaa
def w253 : Nat := 0xf3e2ffaaf3e2ffaa
def w254 : Nat := 0xc0c00000c0c0000
def w255 : Nat := 0xf3f3ffaaf3f3ffaa
def w256 : Nat := 0xffbbffffcc880000
def w257 : Nat := 0xc0c00000f0f0f0f0
def w258 : Nat := 0xffeeffaa3322ffaa
def w259 : Nat := 0x44000000440000
def w260 : Nat := 0xffffffffc0c00000
def w261 : Nat := 0x3f3fffff00000000
def w262 : Nat := 0xfcfcf0f0f0f0f0f0
def w263 : Nat := 0x3030f0f0f0f0f0f0
def w264 : Nat := 0xcccc0000
def w265 : Nat := 0xf3f3fffff0f0f0f0
def w266 : Nat := 0x3333ffff00000000
def w267 : Nat := 0xfcfc3030fcfc3030
def w268 : Nat := 0x3377ffaa3377ffaa
def w269 : Nat := 0x3020f0a03020f0a0
def w270 : Nat := 0xf3f2fffaf3f2fffa
def w271 : Nat := 0x3020f0a03020f0a
def w272 : Nat := 0xc0d00050c0d00050
def w273 : Nat := 0xc0ccc8c0c0ccc8c
def w274 : Nat := 0xffffffffc0d00050
def w275 : Nat := 0x3f2fffaf00000000
def w276 : Nat := 0xf3f2fffaf0f0f0f0
def w277 : Nat := 0xc0d00050f0f0f0f0
def w278 : Nat := 0x3322ffaa00000000
def w279 : Nat := 0xffffffff3322ffaa
def w280 : Nat := 0x3322ffaa
def w281 : Nat := 0xccdd005500000000
def w282 : Nat := 0xcc88cccccccc
def w283 : Nat := 0xfcfdf0f5f0f0f0f0
def w284 : Nat := 0x3020f0a0f0f0f0f0
def w285 : Nat := 0x3f3f3f3f00000000
def w286 : Nat := 0xfcfcfcfcf0f0f0f0
def w287 : Nat := 0x30303030f0f0f0f0
def w288 : Nat := 0xf0f0f0f00000000
def w289 : Nat := 0xf0f00000f0f0000
def w290 : Nat := 0xffff0000
def w291 : Nat := 0x440044cccccccc
def w292 : Nat := 0xfffafffaf0f0f0f0
def w293 : Nat := 0xffffffaa3322ffaa
def w294 : Nat := 0xffaaffaa33223322
def w295 : Nat := 0xffff000000000000
def w296 : Nat := 0xcccccccc0000cccc
def w297 : Nat := 0xffaaffaa3322ffaa
def w298 : Nat := 0xffffffaa3333ffaa
def w299 : Nat := 0x3333ffff0000cccc
def w300 : Nat := 0x3333ffaa3333ffaa
def w301 : Nat := 0xffffffffc0c4c0c4
def w302 : Nat := 0xcccc0000ffeeffaa
def w303 : Nat := 0xffaaffaa0000ffaa
def w304 : Nat := 0xffaaffaa0000cc88
def w305 : Nat := 0xcc88ffaacc88ffaa
def w306 : Nat := 0xffaa0000cc880000
def w307 : Nat := 0xffff0055cccc0044
def w308 : Nat := 0x550000ccdd0000
def w309 : Nat := 0xffaacc88ffaa
def w310 : Nat := 0xffff000033330000
def w311 : Nat := 0x50005000500050
def w312 : Nat := 0x50f0f00050f0f0
def w313 : Nat := 0xf0f00000f0f00000
def w314 : Nat := 0x50000000500000
def w315 : Nat := 0xffaa3322f3a23322
def w316 : Nat := 0xffffffaafffaffaa
def w317 : Nat := 0xcc88cc88cc8ccc8c
def w318 : Nat := 0xffff0055ffff0050
def w319 : Nat := 0x3322ffaa3020ffaa
def w320 : Nat := 0x4400440c4c0c4c
def w321 : Nat := 0xffffffffcc880000
def w322 : Nat := 0xccddffffc0d0f0f0
def w323 : Nat := 0x440c0c0c4c
def w324 : Nat := 0xffff0044ffff0c4c
def w325 : Nat := 0xccccccccfcfcfcfc
def w326 : Nat := 0xcccccccc0c0c0c0c
def w327 : Nat := 0xffaa000000000000
def w328 : Nat := 0x50f0f0f0f0f0f0
def w329 : Nat := 0xf3f2f0f0
def w330 : Nat := 0xffffffff0c0c0c08
def w331 : Nat := 0xfcfc0000fcfc0000
def w332 : Nat := 0xfcfcfcfc
def w333 : Nat := 0xfca8fca8fca8fca8
def w334 : Nat := 0xfcfc0054fcfc0054
def w335 : Nat := 0xf3a2f3a2f3a2f3a2
def w336 : Nat := 0xf3a20000f3a20000
def w337 : Nat := 0xf3f70000f3f70000
def w338 : Nat := 0x3377ffff00000000
def w339 : Nat := 0xf0a0f0a0f0a0f0a0
def w340 : Nat := 0xf0f0f0f000000000
def w341 : Nat := 0xcc880000cc88
def w342 : Nat := 0xffff0000cc880000
def w343 : Nat := 0xcc88cc88
def w344 : Nat := 0x3366336633663366
def w345 : Nat := 0xffffffff33330000
def w346 : Nat := 0x3333000033330000
def w347 : Nat := 0xcc88c080cc88c080
def w348 : Nat := 0xccccc0c0ccccc0c0
def w349 : Nat := 0xf0a0ffaaf0a0ffaa
def w350 : Nat := 0xcc88cc88cc880000
def w351 : Nat := 0xcccccccccccc0000
def w352 : Nat := 0xffaaffaaffaa0000
def w353 : Nat := 0xcc88cc880000cc88
def w354 : Nat := 0x3322ffee3322ffee
def w355 : Nat := 0xffee0000ffee0000
def w356 : Nat := 0xffeeffee
def w357 : Nat := 0xf0f4f0f4f0f4f0f4
def w358 : Nat := 0xf0f4f0f4
def w359 : Nat := 0xffffffff00440044
def w360 : Nat := 0xfffffffff0f4f0f4
def w361 : Nat := 0xf0b0f0b0
def w362 : Nat := 0x440044f0f4f0f4
def w363 : Nat := 0x440044ffff0044
def w364 : Nat := 0xffff0000ccdd0000
def w365 : Nat := 0xf0f4f0f0f0f4f0f0
def w366 : Nat := 0xffffffff00440000
def w367 : Nat := 0xc0c00000c0c00000
def w368 : Nat := 0xcccc000000000000
def w369 : Nat := 0xcccccccc00000000
def w370 : Nat := 0xf0a0f0a0f0a0f0a
def w371 : Nat := 0x3333cccc3333cccc
def w372 : Nat := 0xccc80000ccc80000
def w373 : Nat := 0x3332fffa3332fffa
def w374 : Nat := 0xccc8ccc8ccc8ccc8
def w375 : Nat := 0x3332333233323332
def w376 : Nat := 0xcfcecfcecfcecfce
def w377 : Nat := 0xc0c4c0c4c0c4c0c4
def w378 : Nat := 0xf0f50000f0f50000
def w379 : Nat := 0x3333332233333322
def w380 : Nat := 0xccddccccccddcccc
def w381 : Nat := 0xcccc0000cc880000
def w382 : Nat := 0x3333ffff3322ffaa
def w383 : Nat := 0xcccccccccc88cc88
def w384 : Nat := 0x3333333333223322
def w385 : Nat := 0xffff000000550000
def w386 : Nat := 0xccccccccffffcccc
def w387 : Nat := 0xffffffff0f0f0c0c
def w388 : Nat := 0xffaacc88ffaacc88
def w389 : Nat := 0xffffccccf0f0c0c0
def w390 : Nat := 0xffffcccc0f0f0c0c
def w391 : Nat := 0xffffffff0000cccc
def w392 : Nat := 0xffff0000cccc
def w393 : Nat := 0xcc880000
def w394 : Nat := 0xffaa000033220000
def w395 : Nat := 0x3322000033220000
def w396 : Nat := 0xcccd0000cccd0000
def w397 : Nat := 0xcfce0000cfce0000
def w398 : Nat := 0xc08cccc0c08cccc
def w399 : Nat := 0xc4c00440c4c0044
def w400 : Nat := 0xcc88cc88cf8acf8a
def w401 : Nat := 0xffffffaa
def w402 : Nat := 0xffffffff00550000
def w403 : Nat := 0xccccccccffeeffee
def w404 : Nat := 0xffffffaa0f0f0f0a
def w405 : Nat := 0xf0a00000f0a00000
def w406 : Nat := 0xffaa0000
def w407 : Nat := 0xf3f2f0f0f3f2f0f0
def w408 : Nat := 0xffffffff33220000
def w409 : Nat := 0xc0c4ccccc0c4cccc
def w410 : Nat := 0xffffffff0f0a0000
def w411 : Nat := 0xcccccccc0044cccc
def w412 : Nat := 0xc0c0c080c0c0c08
def w413 : Nat := 0xcccccc88
def w414 : Nat := 0xffffffff0f0f0f0a
def w415 : Nat := 0xf0f0f0a0
def w416 : Nat := 0xf0f0f0a
def w417 : Nat := 0xffffffffcccc0044
def w418 : Nat := 0x3333ffbb00000000
def w419 : Nat := 0xcccc0000ccdd0000
def w420 : Nat := 0xcccc0000ffee0000
def w421 : Nat := 0xcccccc88cccc
def w422 : Nat := 0xcc88cc88cccccc88
def w423 : Nat := 0x440044cccc0044
def w424 : Nat := 0x5555555550505050
def w425 : Nat := 0xff00ff00f000f0
def w426 : Nat := 0xc080c080c080c08
def w427 : Nat := 0xffeeffeeffeeffee
def w428 : Nat := 0xffffffffffff0000
def w429 : Nat := 0xfffafffafffafffa
def w430 : Nat := 0xffffffffffaaffaa
def w431 : Nat := 0xf0f0c0c0f0f0c0c
def w432 : Nat := 0xffffcccc
def w433 : Nat := 0x33330000
def w434 : Nat := 0xfffa0000fffa0000
def w435 : Nat := 0xfffafffa
def w436 : Nat := 0xffffffff0f0a0f0a
def w437 : Nat := 0x3333303033333030
def w438 : Nat := 0xffaaf0a0ffaaf0a0
def w439 : Nat := 0xfffff0f0
def w440 : Nat := 0xcfcfcccccfcfcccc
def w441 : Nat := 0xc0c0ccccc0c0cccc
def w442 : Nat := 0xffffffff0f0f0000
def w443 : Nat := 0xffeeccccffeecccc
def w444 : Nat := 0xf0a00000f0a0000
def w445 : Nat := 0xffffffffffaa0000
def w446 : Nat := 0xf0f0f0a0f0f0f0a
def w447 : Nat := 0xccccffeeccccffee
def w448 : Nat := 0xffffffff0000ffaa
def w449 : Nat := 0xffff0000ffaa0000
def w450 : Nat := 0xcccccccc00440044
def w451 : Nat := 0x3333333333330000
def w452 : Nat := 0xffaaffaaffffffaa

def s0_T : Nat := 0x5c5c5c5c5c5c5c5c
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x4,0x8,0x10,0x40]
def s0_QM : List Nat := [0x1,0x2,0x20,0x80]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x2e2e2e2e2e2e2e2e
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
def s1_PM : List Nat := [0x2,0x4,0x8,0x20]
def s1_QM : List Nat := [0x1,0x10,0x40,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x5858585858585858
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x8,0x10,0x40]
def s2_QM : List Nat := [0x1,0x2,0x4,0x20,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w0,w3],[w4,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w5,w0,w2],[w6,w0,w2],[w0,w2,w7],[w8,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [0x10]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x3210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0x7878787878787878
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,5,6],[0,1,2,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x8,0x10,0x20,0x40]
def s3_QM : List Nat := [0x1,0x2,0x4,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_1 : List (List Nat) := [[w5,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w5,w0,w2],[w5,w1,w2],[w5,w2],[w6,w0,w2],[w9,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 2 [0x0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 5 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 5) (nx := s3_x_2) (decHints s3_P 5 [0x43210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x2828282828282828
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x8,0x20]
def s4_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w5,w10],[w11,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w5,w0,w2],[w6,w0,w2],[w10,w0,w1],[w11,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [0x1010]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x3210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x1e1e1e1e1e1e1e1e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x2,0x4,0x8,0x10]
def s5_QM : List Nat := [0x1,0x20,0x40,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_1 : List (List Nat) := [[w12,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w12,w2],[w1,w12,w2],[w12,w2],[w6,w1,w2],[w9,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0x0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 5 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 5) (nx := s5_x_2) (decHints s5_P 5 [0x43210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0x3838383838383838
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,5],[0,1,2,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x8,0x10,0x20]
def s6_QM : List Nat := [0x1,0x2,0x4,0x40,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w1,w13],[w14,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w5,w1,w2],[w9,w1,w2],[w1,w2,w15],[w11,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [0x10]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x3210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x7a7a7a7a7a7a7a7a
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x8,0x10,0x20,0x40]
def s7_QM : List Nat := [0x1,0x4,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w0,w16],[w17,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w5,w0,w2],[w6,w0,w2],[w0,w18,w2],[w19,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [0x10]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x7c7c7c7c7c7c7c7c
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x4,0x8,0x10,0x20,0x40]
def s8_QM : List Nat := [0x1,0x2,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w20,w1],[w21,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w5,w1,w2],[w9,w1,w2],[w10,w1,w2],[w22,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [0x10]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0x5252525252525252
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,4,6],[0,2,3,5,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x10,0x40]
def s9_QM : List Nat := [0x1,0x4,0x8,0x20,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w0,w23],[w24,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w5,w0,w2],[w6,w0,w2],[w0,w2,w7],[w8,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [0x10]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x3210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x6c6c6c6c6c6c6c6c
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,6],[0,1,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x4,0x8,0x20,0x40]
def s10_QM : List Nat := [0x1,0x2,0x10,0x80]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,4]]
def s10_d_1 : List (List Nat) := [[w10,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w10,w0,w1],[w10,w1,w2],[w10,w1],[w11,w0,w1],[w22,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 2 [0x0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 5 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 5) (nx := s10_x_2) (decHints s10_P 5 [0x43210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0xe4e4e4e4e4e4e4e4
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x4,0x20,0x40,0x80]
def s11_QM : List Nat := [0x1,0x2,0x8,0x10]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 0x7272727272727272
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x2,0x10,0x20,0x40]
def s12_QM : List Nat := [0x1,0x4,0x8,0x80]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 0x3636363636363636
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,4,5],[0,3,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x2,0x4,0x10,0x20]
def s13_QM : List Nat := [0x1,0x8,0x40,0x80]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,4]]
def s13_d_1 : List (List Nat) := [[w1,w15]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w0,w1,w15],[w1,w2,w15],[w1,w15],[w11,w1,w2],[w22,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 2 [0x0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 5 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 5) (nx := s13_x_2) (decHints s13_P 5 [0x43210]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0xc5c0c5c0c5c0c5c
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,6,10,11],[0,1,5,7,8,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x4,0x8,0x10,0x40,0x400,0x800]
def s14_QM : List Nat := [0x1,0x2,0x20,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0x0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0x5c805c805c805c80
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,1)]),(0,[(0,0,1)]),(2,[(0,0,2)]),(2,[(2,0,1)]),(1,[(0,0,1)]),(1,[(3,0,1)]),(0,[(2,1,2)]),(2,[(2,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[7,10,11,12,14],[0,1,2,3,4,5,6,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x80,0x400,0x800,0x1000,0x4000]
def s15_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x2000,0x8000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,2,1,3,8,12,10,4,14,16,20,15,22,23,17,18],[19,21,24,25,28,30,5,6,13,26,27,9,42,7,29,31],[32,33,34,35,36,44,45,48,49,52,37,38,39,40,41,43],[46,47,50,51,11,53,54,55,56,57,58,59]]
def s15_d_2 : List (List Nat) := [[w10,w26,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 1 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w28,w10,w1,w25],[w29,w0,w2,w25],[w30,w31,w1,w2],[w32,w10,w1,w25],[w10,w1,w33,w25],[w29,w10,w2,w25],[w10,w26,w2,w25],[w10,w1,w27,w34],[w35,w31,w1,w2],[w31,w10,w1,w27],[w36,w10,w1,w25],[w10,w37,w1,w27],[w10,w1,w38,w25],[w39,w10,w1,w27],[w10,w27,w40,w25],[w41,w10,w27,w25],[w22,w18,w37,w25],[w42,w0,w2,w25],[w0,w18,w37,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 1) (nx := s15_x_2) (decHints s15_P 6 [0x440554]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 19 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w43,w0,w1,w2,w25],[w28,w0,w1,w2,w25],[w44,w0,w1,w2,w25],[w45,w0,w1,w2,w25],[w5,w10,w1,w2,w25],[w5,w46,w1,w2,w25],[w5,w0,w37,w2,w25],[w47,w0,w1,w2,w25],[w48,w0,w1,w2,w25],[w31,w0,w1,w2,w25],[w10,w46,w1,w2,w25],[w30,w10,w1,w2,w25],[w10,w0,w1,w27,w25],[w43,w10,w1,w2,w25],[w47,w10,w1,w2,w25],[w48,w10,w1,w2,w25],[w10,w1,w2,w25,w34],[w35,w10,w1,w2,w25],[w31,w10,w1,w2,w25],[w10,w37,w1,w2,w25],[w39,w10,w1,w2,w25],[w10,w1,w27,w25],[w22,w18,w1,w25],[w22,w37,w1,w2,w25],[w39,w22,w1,w2,w25],[w49,w0,w1,w2,w25],[w32,w0,w1,w2,w25],[w0,w50,w1,w2,w25],[w0,w1,w33,w2,w25],[w51,w0,w1,w2,w25],[w0,w52,w1,w2,w25],[w53,w0,w1,w2,w25],[w0,w18,w37,w2,w25],[w0,w18,w1,w27,w25],[w54,w0,w1,w2,w25],[w36,w0,w1,w2,w25],[w0,w37,w1,w27,w2],[w55,w0,w37,w1,w2],[w56,w0,w1,w2,w25],[w0,w1,w38,w2,w25],[w39,w0,w1,w27,w2],[w57,w0,w1,w2,w25],[w0,w27,w2,w40,w25],[w41,w0,w1,w2,w25],[w41,w0,w27,w2,w25],[w41,w0,w2,w25],[w58,w0,w1,w2,w25],[w0,w59,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 19) (nx := s15_x_3) (decHints s15_P 108 [0xc10cb12bb5005107,0x13189000b080db22,0xb0b3b442c10bb754,0x1b06ba01a9015b44,0x46b5b118b47b02b4,0x1e7008b2b4fb4eb,0x3c2900b069b0c9b0,0x2b1b2ab2ab09b62,0xfb26eb628b67b2ab,0x66]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 48 = s15_d_4.length := by decide +kernel
def s15_d_5 : List (List Nat) := [[w5,w0,w1,w2,w25],[w10,w0,w1,w2,w25],[w10,w1,w2,w25],[w22,w1,w2,w25],[w46,w0,w1,w2,w25],[w30,w0,w1,w2,w25],[w0,w18,w1,w2,w25],[w0,w37,w1,w2,w25],[w39,w0,w1,w2,w25],[w0,w1,w27,w2,w25],[w55,w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 48) (nx := s15_x_4) (decHints s15_P 241 [0xe20b338db0052122,0x50024bbb213b1910,0x14196b33a015b22,0x7b4012b11b1010e,0xb3c9bfb010eb448b,0xe06c045c44c42e0a,0x1e07c01e10103e11,0x228131e00c9c0c8c,0xe11b13b110d00afc,0x12d0031d22313130,0x70013d150e1312b1,0xe04d331c02007c0,0xc24b15d180bc2ac2,0x26d001c23cbcb8c4,0xd113dccc230e2ac2,0xd39c5c228d003237,0xb1ad1a3ec0e23629,0xddcd2bd21c006c07,0x32e03eccc0bc2ed,0xc2e0300f223fd113,0xe033d]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 11 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 11) (nx := s15_x_5) (decHints s15_P 26 [0x3b190b1008db1225,0x1b06b2a25b2004b1,0x0]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 0x5c805c805c805c8
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,6,7,8,10],[0,1,2,4,5,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x8,0x40,0x80,0x100,0x400]
def s16_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x4e0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 0x37c837c837c837c8
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,8,9,10,12,13],[0,1,2,4,5,11,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x8,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000]
def s17_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x800,0x4000,0x8000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x6e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 0x2e802e802e802e80
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(1,[(2,0,2)]),(2,[(2,0,1)]),(1,[(0,0,1)]),(0,[(0,0,2)]),(2,[(0,0,1)]),(0,[(2,0,2)]),(0,[(2,0,1)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[7,9,10,11,13],[0,1,2,3,4,5,6,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x80,0x200,0x400,0x800,0x2000]
def s18_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x1000,0x4000,0x8000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,0,2,3,9,12,5,4,14,16,18,20,22,13,17,21],[15,27,28,29,6,8,7,19,23,24,25,26,30,37,11,33],[34,35,39,40,41,48,31,32,10,36,38,42,43,44,45,46],[47,49,50,51,52,53,54,55,56,57,58,59]]
def s18_d_2 : List (List Nat) := [[w60,w18,w37]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 1 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w8,w5,w46,w25],[w5,w46,w37,w2],[w47,w0,w18,w25],[w49,w0,w18,w25],[w46,w0,w18,w37],[w0,w18,w50,w25],[w30,w0,w18,w37],[w61,w1,w2,w25],[w55,w53,w0,w1],[w41,w0,w18,w25],[w0,w18,w59,w25],[w61,w18,w1,w25],[w60,w18,w1,w25],[w0,w18,w37,w62],[w63,w53,w0,w1],[w53,w0,w18,w37],[w18,w37,w64,w25],[w54,w18,w37,w25],[w65,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 1) (nx := s18_x_2) (decHints s18_P 6 [0x455440]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 19 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w43,w0,w1,w2,w25],[w28,w0,w1,w2,w25],[w44,w0,w1,w2,w25],[w45,w0,w1,w2,w25],[w5,w46,w1,w2,w25],[w8,w5,w0,w25],[w5,w0,w37,w2,w25],[w47,w0,w1,w2,w25],[w48,w0,w1,w2,w25],[w31,w0,w1,w2,w25],[w10,w46,w1,w2,w25],[w10,w0,w18,w1,w25],[w10,w0,w1,w27,w25],[w49,w0,w1,w2,w25],[w32,w0,w1,w2,w25],[w46,w0,w18,w1,w25],[w8,w46,w0,w1,w25],[w46,w0,w37,w1,w2],[w39,w46,w0,w1,w2],[w0,w50,w1,w2,w25],[w0,w1,w33,w2,w25],[w30,w0,w18,w1,w25],[w30,w8,w0,w1,w25],[w30,w0,w37,w1,w2],[w51,w0,w1,w2,w25],[w0,w52,w1,w2,w25],[w53,w0,w1,w2,w25],[w0,w18,w37,w2,w25],[w0,w18,w1,w27,w25],[w55,w0,w18,w1,w25],[w43,w0,w18,w1,w25],[w51,w0,w18,w1,w25],[w0,w52,w18,w1,w25],[w0,w18,w1,w25,w62],[w63,w0,w18,w1,w25],[w53,w0,w18,w1,w25],[w0,w18,w37,w25],[w37,w1,w64,w2,w25],[w54,w0,w1,w2,w25],[w54,w37,w1,w2,w25],[w54,w1,w2,w25],[w36,w0,w1,w2,w25],[w56,w0,w1,w2,w25],[w0,w1,w38,w2,w25],[w57,w0,w1,w2,w25],[w41,w0,w1,w2,w25],[w58,w0,w1,w2,w25],[w0,w59,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 19) (nx := s18_x_3) (decHints s18_P 108 [0x29b5001e72b50627,0x5b2bb800ab18112b,0x23b692b05945b02,0xcb23c01a626a63b,0x80b1b004b013140b,0x4eb4bdb43c4107bb,0xb46b0c010c1b01fb,0x6006bfb11a948b47,0x1b11c24b1668b27b]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 48 = s18_d_4.length := by decide +kernel
def s18_d_5 : List (List Nat) := [[w5,w0,w1,w2,w25],[w10,w0,w1,w2,w25],[w46,w0,w1,w2,w25],[w30,w0,w1,w2,w25],[w0,w18,w1,w2,w25],[w0,w18,w1,w25],[w8,w0,w1,w25],[w0,w37,w1,w2,w25],[w39,w0,w1,w2,w25],[w0,w1,w27,w2,w25],[w55,w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 48) (nx := s18_x_4) (decHints s18_P 234 [0xe05b3382b1150200,0x5110a3b70e02920,0xe1bb24b330b12cb0,0x8231eb1db21b20,0xe21b29220c110bfb,0x3abab1c8b7b6b230,0x360e2cc113bc0032,0xc25dc336c5c4c0e2,0x32c1011411db402e,0x19c18c07c02e1fc3,0x44c46b42e041d40d,0xe0ac05d4d3d2d0e1,0x7b1e03b01e105e11,0x7d26d281e09b5c9b,0x12c036c8b0a29d8d,0x3031e0ac7c0e0ad1,0x31c00cd11303bd22,0xc1eb2dd20b0e0300,0x23132e1318c0ed02,0x19c0e1300f003fd2,0xe13]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 11 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 11) (nx := s18_x_5) (decHints s18_P 26 [0xb925b282112b2005,0x1b14b00b0cb0a113,0x1]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 0x37fa37fa37fa37fa
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
def s19_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,8,9,10,12,13],[0,2,11,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000]
def s19_QM : List Nat := [0x1,0x4,0x800,0x4000,0x8000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x4e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 0x775c775c775c775c
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,1,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,6,8,9,10,12,13,14],[0,1,5,7,11,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x4,0x8,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s20_QM : List Nat := [0x1,0x2,0x20,0x80,0x800,0x8000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,4,3,5,6]]
def s20_d_3 : List (List Nat) := [[w0,w1,w66,w67],[w68,w1,w25,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w25,w66],[w39,w0,w1,w2,w25],[w0,w1,w25,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 9 [0x2345423]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 3 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 3) (nx := s20_x_4) (decHints s20_P 17 [0x25321e01e11e01e1,0xe0600]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 0x37cc37cc37cc37cc
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,6,7,8,9,10,12,13],[0,1,4,5,11,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x4,0x8,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000]
def s21_QM : List Nat := [0x1,0x2,0x10,0x20,0x800,0x4000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0xae0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 0x5f2e5f2e5f2e5f2e
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,1,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,8,9,10,11,12,14],[0,4,6,7,13,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x2,0x4,0x8,0x20,0x100,0x200,0x400,0x800,0x1000,0x4000]
def s22_QM : List Nat := [0x1,0x10,0x40,0x80,0x2000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,4,3,5,6]]
def s22_d_3 : List (List Nat) := [[w0,w2,w69,w66],[w0,w70,w25,w66]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 2 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w0,w1,w2,w25,w69],[w30,w0,w1,w2,w25],[w0,w2,w25,w66]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 2) (nx := s22_x_3) (decHints s22_P 9 [0x114542233]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 3 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 3) (nx := s22_x_4) (decHints s22_P 17 [0x6111e025321e01e1,0x1e00e1]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 0x7ac07ac07ac07ac0
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,1)]),(0,[(0,0,1)]),(2,[(0,0,2)]),(1,[(0,0,2)]),(3,[(0,0,1)]),(3,[(3,0,1)]),(0,[(0,1,2)]),(2,[(3,0,2)]),(1,[(3,0,2)]),(0,[(3,1,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[6,7,9,11,12,13,14],[0,1,2,3,4,5,8,10,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000]
def s23_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x100,0x400,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 14 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3,6,8,7,10,9,14,19,21,23,11,15,16],[17,18,27,20,22,25,28,5,4,24,26,41,29,33,34,35],[36,37,38,39,43,44,49,30,31,32,12,40,42,45,46,47],[48,13,50,51,52,53]]
def s23_d_3 : List (List Nat) := [[w28,w0,w18,w25],[w45,w46,w1,w2],[w71,w0,w2,w25],[w31,w46,w1,w2],[w32,w0,w18,w25],[w46,w0,w18,w27],[w32,w46,w18,w25],[w32,w46,w1,w27],[w53,w46,w1,w2],[w46,w18,w1,w27],[w53,w46,w18,w2],[w46,w18,w27],[w72,w2,w25],[w36,w0,w18,w25],[w53,w0,w18,w27],[w73,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 12 [0x544564405514]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 16 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w43,w0,w1,w2,w25],[w28,w0,w1,w2,w25],[w44,w0,w1,w2,w25],[w45,w0,w1,w2,w25],[w5,w46,w1,w2,w25],[w5,w0,w18,w2,w25],[w47,w0,w1,w2,w25],[w48,w0,w1,w2,w25],[w31,w0,w1,w2,w25],[w10,w46,w1,w2,w25],[w49,w0,w1,w2,w25],[w32,w0,w1,w2,w25],[w46,w0,w18,w2,w25],[w19,w46,w0,w2,w25],[w46,w0,w1,w27,w2],[w44,w46,w1,w2,w25],[w49,w46,w1,w2,w25],[w48,w46,w1,w2,w25],[w32,w46,w1,w2,w25],[w46,w18,w1,w2,w25],[w46,w18,w2,w25],[w19,w46,w2,w25],[w46,w1,w27,w2],[w74,w18,w1,w2,w25],[w74,w18,w2,w25],[w19,w74,w2,w25],[w51,w0,w1,w2,w25],[w0,w52,w1,w2,w25],[w53,w0,w1,w2,w25],[w0,w18,w37,w2,w25],[w0,w18,w1,w27,w25],[w43,w0,w18,w2,w25],[w51,w0,w18,w2,w25],[w0,w52,w18,w2,w25],[w53,w0,w18,w2,w25],[w0,w18,w27,w25],[w54,w0,w1,w2,w25],[w36,w0,w1,w2,w25],[w57,w0,w1,w2,w25],[w41,w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 16) (nx := s23_x_3) (decHints s23_P 141 [0x911cb3b003b30912,0xb03015b05b4b20db,0xcb3ba318a5566b16,0x49b00b8b0365b430,0x76eb744558b61b0e,0x3366884460e466ab,0x2b0066ab61b440b6,0x88fb82b7782b62e5,0x1b7b009b1214852b,0xbeb1277b521db920,0x11bb72277ab7a55b,0x7b11c3]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 40 = s23_d_4.length := by decide +kernel
def s23_d_5 : List (List Nat) := [[w5,w0,w1,w2,w25],[w10,w0,w1,w2,w25],[w46,w0,w1,w2,w25],[w46,w1,w2,w25],[w74,w1,w2,w25],[w0,w18,w1,w2,w25],[w0,w18,w2,w25],[w19,w0,w2,w25],[w0,w37,w1,w2,w25],[w0,w1,w27,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 40) (nx := s23_x_4) (decHints s23_P 223 [0x25b004b3b1192322,0x11cb22a36bdb330e,0xe19b000b138b229,0xbeb224b001131b3,0x3631b3436b03ab11,0xc0bb407bfb3030e0,0x2c030ec66dccc441,0xe05c042e04c4643c,0xbfc2b7c6c0307e31,0x1522a30d395e08c2,0x11d000c12116c2c5,0x52d1ac2729c2120e,0x7c5753cfb52e153d,0x21e1bc15d774d121,0x84c7b1e11e21213e,0xe037d34b1e18c86d,0x20e029c028d110c1,0x20c005c0bb39d30b,0x1e010011bc1ac2ad,0x1]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 10 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 10) (nx := s23_x_5) (decHints s23_P 28 [0x3005b4b3113b3229,0xb2009b0b2118ba6b,0x1001]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 0x7a587a587a587a58
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false) := mkSlice (w := 1) s24_B s12_B s12_L (by decide +kernel)
def s24_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x3333333333333333,3,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(2,0,1)]),(0,[(2,0,1)]),(0,[(1,1,2)]),(1,[(3,1,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,4,6,9,11,12,13,14],[0,1,2,5,7,8,10,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x8,0x10,0x40,0x200,0x800,0x1000,0x2000,0x4000]
def s24_QM : List Nat := [0x1,0x2,0x4,0x20,0x80,0x100,0x400,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,2,3,8,9,10,11,1,4,5,6,7,12,13,14]]
def s24_d_1 : List (List Nat) := [[w75,w3],[w76,w16],[w0,w77]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_1 : LevelN true s24_T 1 s24_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 0) rfl rfl (by decide +kernel)
def s24_x_1 := toC16 s24_d_1
theorem s24_n_1 : 3 = s24_d_1.length := rfl
def s24_d_2 : List (List Nat) := [[w78,w0,w3],[w0,w16,w66],[w79,w0,w3],[w80,w0,w16]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 3) (nx := s24_x_1) (decHints s24_P 6 [0x545343]) s24_cfg s24_l_1 s24_n_1 rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 4 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[w0,w1,w3,w25],[w0,w1,w16,w25],[w6,w0,w3,w25],[w6,w0,w16,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 4) (nx := s24_x_2) (decHints s24_P 4 [0x6543]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 4 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w5,w0,w2,w25],[w6,w0,w1,w2,w25],[w6,w0,w2,w25],[w10,w0,w1,w2,w25],[w11,w0,w1,w2,w25],[w0,w1,w2,w7,w25],[w19,w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 4) (nx := s24_x_3) (decHints s24_P 23 [0x5119817043221121,0xba22896]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 7 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 7) (nx := s24_x_4) (decHints s24_P 23 [0x71e021b26154231,0x4e07003b12b1]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 0xfa40fa40fa40fa40
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[6,9,11,12,13,14,15],[0,1,2,3,4,5,7,8,10])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x40,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def s25_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x80,0x100,0x400]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 0x5a785a785a785a78
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,5,6,9,11,12,14],[0,1,2,7,8,10,13,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x8,0x10,0x20,0x40,0x200,0x800,0x1000,0x4000]
def s26_QM : List Nat := [0x1,0x2,0x4,0x80,0x100,0x400,0x2000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x6e0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 0x5f285f285f285f28
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s27_B s13_B s13_L (by decide +kernel)
def s27_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,5,8,9,10,11,12,14],[0,1,2,4,6,7,13,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x8,0x20,0x100,0x200,0x400,0x800,0x1000,0x4000]
def s27_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x80,0x2000,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 4 4 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3]]
def s27_d_5 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 14 [0x1e11e01e131231e2,0x7e0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 0x1ef01ef01ef01ef0
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s28_B s5_B s5_L (by decide +kernel)
def s28_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,5,6,7,9,10,11,12],[0,1,2,3,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000]
def s28_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x2000,0x4000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x6e0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 0x7ca07ca07ca07ca0
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s29_B s10_B s10_L (by decide +kernel)
def s29_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,1)]),(0,[(0,0,1)]),(2,[(0,0,1)]),(0,[(0,0,2)]),(3,[(0,0,2)]),(3,[(3,0,2)]),(1,[(0,1,2)]),(2,[(3,0,1)]),(0,[(3,0,2)]),(1,[(3,1,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[5,7,10,11,12,13,14],[0,1,2,3,4,6,8,9,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x20,0x80,0x400,0x800,0x1000,0x2000,0x4000]
def s29_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 14 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3,6,8,7,10,9,14,16,18,21,11,15,17],[19,22,23,24,20,28,4,5,25,26,29,41,27,31,32,33],[34,35,36,37,43,46,51,30,12,38,39,40,42,44,45,47],[48,49,50,13,52,53]]
def s29_d_3 : List (List Nat) := [[w28,w10,w1,w25],[w45,w0,w37,w2],[w31,w0,w37,w2],[w32,w10,w1,w25],[w10,w0,w37,w27],[w31,w10,w37,w2],[w31,w10,w1,w27],[w36,w10,w1,w25],[w10,w37,w1,w27],[w36,w10,w37,w25],[w10,w37,w27],[w81,w2,w25],[w82,w0,w2,w25],[w83,w1,w2,w25],[w53,w0,w37,w2],[w36,w0,w37,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 12 [0x544564415504]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 16 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w43,w0,w1,w2,w25],[w28,w0,w1,w2,w25],[w44,w0,w1,w2,w25],[w45,w0,w1,w2,w25],[w5,w10,w1,w2,w25],[w5,w0,w37,w2,w25],[w47,w0,w1,w2,w25],[w48,w0,w1,w2,w25],[w31,w0,w1,w2,w25],[w10,w46,w1,w2,w25],[w10,w0,w37,w2,w25],[w78,w10,w0,w2,w25],[w10,w0,w1,w27,w25],[w43,w10,w1,w2,w25],[w47,w10,w1,w2,w25],[w48,w10,w1,w2,w25],[w31,w10,w1,w2,w25],[w10,w37,w1,w2,w25],[w10,w37,w2,w25],[w78,w10,w2,w25],[w10,w1,w27,w25],[w22,w37,w1,w2,w25],[w22,w37,w2,w25],[w78,w22,w2,w25],[w49,w0,w1,w2,w25],[w32,w0,w1,w2,w25],[w51,w0,w1,w2,w25],[w0,w52,w1,w2,w25],[w53,w0,w1,w2,w25],[w0,w18,w37,w2,w25],[w54,w0,w1,w2,w25],[w36,w0,w1,w2,w25],[w0,w37,w1,w27,w2],[w44,w0,w37,w2,w25],[w54,w0,w37,w2,w25],[w0,w52,w37,w2,w25],[w36,w0,w37,w2,w25],[w0,w37,w27,w2],[w57,w0,w1,w2,w25],[w41,w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 16) (nx := s29_x_3) (decHints s29_P 141 [0x3b00bb9113b02931,0xb565a04b00a131cb,0x364b431bb90b3080,0x6556b0e41b19b5b1,0x2e4668b67447b75b,0xb66b449b63366886,0x82b5560e52b11668,0x214852b88db82b77,0x201ab0ab01c34beb,0xab520cb3b216b1b0,0x778b70b55fb7b027,0xfb722]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 40 = s29_d_4.length := by decide +kernel
def s29_d_5 : List (List Nat) := [[w5,w0,w1,w2,w25],[w10,w0,w1,w2,w25],[w10,w1,w2,w25],[w22,w1,w2,w25],[w46,w0,w1,w2,w25],[w0,w18,w1,w2,w25],[w0,w37,w1,w2,w25],[w0,w37,w2,w25],[w78,w0,w2,w25],[w0,w1,w27,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 40) (nx := s29_x_4) (decHints s29_P 221 [0xe24b00a3b1192322,0x1125bbb2cb330b30,0x30b6b001b139b229,0xb413637b3130e134,0xb131ab441c1ebdb8,0x4643c2c42e1cc66f,0xe31313e31e15c14c,0x8c2bdc2b7c6c1e11,0xfc111bec22a001e1,0x30d390030e037b03,0xc20e11d000c121e1,0x6c2c5225b32d3a29,0x729c023d110c0050,0x55d54d0ac2020e02,0x76d52e07c5753c8b,0x7e21e0bc00207d7,0xb5e08c88d84cdb02,0xd20c115c1eb39d31,0x11e011e0bc0ac2a]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 10 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 10) (nx := s29_x_5) (decHints s29_P 28 [0xb4b311a3b3229,0xb6b2001b9b2115b3,0x1007]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 0xfe10fe10fe10fe10
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s30_B s11_B s11_L (by decide +kernel)
def s30_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,9,10,11,12,13,14,15],[0,1,2,3,5,6,7,8])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x10,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x40,0x80,0x100]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0x0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 0x7c387c387c387c38
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s31_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s31_B s11_B s11_L (by decide +kernel)
def s31_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,3,[0,2,3],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(3,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(1,[(3,0,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,4,5,10,11,12,13,14],[0,1,2,6,7,8,9,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x8,0x10,0x20,0x400,0x800,0x1000,0x2000,0x4000]
def s31_QM : List Nat := [0x1,0x2,0x4,0x40,0x80,0x100,0x200,0x8000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,2,3,8,9,10,11,1,4,5,6,7,12,13,14]]
def s31_d_1 : List (List Nat) := [[w84,w13],[w20,w85],[w86,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_1 : LevelN true s31_T 1 s31_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 0) rfl rfl (by decide +kernel)
def s31_x_1 := toC16 s31_d_1
theorem s31_n_1 : 3 = s31_d_1.length := rfl
def s31_d_2 : List (List Nat) := [[w74,w1,w13],[w20,w1,w69],[w87,w1,w13],[w88,w20,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_2 : LevelN true s31_T 2 s31_d_2 := levelStep_fast (nl := 3) (nx := s31_x_1) (decHints s31_P 6 [0x455343]) s31_cfg s31_l_1 s31_n_1 rfl (by decide +kernel)
def s31_x_2 := toC16 s31_d_2
theorem s31_n_2 : 4 = s31_d_2.length := rfl
def s31_d_3 : List (List Nat) := [[w0,w1,w13,w25],[w0,w20,w1,w25],[w9,w1,w13,w25],[w9,w20,w1,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 4) (nx := s31_x_2) (decHints s31_P 4 [0x6543]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 4 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w5,w1,w2,w25],[w9,w0,w1,w2,w25],[w9,w1,w2,w25],[w0,w1,w2,w15,w25],[w22,w0,w1,w2,w25],[w0,w18,w1,w2,w25],[w8,w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 4) (nx := s31_x_3) (decHints s31_P 23 [0x5129827043112212,0xba11896]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 7 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 7) (nx := s31_x_4) (decHints s31_P 24 [0xe07001b262541132,0x2e071e013b12b0]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 0xfc20fc20fc20fc20
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[5,10,11,12,13,14,15],[0,1,2,3,4,6,7,8,9])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x20,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s32_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x80,0x100,0x200]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_3 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 0x3c783c783c783c78
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
def s33_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[3,4,5,6,10,11,12,13],[0,1,2,7,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x8,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000]
def s33_QM : List Nat := [0x1,0x2,0x4,0x80,0x100,0x200,0x4000,0x8000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w0,w1,w2,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x6e0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 0xc5cc0800c5cc080
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xff00ff00ff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) s34_B s15_B s15_L (by decide +kernel)
def s34_Z : List SliceD := [(0xff00ff00ff00ff,7,[0,1,2,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[7,14,15,18,19,20,22,26,27],[0,1,2,3,4,5,6,8,9,10,11,12,13,16,17,21,23,24,25,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x80,0x4000,0x8000,0x40000,0x80000,0x100000,0x400000,0x4000000,0x8000000]
def s34_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x20000,0x200000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_7 : List (List Nat) := [[w0,w1,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x1ffe0]) s34_cfg (LevelN_nil true s34_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 0x33770c5c33770c5c
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s35_B s20_B s20_L (by decide +kernel)
def s35_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,4,6,10,11,16,17,18,20,21,22,24,25,28,29],[0,1,5,7,8,9,12,13,14,15,19,23,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x4,0x8,0x10,0x40,0x400,0x800,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x10000000,0x20000000]
def s35_QM : List Nat := [0x1,0x2,0x20,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x4000000,0x8000000,0x40000000,0x80000000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_6 : List (List Nat) := [[w0,w1,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x1dfe0]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T : Nat := 0x77aa5c8077aa5c80
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xffff0000ffff,7,[0,1,2,3],false) := mkSlice (w := 0) s36_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false) := mkSlice (w := 0) s36_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s36_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false) := mkSlice (w := 4) s36_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s36_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s36_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s36_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (0xaa00aa00aa00aa00,4,[1,2,4],false) := mkSlice (w := 9) s36_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_8 : SliceProp true s36_R s36_T (0xcccc0000cccc,4,[0,2,3],false) := mkSlice (w := 2) s36_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_9 : SliceProp true s36_R s36_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false) := mkSlice (w := 2) s36_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_10 : SliceProp true s36_R s36_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false) := mkSlice (w := 1) s36_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_11 : SliceProp true s36_R s36_T (0xaaaa0000aaaa,4,[1,2,3],false) := mkSlice (w := 1) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_12 : SliceProp true s36_R s36_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_13 : SliceProp true s36_R s36_T (0x8888888888888888,4,[2,3,4],false) := mkSlice (w := 3) s36_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_14 : SliceProp true s36_R s36_T (0xf000f000f000f00,4,[0,1,4],false) := mkSlice (w := 8) s36_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_15 : SliceProp true s36_R s36_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false) := mkSlice (w := 5) s36_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_16 : SliceProp true s36_R s36_T (0x3030303030303030,3,[0,3,4],false) := mkSlice (w := 4) s36_B s11_B s11_L (by decide +kernel)
def s36_Z : List SliceD := [(0xffff0000ffff,7,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xcccc0000cccc,4,[0,2,3],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xaaaa0000aaaa,4,[1,2,3],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x8888888888888888,4,[2,3,4],false),(0xf000f000f000f00,4,[0,1,4],false),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false),(0x3030303030303030,3,[0,3,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_16
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(1,[(0,0,1)]),(0,[(0,0,1),(0,1,3)]),(0,[(0,0,1)]),(1,[(0,0,2)]),(0,[(0,0,3)]),(13,[(1,0,2)]),(0,[(0,1,3)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[7,10,11,12,14,17,19,21,23,24,25,26,28,29,30],[0,1,2,3,4,5,6,8,9,13,15,16,18,20,22,27,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x80,0x400,0x800,0x1000,0x4000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s36_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x2000,0x8000,0x10000,0x40000,0x100000,0x400000,0x8000000,0x80000000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 24 24 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[5,2,4,7,8,6,0,1,9,13,3,12,16,23,24,25],[10,14,26,27,19,28,20,11,18,17,21,22,15,29,30]]
def s36_d_5 : List (List Nat) := [[w90,w44,w0,w1,w25,w89],[w91,w54,w0,w2,w25,w89],[w54,w0,w1,w25,w89,w92],[w90,w54,w0,w1,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 6 [0x40c0b640]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 4 = s36_d_5.length := rfl
def s36_d_6 : List (List Nat) := [[w44,w0,w1,w2,w25,w89],[w5,w0,w37,w2,w25,w89],[w0,w1,w93,w2,w25,w89],[w0,w1,w93,w2,w89],[w6,w0,w37,w2,w25,w89],[w54,w0,w37,w1,w2,w25,w89],[w54,w0,w1,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 4) (nx := s36_x_5) (decHints s36_P 163 [0x3650b6357aa75535,0x8520e12003b1b593,0x51c332552595115,0x11e31315db1b5db0,0x446007aa742e0212,0x391e03430e483386,0x8049e03434383839,0x6b80e030507e41e,0xe4008833220400e1,0x12215590e5010121,0xb0b600911307aa7,0x8b7b4b91e3556]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 7 = s36_d_6.length := rfl
def s36_d_7 : List (List Nat) := [[w5,w0,w1,w2,w25,w89],[w6,w0,w1,w2,w25,w89],[w46,w0,w1,w2,w25,w89],[w0,w37,w1,w2,w25,w89],[w78,w0,w1,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 7) (nx := s36_x_6) (decHints s36_P 304 [0x3b578a5a9751e202,0x640b50b965991513,0xb50eb5905be201e2,0xb33809b590590504,0x239b344eb89b1b41,0x7700a0aa00701e20,0x608b7b0010111e0,0x81e0ee20260e04,0x434e48338045e0ab,0x370e303033b30e13,0x30b0e36312173a3a,0xbbb95b2e23e15e26,0x5b1e1cbfb9cb1e15,0x3b51e1cbbb5bfbbb,0x5ab004b5253c2c23,0xe132b3492e131b38,0xb6510178a5a1b750,0x6b0506b5640b50b2,0x41e102b52b0503e1,0x20e01e142b82b1b,0x170a0a0700e1902,0x381e09060e040601,0x11e08034341e138,0xe13e41e1041e02e1,0x1]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_x_7 := toC16 s36_d_7
theorem s36_n_7 : 5 = s36_d_7.length := rfl
def s36_d_8 : List (List Nat) := [[w0,w1,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_8 : LevelN true s36_T 8 s36_d_8 := levelStep_fast (nl := 5) (nx := s36_x_7) (decHints s36_P 24 [0xe62117b1e724b23b,0x1e71e6ab118b1e71,0x7e6]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 9 := lowSearch s36_B s36_l_8 (by decide +kernel)

def s37_T : Nat := 0x37facc0037facc00
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,16,20),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false) := mkSlice (w := 0) s37_B s23_B s23_L (by decide +kernel)
def s37_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[10,11,14,15,17,19,20,21,22,23,24,25,26,28,29],[0,1,2,3,4,5,6,7,8,9,12,13,16,18,27,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000]
def s37_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x1000,0x2000,0x10000,0x40000,0x8000000,0x40000000,0x80000000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_7 : List (List Nat) := [[w0,w1,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [0x21fe0]) s37_cfg (LevelN_nil true s37_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 8 := lowSearch s37_B s37_l_7 (by decide +kernel)

def s38_T : Nat := 0x37fa05c837fa05c8
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s38_B s24_B s24_L (by decide +kernel)
def s38_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[3,6,7,8,10,17,19,20,21,22,23,24,25,26,28,29],[0,1,2,4,5,9,11,12,13,14,15,16,18,27,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x8,0x40,0x80,0x100,0x400,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000]
def s38_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x8000000,0x40000000,0x80000000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_6 : List (List Nat) := [[w0,w1,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x1dfe0]) s38_cfg (LevelN_nil true s38_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 7 := lowSearch s38_B s38_l_6 (by decide +kernel)

def s39_T : Nat := 0xfffa0400fffa0400
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,10,14),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s39_B s25_B s25_L (by decide +kernel)
def s39_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[10,17,19,20,21,22,23,24,25,26,27,28,29,30,31],[0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,18])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x400,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s39_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_4 : List (List Nat) := [[w0,w1,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 1 [0x0]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 0x5fa37c805fa37c8
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s40_B s17_B s17_L (by decide +kernel)
def s40_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[3,6,7,8,9,10,12,13,17,19,20,21,22,23,24,26],[0,1,2,4,5,11,14,15,16,18,25,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x8,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x4000000]
def s40_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x800,0x4000,0x8000,0x10000,0x40000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_5 : List (List Nat) := [[w0,w1,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [0x7e0]) s40_cfg (LevelN_nil true s40_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T : Nat := 0x5ff02e805ff02e80
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xffff0000ffff,7,[0,1,2,3],false) := mkSlice (w := 0) s41_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (0x3333333333333333,7,[0,2,3,4],false) := mkSlice (w := 0) s41_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false) := mkSlice (w := 4) s41_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_3 : SliceProp true s41_R s41_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s41_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_4 : SliceProp true s41_R s41_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s41_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_5 : SliceProp true s41_R s41_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s41_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_6 : SliceProp true s41_R s41_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s41_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_7 : SliceProp true s41_R s41_T (0x3300330033003300,4,[0,2,4],false) := mkSlice (w := 8) s41_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_8 : SliceProp true s41_R s41_T (0x3030303030303030,4,[0,3,4],false) := mkSlice (w := 4) s41_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_9 : SliceProp true s41_R s41_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false) := mkSlice (w := 5) s41_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_10 : SliceProp true s41_R s41_T (0xaaaa0000aaaa,4,[1,2,3],false) := mkSlice (w := 1) s41_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_11 : SliceProp true s41_R s41_T (0x2222222222222222,4,[2,3,4],false) := mkSlice (w := 1) s41_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_12 : SliceProp true s41_R s41_T (0xf0f00000f0f0,4,[0,1,3],false) := mkSlice (w := 4) s41_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_13 : SliceProp true s41_R s41_T (0x3333000033330000,4,[0,2,3],false) := mkSlice (w := 16) s41_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_14 : SliceProp true s41_R s41_T (0xf000f000f000f000,4,[0,1,4],false) := mkSlice (w := 12) s41_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_15 : SliceProp true s41_R s41_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],false) := mkSlice (w := 6) s41_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_16 : SliceProp true s41_R s41_T (0x4444444444444444,3,[2,3,4],false) := mkSlice (w := 2) s41_B s11_B s11_L (by decide +kernel)
def s41_Z : List SliceD := [(0xffff0000ffff,7,[0,1,2,3],false),(0x3333333333333333,7,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0x3300330033003300,4,[0,2,4],false),(0x3030303030303030,4,[0,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xaaaa0000aaaa,4,[1,2,3],false),(0x2222222222222222,4,[2,3,4],false),(0xf0f00000f0f0,4,[0,1,3],false),(0x3333000033330000,4,[0,2,3],false),(0xf000f000f000f000,4,[0,1,4],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false),(0x4444444444444444,3,[2,3,4],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_16
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(1,[(0,0,1)]),(0,[(0,0,2),(0,0,3)]),(0,[(0,0,2)]),(9,[(1,0,2)]),(0,[(0,0,3)]),(1,[(0,1,2)]),(0,[(0,2,3)])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[7,9,10,11,13,20,21,22,23,24,25,26,27,28,30],[0,1,2,3,4,5,6,8,12,14,15,16,17,18,19,29,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x80,0x200,0x400,0x800,0x2000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000]
def s41_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x20000000,0x80000000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 24 24 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[5,2,3,9,10,6,0,1,7,4,11,14,13,8,16,21],[24,25,12,26,27,19,28,22,18,17,23,20,15,29,30]]
def s41_d_5 : List (List Nat) := [[w91,w48,w0,w2,w25,w89],[w94,w32,w1,w2,w25,w89],[w32,w0,w2,w25,w89,w95],[w91,w32,w0,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 6 [0x40c1b640]) s41_cfg (LevelN_nil true s41_T 4) rfl rfl (by decide +kernel)
def s41_x_5 := toC16 s41_d_5
theorem s41_n_5 : 4 = s41_d_5.length := rfl
def s41_d_6 : List (List Nat) := [[w48,w0,w1,w2,w25,w89],[w10,w46,w1,w2,w25,w89],[w0,w96,w1,w2,w25,w89],[w0,w96,w1,w2,w89],[w22,w46,w1,w2,w25,w89],[w32,w46,w0,w1,w2,w25,w89],[w32,w0,w1,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := levelStep_fast (nl := 4) (nx := s41_x_5) (decHints s41_P 156 [0x3651b63535799755,0x8512121335b3b5,0xb00511551c535225,0x42e0121233db3b5d,0xea64460031157997,0xea04de01e41e3441,0x1e33e41e31e41e31,0x400e2050880e00b0,0x2021331e40011aa0,0x557997211230e50,0xb35561b1b6003113,0xe30b9b8b6]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_x_6 := toC16 s41_d_6
theorem s41_n_6 : 7 = s41_d_6.length := rfl
def s41_d_7 : List (List Nat) := [[w10,w0,w1,w2,w25,w89],[w22,w0,w1,w2,w25,w89],[w46,w0,w1,w2,w25,w89],[w74,w0,w1,w2,w25,w89],[w0,w1,w27,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_7 : LevelN true s41_T 7 s41_d_7 := levelStep_fast (nl := 7) (nx := s41_x_6) (decHints s41_P 318 [0x510172b9593750e1,0x31b533653325235b,0x6b503e10eb53056,0xb2b1e10ab5305305,0x4eb2bab3b2b3b2b0,0x700e14ab0b45e1,0x221e010177009099,0x60e040609b8b0020,0x5e0bb02e1010a1e0,0xb442ba2ba2b1e104,0x3b750e21e45e1442,0x3c2c15135b578959,0x85641b51b4b65202,0x3e2bb0506b58050,0x1e23b83804b54b05,0xb3432e244b84b3b8,0xe0709090704e234,0x60e0406020230101,0xe02e2021e032e080,0x4484481e23838041,0xb8cb381e21e31e2,0x1e21e1030b0b035b,0x90b7890b783fb37b,0x7bcb8fbcb81e21e1,0x1b0b1b0b67b1e121,0x1e23e121e167b]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_x_7 := toC16 s41_d_7
theorem s41_n_7 : 5 = s41_d_7.length := rfl
def s41_d_8 : List (List Nat) := [[w0,w1,w2,w25,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_8 : LevelN true s41_T 8 s41_d_8 := levelStep_fast (nl := 5) (nx := s41_x_7) (decHints s41_P 22 [0x69b228b6b115b1e7,0x5e6121bb3e65e71e]) s41_cfg s41_l_7 s41_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 9 := lowSearch s41_B s41_l_8 (by decide +kernel)

def stop_T : Nat := 0x3377ffaa0c5cc080
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,2,18),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,9,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0x5555555555555555,9,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xffffffff,8,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xffff0000ffff0000,7,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0x505050505050505,7,[1,3,4,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0x55555555,7,[1,2,3,4],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xf000f000f000f,7,[0,1,4,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,6,[1,2,4,5],false) := mkSlice (w := 9) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0x5555000055550000,6,[1,2,3,5],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xf000f000f000f0,6,[0,1,4,5],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0x5050505050505050,6,[1,3,4,5],false) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xff000000ff0000,6,[0,1,2,5],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0x3333333333333333,5,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xf0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[0,2,4,5],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,5,[0,1,3,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xcccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0x4444444444444444,5,[2,3,4,5],false) := mkSlice (w := 2) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0xf0f0f0f000000000,5,[0,1,3,4],false) := mkSlice (w := 36) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,5,[0,3,4,5],false) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0x3030303030303030,4,[0,3,4,5],false) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0x33003300330033,4,[0,2,4,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0x1111111111111111,4,[2,3,4,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0xc000c000c000c,4,[0,4,5],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xa000a000a000a,4,[1,4,5],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xf000f0,4,[0,1,4],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0x55005500,4,[1,2,4],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xf000f00000000,4,[0,1,4],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0x88008800880088,4,[2,4,5],false) := mkSlice (w := 3) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xf000f000000000,4,[0,1,4],false) := mkSlice (w := 36) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xc0c0c0c00000000,4,[0,3,4],false) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0x505050500000000,4,[1,3,4],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0xa000a000a000a00,4,[1,4,5],false) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0x4400440044004400,4,[2,4,5],false) := mkSlice (w := 10) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0xaa00aa00,4,[1,2,4],false) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0xc0c0c0c000000000,4,[0,3,4],false) := mkSlice (w := 38) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0x404040404040404,4,[3,4,5],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0xc0c0c0c0,4,[0,3,4],false) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0xf0000000f0000,4,[0,1,5],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0xaa000000aa0000,4,[1,2,5],false) := mkSlice (w := 17) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0x5500000055000000,4,[1,2,5],false) := mkSlice (w := 24) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0x505000005050000,4,[1,3,5],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0xcc00cc,4,[0,2,4],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(0xff00ff00ff00ff,9,[0,1,2,4,5],false),(0x5555555555555555,9,[1,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5],false),(0xffffffff,8,[0,1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false),(0xffff0000ffff0000,7,[0,1,2,3,5],false),(0x505050505050505,7,[1,3,4,5],false),(0x55555555,7,[1,2,3,4],false),(0xf000f000f000f,7,[0,1,4,5],false),(0xff00ff,7,[0,1,2,4],false),(0xcccccccccccccccc,6,[0,2,3,4,5],false),(0xaa00aa00aa00aa00,6,[1,2,4,5],false),(0x5555000055550000,6,[1,2,3,5],false),(0xf000f000f000f0,6,[0,1,4,5],false),(0x5050505050505050,6,[1,3,4,5],false),(0xff000000ff0000,6,[0,1,2,5],false),(0x3333333333333333,5,[0,2,3,4,5],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xcc00cc00cc00cc,5,[0,2,4,5],false),(0xf0f00000f0f0000,5,[0,1,3,5],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f00000000,5,[0,1,3,4],false),(0x4444444444444444,5,[2,3,4,5],false),(0xf0f0f0f000000000,5,[0,1,3,4],false),(0xc0c0c0c0c0c0c0c,5,[0,3,4,5],false),(0x3030303030303030,4,[0,3,4,5],false),(0xffff0000,4,[0,1,2,3],false),(0x33003300330033,4,[0,2,4,5],false),(0x1111111111111111,4,[2,3,4,5],false),(0xc000c000c000c,4,[0,4,5],false),(0xa000a000a000a,4,[1,4,5],false),(0xf000f0,4,[0,1,4],false),(0x55005500,4,[1,2,4],false),(0xf000f00000000,4,[0,1,4],false),(0x88008800880088,4,[2,4,5],false),(0xf000f000000000,4,[0,1,4],false),(0xc0c0c0c00000000,4,[0,3,4],false),(0x505050500000000,4,[1,3,4],false),(0xa000a000a000a00,4,[1,4,5],false),(0x4400440044004400,4,[2,4,5],false),(0xaa00aa00,4,[1,2,4],false),(0xc0c0c0c000000000,4,[0,3,4],false),(0x404040404040404,4,[3,4,5],false),(0xc0c0c0c0,4,[0,3,4],false),(0xf0000000f0000,4,[0,1,5],false),(0xaa000000aa0000,4,[1,2,5],false),(0x5500000055000000,4,[1,2,5],false),(0x505000005050000,4,[1,3,5],false),(0xcc00cc,4,[0,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(0,[(0,0,1),(2,1,2)]),(4,[(1,0,2),(0,5,1),(2,1,2)]),(13,[(0,0,1)]),(6,[(0,0,1)]),(6,[(0,0,1),(0,0,2)]),(33,[(0,0,1)]),(35,[(0,0,1)]),(2,[(0,1,3),(1,0,2)]),(13,[(0,0,2)]),(44,[(0,0,1)]),(13,[(2,0,2)]),(6,[(0,1,2)]),(13,[(3,0,2)]),(7,[(0,0,2),(2,0,1)]),(31,[(0,0,1)]),(25,[(1,0,1)]),(13,[(1,0,2)]),(13,[(2,0,1)]),(35,[(2,0,1)]),(36,[(1,0,1)]),(0,[(2,0,1)]),(45,[(2,1,2)]),(34,[(2,0,2)]),(0,[(0,1,3),(3,5,0)]),(34,[(1,0,2)]),(0,[(0,1,3),(3,5,0),(2,1,4)]),(0,[(0,1,3),(3,5,0),(1,2,4)]),(0,[(0,1,3),(3,5,0),(2,2,4)]),(32,[(0,0,2)]),(0,[(0,0,1),(0,5,3)]),(0,[(0,0,1),(0,5,3),(2,2,4)]),(34,[(3,0,2)]),(7,[(0,0,2)]),(5,[(1,0,3),(3,1,4)]),(0,[(0,1,3),(2,0,1)]),(5,[(1,0,3),(1,1,4)]),(7,[(0,0,2),(0,0,3)]),(0,[(0,0,1),(0,1,3)]),(41,[(1,0,1)]),(44,[(0,0,2)]),(5,[(1,0,3),(1,2,4)]),(43,[(1,0,1)]),(7,[(0,0,2),(0,2,3)]),(12,[(2,2,3),(1,1,3)]),(0,[(0,0,1)]),(45,[(1,1,2)]),(3,[(0,1,4),(1,0,3)]),(5,[(2,1,4),(1,0,3)]),(45,[(2,0,1)]),(45,[(0,0,1)]),(0,[(2,0,1),(3,5,3)]),(2,[(3,1,3),(1,0,2)]),(6,[(3,1,2),(0,0,2)]),(30,[(0,0,1)]),(26,[(1,0,3)]),(0,[(3,1,3)]),(5,[(1,1,4),(1,2,4),(1,0,3)]),(3,[(1,0,3),(2,1,4)]),(3,[(0,2,4),(3,5,1),(1,0,3)]),(6,[(0,0,2),(0,1,3)]),(6,[(0,0,2),(0,2,3),(0,1,3)]),(6,[(3,1,3),(0,0,2)]),(2,[(0,1,3),(1,0,2),(0,3,4)]),(0,[(0,1,3)]),(7,[(2,0,3),(3,2,3)]),(6,[(0,1,2),(0,1,3)]),(6,[(0,1,3)]),(6,[(0,2,3),(0,1,3)]),(2,[(1,0,2),(3,5,4)]),(2,[(1,0,2),(0,3,4)]),(7,[(0,2,3)]),(7,[(2,2,3)]),(7,[(0,2,3),(0,1,2)]),(7,[(2,2,3),(0,1,2)]),(7,[(0,1,2)]),(3,[(0,2,4),(1,0,3)]),(7,[(0,1,2),(0,1,3)]),(3,[(3,0,2),(2,5,3)]),(3,[(2,2,4),(1,0,3)]),(0,[(0,0,3)]),(2,[(0,1,3)]),(1,[(0,0,3)]),(6,[(0,0,2)]),(8,[(0,1,2)]),(3,[(0,1,4)]),(7,[(0,0,3)]),(9,[(0,1,3)]),(5,[(1,1,4)]),(3,[(2,1,4)]),(7,[(2,0,3),(0,0,3)]),(9,[(2,1,3),(0,1,3)]),(14,[(0,0,2),(1,0,3)]),(13,[(0,1,2),(1,1,3)]),(3,[(0,2,4),(3,5,1)]),(5,[(1,2,4),(1,1,4)]),(2,[(0,1,3),(0,3,4)]),(14,[(0,0,2)]),(13,[(0,1,2)]),(5,[(1,2,4)]),(1,[(1,0,3),(1,1,4)]),(12,[(1,1,3)]),(13,[(2,1,2)]),(0,[(2,1,3),(1,2,4)]),(7,[(2,0,3),(2,1,2)]),(1,[(3,0,3)]),(2,[(3,1,3)]),(1,[(2,0,4),(3,0,3)]),(1,[(3,0,3),(1,1,4)]),(2,[(0,3,4)]),(1,[(2,0,4),(3,5,3)]),(14,[(2,0,2)]),(3,[(0,2,4)]),(3,[(2,2,4)]),(0,[(2,3,4),(3,5,1)]),(1,[(2,3,4),(3,5,0)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[7,14,15,18,19,20,22,26,27,33,35,37,39,40,41,42,43,44,45,46,47,48,49,50,52,53,54,56,57,60,61],[0,1,2,3,4,5,6,8,9,10,11,12,13,16,17,21,23,24,25,28,29,30,31,32,34,36,38,51,55,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x80,0x4000,0x8000,0x40000,0x80000,0x100000,0x400000,0x4000000,0x8000000,0x200000000,0x800000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x1000000000000000,0x2000000000000000]
def stop_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x20000,0x200000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x4000000000,0x8000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 164 164 8589934591 31 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,18014398511579136,134217728,8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[29,18,13,34,32,33,30,12,11,27,64,7,48,68,6,20],[4,31,44,10,25,5,73,45,21,19,3,2,16,14,17,36],[35,15,9,51,57,8,0,89,94,54,24,59,1,22,88,61],[87,23,50,56,95,71,90,133,37,66,65,28,42,145,77,134],[52,55,70,60,119,84,147,105,96,129,135,39,81,103,67,146],[79,26,120,92,131,167,78,165,115,178,53,143,136,112,182,85],[170,176,189,227,140,47,58,171,188,200,216,166,172,175,179,181],[187,201,228,262,41,168,173,177,180,183,184,190,191,192,194,212],[214,218,234,247,253,261,285,169,174,185,203,207,208,215,229,241],[249,251,252,287,294,338,137,149,150,132,164,193,202,204,206,209],[210,211,213,219,220,222,230,233,239,245,248,257,258,260,266,268],[273,284,286,290,296,298,106,186,102,205,223,224,226,232,236,242],[243,250,255,263,264,269,271,282,293,302,303,304,313,340,348,351],[97,101,361,469,99,130,195,197,198,221,235,238,244,246,254,256],[265,267,270,274,277,278,281,283,295,297,301,307,308,309,311,312],[318,320,322,333,337,346,422,440,450,465,196,217,225,231,237,240],[259,272,275,276,279,280,291,305,310,314,323]]
def stop_d_3 : List (List Nat) := [[w97,w69,w89,w98],[w99,w100,w89,w101],[w102,w103,w101,w98],[w102,w104,w2,w101],[w102,w105,w69,w101],[w105,w100,w106,w101],[w102,w105,w100,w101],[w102,w107,w108,w98],[w107,w108,w100,w109],[w102,w104,w101,w98],[w102,w107,w110,w98],[w111,w100,w106,w101],[w102,w111,w100,w101],[w112,w100,w89,w113],[w114,w1,w110,w89],[w115,w100,w109,w101],[w1,w100,w109,w113],[w1,w100,w116,w109],[w102,w1,w110,w109],[w117,w100,w109,w89],[w118,w119,w100,w109],[w120,w119,w100,w89],[w119,w121,w100,w109],[w122,w1,w100,w109],[w123,w1,w109,w124],[w119,w100,w109,w125],[w126,w119,w100,w109],[w127,w1,w100,w109],[w128,w1,w100,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [0x2bbb]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 29 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w115,w69,w89,w101,w98],[w85,w100,w109,w89,w101],[w1,w100,w89,w129,w124],[w1,w100,w130,w89,w124],[w1,w100,w89,w131,w124],[w1,w100,w89,w132,w124],[w107,w133,w69,w89,w134],[w107,w133,w69,w134],[w107,w69,w135,w89,w134],[w107,w136,w69,w89,w98],[w137,w107,w69,w89,w134],[w103,w107,w69,w89,w134],[w138,w139,w69,w89,w124],[w140,w141,w69,w89,w124],[w103,w142,w69,w89,w143],[w144,w145,w1,w89,w124],[w1,w146,w147,w89,w98],[w148,w149,w103,w2,w150],[w149,w103,w1,w150,w98],[w103,w1,w146,w89,w98],[w103,w151,w1,w89,w98],[w103,w107,w108,w89,w98],[w152,w1,w69,w89,w124],[w1,w153,w2,w69,w89],[w103,w2,w100,w89,w101],[w104,w69,w89,w101,w98],[w99,w69,w89,w101,w98],[w103,w154,w89,w101,w98],[w103,w100,w89,w101,w98],[w102,w103,w1,w2,w124],[w1,w99,w100,w89,w124],[w102,w103,w1,w124,w98],[w107,w1,w69,w155,w150],[w1,w69,w156,w89,w98],[w157,w107,w69,w89,w98],[w104,w2,w100,w89,w101],[w107,w2,w100,w106,w101],[w102,w107,w2,w100,w101],[w158,w69,w89,w101,w98],[w105,w100,w69,w89,w101],[w105,w100,w89,w101],[w105,w69,w109,w89,w101],[w107,w154,w108,w89,w98],[w107,w108,w100,w89,w98],[w107,w108,w69,w109,w98],[w159,w107,w108,w69,w98],[w102,w107,w69,w101,w98],[w107,w100,w69,w109,w101],[w104,w100,w89,w101,w98],[w107,w100,w106,w101,w98],[w102,w107,w100,w101,w98],[w107,w100,w109,w89,w101],[w107,w100,w109,w101],[w102,w104,w1,w2,w124],[w102,w19,w107,w100,w124],[w102,w105,w1,w69,w124],[w105,w1,w100,w106,w124],[w102,w105,w1,w100,w124],[w107,w160,w69,w155,w124],[w160,w161,w69,w89,w124],[w162,w160,w161,w89,w124],[w112,w100,w163,w89,w124],[w112,w107,w100,w106,w124],[w102,w112,w107,w100,w124],[w107,w1,w100,w155,w124],[w107,w164,w69,w155,w124],[w1,w69,w163,w109,w124],[w1,w161,w100,w89,w124],[w1,w100,w163,w109,w124],[w102,w104,w1,w124,w98],[w1,w100,w165,w106,w124],[w102,w1,w100,w165,w124],[w91,w1,w100,w155,w124],[w1,w100,w166,w109,w124],[w1,w167,w106,w124,w98],[w115,w2,w100,w89,w101],[w1,w2,w100,w89,w113],[w114,w160,w69,w89,w101],[w111,w100,w89,w101],[w112,w168,w100,w89,w101]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 29) (nx := stop_x_3) (decHints stop_P 110 [0xb7b2b2bbbbb0e0bb,0xb07bb2fbb001e2b7,0xff5f02b0e07b31fb,0xf6c1f603fc1f2bc1,0xa1f2ba1f2bbbbb03,0xbbbb52fc4fa2ba3f,0x13fbbd60df13fc2f,0xdfbbc2fa3f03f0bb,0xfc1f2b2b13fbbd60,0x2fb3fbb2bbbc4fb3,0xfbbbb2b0ea2bd4f5,0xfc4fa3fa1f2bd60d,0xb52bbba50bba7b52,0x52bbba67b7bbb2b2,0x62f23f2ba0b3f5a]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w112,w100,w89,w106,w101],[w169,w112,w100,w89,w101],[w102,w112,w100,w89,w101],[w1,w168,w108,w89,w98],[w114,w1,w108,w89,w98],[w114,w1,w100,w89,w101],[w114,w1,w69,w89,w143],[w1,w100,w89,w170,w101],[w102,w1,w108,w89,w98],[w1,w108,w100,w109,w89],[w171,w108,w69,w89,w98],[w1,w172,w108,w89,w98],[w1,w69,w116,w89,w98],[w115,w100,w89,w101,w98],[w173,w100,w109,w89,w101],[w1,w168,w110,w89,w98],[w1,w100,w109,w106,w101],[w1,w100,w89,w113,w98],[w1,w100,w116,w89,w98],[w102,w1,w110,w89,w98],[w102,w1,w100,w109,w101],[w174,w100,w109,w89,w101],[w175,w69,w89,w101,w98],[w176,w168,w100,w89,w124],[w1,w168,w100,w89,w177],[w123,w1,w2,w69,w124],[w102,w176,w100,w89,w124],[w102,w1,w100,w178,w124],[w102,w1,w100,w89,w177],[w1,w168,w179,w89,w124],[w123,w1,w2,w100,w124],[w127,w1,w2,w100,w89],[w102,w180,w100,w89,w124],[w102,w1,w179,w89,w124],[w102,w1,w100,w89,w181],[w102,w1,w182,w100,w124],[w183,w1,w2,w89,w124],[w111,w1,w100,w106,w124],[w102,w111,w1,w100,w124],[w112,w100,w184,w89,w124],[w185,w1,w89,w124,w98],[w1,w168,w89,w155,w124],[w114,w186,w1,w100,w89],[w102,w114,w1,w100,w124],[w187,w114,w1,w100,w89],[w188,w100,w109,w89,w124],[w102,w1,w89,w155,w124],[w1,w69,w89,w155,w189],[w190,w1,w89,w170,w98],[w186,w1,w100,w89,w170],[w1,w121,w100,w89,w170],[w118,w1,w100,w89,w170],[w1,w100,w170,w106,w124],[w102,w1,w100,w170,w124],[w191,w102,w1,w121,w98],[w1,w192,w89,w124,w98],[w1,w193,w89,w170,w124],[w118,w1,w168,w106,w98],[w118,w119,w100,w89,w98],[w118,w1,w100,w109,w106],[w118,w102,w1,w100,w109],[w123,w1,w69,w124,w98],[w120,w1,w168,w100,w89],[w194,w168,w100,w89,w124],[w119,w121,w100,w89,w98],[w119,w100,w69,w109,w124],[w122,w1,w100,w89,w98],[w120,w1,w100,w89,w106],[w1,w121,w100,w109,w106],[w169,w102,w1,w121,w98],[w169,w120,w1,w100,w89],[w102,w120,w1,w100,w89],[w102,w1,w121,w100,w109],[w102,w194,w100,w89,w124],[w102,w1,w195,w100,w124],[w128,w1,w69,w89,w98],[w1,w168,w109,w106,w124],[w196,w100,w109,w89,w124],[w1,w100,w109,w197,w124],[w115,w1,w100,w109,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 29) (nx := stop_x_3) (decHints stop_P 71 [0x62f2ba5c3fa2b23f,0x2be1f60e1f2be1f0,0x33fbb33fbb13fc2f,0x3f6d3fc3fd3fae1f,0x2b32f43f32fd4f64,0xf23f2b3d3d0e3f2b,0xcf3ff3f3d3d2b062,0x3fc7fdcc7fe4fdcd,0xc7f2be4f6b653f6f,0xfad2fdc631f3d53f,0x33]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w1,w100,w89,w198,w124],[w123,w1,w100,w124,w98],[w123,w1,w89,w124,w98],[w119,w100,w109,w106,w124],[w119,w100,w89,w125,w98],[w126,w119,w100,w89,w98],[w119,w100,w89,w155,w124],[w119,w100,w109,w89,w124],[w119,w100,w109,w124],[w199,w100,w109,w106,w124],[w199,w100,w89,w155,w124],[w200,w1,w89,w106,w98],[w127,w1,w100,w89,w98],[w186,w1,w100,w109,w106],[w102,w1,w109,w106,w124],[w201,w1,w100,w106,w124],[w1,w100,w109,w125,w106],[w126,w1,w100,w109,w106],[w126,w1,w100,w89,w155],[w169,w200,w1,w89,w98],[w169,w102,w1,w109,w124],[w202,w1,w100,w89,w203],[w102,w1,w100,w109,w203],[w102,w204,w1,w100,w89],[w102,w1,w100,w205,w109],[w102,w206,w100,w89,w124],[w128,w1,w100,w89,w98],[w102,w186,w1,w100,w109],[w187,w102,w1,w100,w109],[w102,w1,w109,w155,w124],[w207,w186,w100,w109,w89],[w183,w1,w89,w124,w98],[w208,w190,w1,w89,w98],[w140,w209,w69,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 29) (nx := stop_x_3) (decHints stop_P 34 [0xf72f04f72fd2fdc2,0x42b2ba3dc7f0ea04,0x2b04f572fa14f14f,0xf24f462b6b2bd2f5,0x2be3f53f24]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ stop_d_4_1) ++ stop_d_4_2)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) stop_l_4_2)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 194 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w144,w1,w210,w69,w89,w124],[w211,w1,w2,w210,w89,w124],[w144,w211,w1,w69,w89,w124],[w211,w1,w2,w154,w89,w124],[w212,w1,w2,w154,w69,w124],[w191,w212,w1,w2,w69,w124],[w213,w1,w2,w154,w89,w124],[w149,w213,w1,w2,w89,w124],[w214,w2,w215,w69,w89,w124],[w188,w2,w69,w89,w124,w216],[w214,w2,w69,w89,w124,w216],[w144,w103,w85,w1,w89,w124],[w103,w137,w1,w133,w2,w124],[w103,w137,w2,w89,w124,w101],[w144,w103,w137,w1,w89,w124],[w217,w137,w1,w69,w89,w124],[w218,w137,w2,w69,w89,w124],[w137,w69,w89,w124,w101,w98],[w137,w69,w89,w101,w98],[w144,w137,w69,w89,w124,w101],[w148,w144,w137,w69,w89,w124],[w219,w137,w1,w2,w69,w124],[w144,w137,w1,w69,w89,w124],[w137,w1,w121,w69,w89,w98],[w118,w137,w1,w69,w89,w98],[w220,w137,w1,w69,w89,w124],[w221,w137,w1,w2,w69,w124],[w222,w137,w1,w69,w89,w124],[w223,w137,w1,w2,w89,w124],[w144,w85,w138,w69,w89,w124],[w144,w85,w1,w224,w89,w124],[w148,w225,w69,w89,w124,w98],[w148,w144,w225,w69,w89,w124],[w226,w225,w2,w69,w89,w124],[w227,w225,w2,w69,w89,w124],[w228,w1,w2,w69,w89,w124],[w144,w225,w1,w69,w89,w98],[w225,w1,w2,w100,w89,w124],[w228,w1,w69,w89,w124,w98],[w225,w1,w100,w89,w124,w98],[w225,w229,w2,w69,w89,w124],[w230,w225,w2,w69,w89,w124],[w225,w1,w69,w89,w231,w124],[w222,w225,w1,w69,w89,w124],[w223,w225,w1,w2,w89,w124],[w107,w69,w89,w232,w98],[w1,w2,w154,w69,w233,w124],[w191,w1,w2,w69,w233,w124],[w85,w2,w147,w89,w124,w150],[w144,w85,w107,w147,w89,w124],[w103,w85,w107,w133,w2,w124],[w103,w85,w2,w89,w124,w150],[w144,w103,w85,w107,w89,w124],[w85,w69,w89,w150,w98],[w118,w85,w107,w69,w89,w98],[w85,w2,w100,w89,w101],[w173,w69,w89,w101,w98],[w85,w100,w89,w101,w98],[w85,w69,w109,w89,w101,w98],[w159,w85,w69,w89,w101,w98],[w234,w85,w2,w235,w89,w124],[w115,w1,w2,w69,w89,w124],[w115,w1,w69,w89,w124,w98],[w162,w173,w1,w89,w124],[w173,w1,w69,w109,w89,w124],[w236,w1,w100,w89,w124],[w118,w191,w85,w1,w89,w98],[w1,w100,w89,w237,w124,w98],[w85,w1,w100,w109,w89,w124],[w144,w107,w1,w69,w238,w124],[w1,w2,w100,w238,w89,w124],[w1,w2,w69,w130,w89,w124],[w1,w100,w238,w89,w124,w98],[w1,w69,w130,w89,w124,w98],[w103,w239,w1,w2,w89,w124],[w144,w88,w103,w1,w89,w124],[w1,w2,w69,w89,w132,w124],[w1,w100,w240,w89,w124],[w1,w69,w240,w109,w89,w124],[w1,w69,w130,w240,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 194) (nx := stop_x_4) (decHints stop_P 208 [0x3ba13ba6a0ebc2bc,0xbbaabbabbabba0ba,0xbb0b53b0b0b0eabb,0xbbb3b3b0b0bbb50b,0x1b1bbb21ebb26bb0,0xabc07b1ea00ebbaa,0x66403eec441b1ba3,0x4bba31fecec60fbb,0xfaecec60fec460f4,0x1eecaecaf5fa31,0xbecaecec44bba31f,0xc1fbba0eecc1f44b,0xca2ba2baedf5fabb,0xa2baa0e60eabb2b8,0xc227da57b7baecec,0x2baa2b6a5aabb228,0xb1b42bbbaecbbeca,0xa2b6b5bbbb203f4b,0xa1f2a1f0b263bc1f,0x4aa1f64664a22aa2,0xaa1f7b62664]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w1,w100,w89,w241,w124,w98],[w88,w1,w100,w109,w89,w124],[w1,w69,w89,w132,w124,w98],[w107,w242,w69,w243,w124],[w244,w1,w154,w69,w89,w124],[w244,w191,w1,w69,w89,w124],[w1,w69,w243,w134],[w1,w133,w69,w89,w134],[w245,w107,w133,w69,w89,w124],[w245,w107,w133,w69,w124],[w1,w133,w69,w134],[w246,w107,w69,w89,w134],[w133,w69,w89,w101,w98],[w148,w133,w2,w154,w69,w124],[w148,w191,w133,w2,w69,w124],[w103,w1,w133,w2,w154,w124],[w1,w133,w154,w69,w124,w98],[w191,w1,w133,w69,w124,w98],[w144,w1,w133,w154,w69,w124],[w144,w191,w1,w133,w69,w124],[w133,w69,w101,w98],[w148,w137,w133,w2,w69,w124],[w148,w103,w133,w2,w69,w124],[w137,w1,w133,w69,w124,w98],[w144,w137,w1,w133,w69,w124],[w103,w1,w133,w69,w124,w98],[w144,w103,w1,w133,w69,w124],[w138,w2,w69,w89,w124,w247],[w107,w136,w2,w69,w89,w124],[w248,w107,w69,w89,w98],[w245,w137,w107,w69,w89,w124],[w103,w245,w107,w69,w89,w124],[w107,w139,w69,w89,w124],[w1,w139,w154,w69,w89,w124],[w191,w1,w139,w69,w89,w124],[w246,w138,w69,w89,w124,w98],[w141,w1,w154,w69,w89,w124],[w191,w141,w1,w69,w89,w124],[w144,w246,w138,w69,w89,w124],[w1,w2,w249,w147,w89,w124],[w103,w18,w142,w69,w89,w124],[w103,w1,w2,w249,w89,w124],[w149,w103,w1,w2,w142,w124],[w107,w1,w2,w249,w250,w124],[w251,w1,w252,w69,w89,w124],[w149,w107,w1,w2,w252,w124],[w1,w2,w253,w69,w89,w124],[w149,w254,w103,w1,w2,w124],[w107,w1,w2,w255,w69,w124],[w145,w1,w2,w89,w124],[w144,w137,w1,w147,w89,w124],[w1,w2,w69,w256,w89,w124],[w257,w137,w1,w69,w89,w124],[w218,w107,w2,w69,w89,w124],[w1,w69,w147,w89,w150,w98],[w1,w2,w146,w147,w89,w124],[w1,w2,w69,w258,w89,w124],[w214,w2,w69,w89,w124,w150],[w144,w214,w107,w69,w89,w124],[w103,w145,w1,w2,w89,w124],[w144,w259,w103,w1,w89,w124],[w226,w103,w2,w69,w89,w124],[w103,w1,w2,w69,w89,w260],[w103,w261,w1,w2,w69,w89],[w230,w103,w2,w69,w89,w124],[w103,w1,w262,w69,w89,w124],[w263,w103,w1,w69,w89,w124],[w148,w103,w2,w69,w89,w150],[w103,w1,w69,w89,w150,w98],[w149,w103,w1,w2,w124,w150],[w103,w1,w2,w146,w89,w124],[w264,w149,w103,w1,w2,w124],[w103,w1,w265,w69,w89,w124],[w103,w257,w1,w69,w89,w124],[w103,w151,w1,w2,w89,w124],[w103,w266,w1,w69,w89,w98],[w103,w107,w2,w69,w89,w143],[w103,w2,w267,w69,w89,w124],[w103,w107,w69,w89,w101,w98],[w103,w107,w2,w108,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 194) (nx := stop_x_4) (decHints stop_P 273 [0xc4f6b5a1fc4f2a3f,0xe7b5e07b5e01b112,0x7b52f01e7b3e2b1,0x2b3e0c2f52f0bb2e,0xbb2b552b00bb66bb,0xf1b0e0152f3e2b1e,0xf0331b1b331100c2,0xebb02b2e0bb5e0c2,0xb00f1f013f07e2b1,0xb02b0c2f52f007b7,0xbbbbb31f31f00662,0xebb2b2b1e0bba1e2,0xcb1e2b1e02b2b001,0xbb3b70fbb3bbbdc1,0x3e2b3e01e2b1e01e,0xb2bdc1b2bcbcb1e0,0xf77bbb2b1b70fbb1,0x7b7b2e0bb0b3f0b3,0xe3d4f1e2bbbbb00,0xb1b2b00eded323f1,0x7b7b1e2ba1b1b2,0x7b662f062b1bbbbb,0x7b7bc3f031f62fbb,0x3f33fa7cbbce1f00,0xf51bd3f1b0ea0ba3,0x1b1b0e033f33bad3,0xbba50b1b1b43f1b0,0x3fbc32f43fe3f32f,0xbb1b50bf3fbc01be,0x31d7fe1f07b0af3f,0x4f1e4fbba021f0bb,0xe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w148,w149,w103,w107,w2,w124],[w149,w103,w107,w1,w124,w98],[w144,w149,w103,w107,w1,w124],[w103,w268,w107,w1,w2,w124],[w269,w1,w270,w69,w89,w124],[w271,w272,w1,w69,w89,w124],[w273,w103,w2,w69,w89,w124],[w103,w1,w2,w69,w89,w274],[w103,w275,w1,w2,w69,w89],[w103,w1,w276,w69,w89,w124],[w103,w277,w1,w69,w89,w124],[w278,w1,w2,w69,w89,w279],[w278,w103,w1,w69,w89,w98],[w280,w1,w281,w2,w69,w89],[w280,w103,w1,w69,w89,w98],[w282,w103,w2,w69,w89,w124],[w103,w1,w283,w69,w89,w124],[w284,w103,w1,w69,w89,w124],[w103,w1,w2,w69,w89,w143],[w103,w285,w1,w2,w69,w89],[w103,w1,w286,w69,w89,w124],[w287,w103,w1,w69,w89,w124],[w103,w2,w69,w89,w101,w98],[w103,w69,w89,w124,w101,w98],[w103,w69,w89,w101,w98],[w144,w103,w69,w89,w124,w101],[w288,w103,w2,w69,w89,w101],[w103,w2,w154,w89,w124,w101],[w148,w103,w69,w89,w124,w98],[w148,w144,w103,w69,w89,w124],[w148,w103,w2,w154,w89,w124],[w148,w149,w103,w2,w89,w124],[w219,w103,w1,w2,w69,w124],[w149,w289,w103,w1,w2,w124],[w227,w103,w2,w69,w89,w124],[w104,w1,w2,w69,w89,w124],[w1,w99,w2,w69,w89,w124],[w144,w103,w1,w69,w89,w98],[w103,w1,w2,w100,w89,w124],[w104,w1,w69,w89,w124,w98],[w1,w99,w69,w89,w124,w98],[w103,w1,w154,w89,w124,w98],[w149,w103,w1,w89,w124,w98],[w103,w1,w121,w69,w89,w98],[w118,w103,w1,w69,w89,w98],[w103,w1,w100,w89,w124,w98],[w162,w103,w1,w89,w124,w98],[w144,w103,w1,w154,w89,w124],[w144,w149,w103,w1,w89,w124],[w103,w229,w2,w69,w89,w124],[w103,w268,w1,w2,w89,w124],[w290,w149,w103,w1,w2,w124],[w291,w103,w2,w69,w89,w124],[w103,w1,w69,w292,w89,w124],[w220,w103,w1,w69,w89,w124],[w221,w103,w1,w2,w69,w124],[w1,w2,w69,w89,w293,w124],[w103,w1,w69,w89,w231,w124],[w222,w103,w1,w69,w89,w124],[w107,w2,w294,w69,w89,w150],[w148,w107,w2,w69,w250,w150],[w148,w149,w107,w2,w69,w150],[w107,w1,w69,w250,w150,w98],[w149,w107,w1,w69,w150,w98],[w107,w1,w146,w69,w89,w98],[w1,w154,w69,w89,w150,w98],[w149,w1,w69,w89,w150,w98],[w1,w146,w69,w89,w98],[w1,w2,w69,w156,w89,w124],[w1,w2,w146,w69,w295,w89],[w149,w107,w296,w2,w69,w124],[w266,w1,w2,w297,w69,w89],[w149,w107,w1,w2,w297,w124],[w107,w1,w2,w69,w298,w124],[w1,w2,w154,w297,w89,w124],[w149,w1,w2,w297,w89,w124],[w299,w107,w69,w89,w101,w98],[w157,w107,w2,w69,w89,w124],[w299,w107,w69,w89,w98],[w118,w299,w107,w2,w69,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 194) (nx := stop_x_4) (decHints stop_P 173 [0xbc7fc7f3bb32f43f,0x53f01b005c3b05c7,0xf0b5c53f1bf3fbb5,0x6b905c0b1b1b2be3,0xaa0b0d2f1e0bb03b,0x4f72fbbbb00bbbb0,0xbbbb24f2ebb14f0,0xb000b1bbb14f0bb,0x2b2606b3b3b80b81,0xf072f3b0b006fd2f,0xb14f3b34f0b3b204,0x2bb1b0b5bb1b50bb,0xbab9f24f34f56b2b,0xbb1b3303bbb56b2,0xb43f1b1b050b1b0b,0xb1bbb32f1bfbfbb1,0xbc9f5a1b0e3fd3f0,0xc75cc9f5566550b0,0xad9f21f003d9f70b,0x1eabbbbaa00a]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w107,w2,w108,w69,w89,w98],[w107,w2,w100,w69,w89,w101],[w107,w2,w100,w89,w101],[w174,w69,w89,w101,w98],[w105,w69,w89,w101,w98],[w107,w154,w69,w89,w101,w98],[w107,w108,w69,w89,w98],[w107,w100,w69,w89,w101,w98],[w107,w100,w89,w101,w98],[w162,w107,w89,w101,w98],[w107,w69,w109,w89,w101,w98],[w107,w69,w109,w101,w98],[w159,w107,w69,w101,w98],[w107,w2,w154,w108,w89,w124],[w148,w300,w107,w2,w69,w124],[w107,w2,w69,w89,w301],[w158,w1,w2,w69,w89,w124],[w107,w160,w2,w69,w250,w124],[w149,w107,w160,w2,w69,w124],[w107,w1,w2,w100,w250,w124],[w107,w1,w2,w69,w155,w124],[w107,w1,w2,w69,w193,w124],[w149,w107,w1,w2,w100,w124],[w1,w2,w69,w163,w89,w124],[w102,w107,w1,w2,w69,w124],[w1,w2,w100,w163,w89,w124],[w104,w1,w2,w100,w89,w124],[w107,w1,w2,w100,w106,w124],[w102,w107,w1,w2,w100,w124],[w158,w1,w69,w89,w124,w98],[w105,w1,w100,w69,w89,w124],[w105,w1,w100,w89,w124],[w105,w1,w69,w109,w89,w124],[w107,w160,w69,w250,w124,w98],[w149,w107,w160,w69,w124,w98],[w162,w107,w160,w69,w89,w124],[w162,w107,w160,w89,w124],[w107,w160,w69,w109,w89,w124],[w107,w160,w69,w109,w124],[w112,w107,w100,w69,w89,w124],[w112,w107,w100,w89,w124],[w300,w107,w1,w69,w124,w98],[w107,w1,w100,w250,w124,w98],[w107,w1,w69,w155,w124,w98],[w107,w1,w69,w155,w124],[w107,w1,w69,w193,w124,w98],[w149,w107,w1,w100,w124,w98],[w107,w302,w1,w69,w89,w98],[w1,w69,w163,w89,w124,w98],[w102,w107,w1,w69,w124,w98],[w162,w107,w1,w100,w89,w124],[w107,w1,w100,w69,w109,w124],[w1,w100,w163,w89,w124,w98],[w104,w1,w100,w89,w124,w98],[w107,w1,w100,w106,w124,w98],[w102,w107,w1,w100,w124,w98],[w107,w1,w100,w109,w89,w124],[w107,w1,w100,w109,w124],[w1,w161,w69,w89,w124,w98],[w162,w1,w161,w89,w124,w98],[w144,w300,w107,w1,w69,w124],[w149,w107,w1,w2,w303,w124],[w1,w286,w224,w69,w89,w124],[w1,w2,w167,w69,w89,w124],[w1,w2,w224,w100,w89,w124],[w1,w167,w69,w89,w124,w98],[w1,w224,w100,w89,w124,w98],[w1,w304,w69,w89,w98],[w91,w1,w2,w69,w193,w124],[w91,w149,w1,w2,w100,w124],[w1,w2,w69,w166,w89,w124],[w91,w102,w1,w2,w69,w124],[w1,w2,w100,w166,w89,w124],[w1,w2,w167,w100,w89,w124],[w91,w102,w1,w2,w100,w124],[w1,w100,w69,w89,w165,w124],[w1,w100,w89,w165,w124],[w91,w1,w69,w193,w124,w98],[w91,w149,w1,w100,w124,w98],[w1,w69,w166,w89,w124,w98]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 194) (nx := stop_x_4) (decHints stop_P 539 [0xeabb2b1bd2fabb00,0xb2ba2ba2ba7c0df0,0xa16fa63fe2f2baa2,0x72f1eab60df2ba2b,0xa26faf4f0ea2b00a,0xfbb14f0aa2bae7fa,0xb1e0e4fbb21fbb36,0xebb36fbbc60dfbbb,0x72fa46f15fbb05f1,0xdf56fc0ff4f24fa,0x6fbb2b05fbbbb0c6,0x6f1ea2ba2ba44fa6,0xbb2bc60df54f76f2,0xbba2b1eaf2fa25fa,0xa2baabbbb2bbbbba,0xeae60dfa2b1ea2b,0xa007bc0fa25fe7f0,0x66f2b15fbbbbaa2b,0xdfa2bac0faaf2fa,0xac0fbbbba2b7baf6,0x6f7b7baa2b46f2ba,0xba2b9d7f0e977373,0xb7b2bbbbb2baa2b2,0xbb7bbb17b7b2bbb7,0x262a06f127bbbb2b,0xf2b3d0cf7c0df2b6,0x60b63f64f0cf2be2,0x22bbd86ff4f6616f,0x26f2ba6a5aa2b642,0x7f3b2bbde9f96faa,0x7f0ebba6fbb7b2be,0xfbd0ebba52bbb1bf,0x22bd2bbbbba2ba08,0x60df2b1ea0e5a2ba,0x1b7b22a0e7b52aae,0x7b2b1b2baa55a022,0xbbbba7bf60df2ba0,0x4ea2bbdbbbb52bbd,0x8fa0e5a2baa1cf2b,0xbbb2bbb02bbd82f1,0xb73fbba6fbb073fb,0xfbbbb30ffbf0e7bb,0xbb73fbb30f1ebb35,0x50ebb2b0ebb7b1e,0x86fb9f0b6f50b27b,0x6b52bbb2b62cf56f,0xbb66f2baa2b6fbba,0xf6256b1cfa2bbdbb,0xc6f44f34f66b2b28,0x2b73f18f76f2b96f,0xb282f54fe9fc6fbb,0x8faa25fa2b2b6b52,0xba2baa55aa0e2aa2,0xbb73faaf2f2b0ea2,0xb502f7fbba02bbd,0x8fbb62cfbba2cfbb,0x72b7670b006b52b0,0xb7bdc56b2b23b0b0,0x5dcdc66552bdc0b0,0xbd667b3d2b626225,0x4f9f74faa222ba2b,0x2bbbb6a5a222bbd6,0x50b]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w91,w102,w1,w69,w124,w98],[w91,w1,w100,w250,w124,w98],[w91,w1,w100,w69,w109,w124],[w1,w100,w166,w89,w124,w98],[w1,w167,w100,w89,w124,w98],[w91,w1,w100,w106,w124,w98],[w91,w102,w1,w100,w124,w98],[w91,w1,w100,w109,w89,w124],[w91,w1,w100,w109,w124],[w148,w305,w2,w154,w89,w124],[w305,w1,w154,w89,w124,w98],[w144,w305,w1,w154,w89,w124],[w1,w2,w154,w108,w89,w98],[w1,w2,w154,w100,w89,w101],[w191,w1,w2,w100,w89,w101],[w173,w2,w100,w69,w89,w101],[w173,w2,w100,w89,w101],[w1,w2,w168,w100,w89,w101],[w1,w2,w100,w89,w106,w101],[w169,w1,w2,w100,w89,w101],[w102,w1,w2,w100,w89,w101],[w160,w154,w69,w89,w101,w98],[w191,w160,w69,w89,w101,w98],[w111,w69,w89,w101,w98],[w112,w100,w89,w101],[w137,w154,w69,w89,w101,w98],[w1,w168,w69,w89,w101,w98],[w114,w1,w69,w89,w101,w98],[w1,w154,w108,w89,w98],[w1,w154,w100,w89,w101,w98],[w138,w69,w89,w101,w98],[w1,w69,w89,w170,w101,w98],[w191,w1,w100,w89,w101,w98],[w1,w108,w100,w89,w98],[w1,w108,w69,w109,w89,w98],[w159,w1,w108,w69,w89,w98],[w173,w100,w69,w89,w101,w98],[w102,w1,w69,w89,w101,w98],[w1,w100,w69,w109,w89,w101],[w173,w100,w89,w101,w98],[w1,w168,w100,w89,w101,w98],[w1,w100,w89,w106,w101,w98],[w169,w1,w100,w89,w101,w98],[w102,w1,w100,w89,w101,w98],[w1,w100,w109,w89,w101],[w174,w69,w109,w89,w101,w98],[w208,w1,w69,w89,w101,w98],[w171,w69,w89,w101,w98],[w1,w172,w69,w89,w101,w98],[w234,w1,w2,w154,w89,w124],[w1,w306,w69,w89,w124,w98],[w144,w1,w306,w69,w89,w124],[w234,w1,w2,w306,w89,w124],[w138,w69,w89,w124,w101,w98],[w144,w138,w69,w89,w124,w101],[w1,w69,w89,w307,w124,w98],[w144,w1,w69,w89,w307,w124],[w234,w1,w69,w89,w124,w98],[w144,w234,w1,w69,w89,w124],[w308,w1,w2,w154,w69,w124],[w191,w308,w1,w2,w69,w124],[w138,w2,w294,w69,w89,w124],[w309,w1,w2,w154,w89,w124],[w309,w149,w1,w2,w89,w124],[w214,w2,w69,w310,w89,w124],[w148,w144,w138,w69,w89,w124],[w208,w1,w2,w154,w89,w124],[w102,w1,w2,w154,w69,w124],[w144,w1,w168,w69,w89,w124],[w208,w1,w2,w168,w89,w124],[w102,w1,w2,w168,w69,w124],[w1,w2,w154,w100,w106,w124],[w102,w1,w2,w154,w100,w124],[w188,w2,w100,w89,w124],[w1,w2,w168,w89,w170,w124],[w1,w2,w121,w69,w89,w170],[w118,w1,w2,w69,w89,w170],[w191,w102,w1,w2,w69,w124],[w191,w102,w1,w2,w100,w124],[w208,w149,w1,w2,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 194) (nx := stop_x_4) (decHints stop_P 370 [0x2bbdbb7b57b38f2b,0xfdc66b2b3cf6256b,0xf9f38f74f2b0af0a,0xbaa3cf0ea6b52bbb,0xbbdbb38f2ea0e5a2,0xba2b52ba03bbb3b2,0xaec60fec60f31f56,0xcec60fecad6fa31f,0x2f56b2baecec60fe,0x6ba2b54cf6b52bae,0xf6b2ba63f6b4a2b5,0xebbaa1e0bbaa2b45,0xa2ba2b001ea48fa0,0x56b6b48fa2ba2b2b,0x5e52afe6f1af58f5,0xba084f0abbbb14f0,0xf0068f55ff6f45f6,0xbbf6f84f4400bb36,0xf6bbb2ba6270dfbb,0xabba00bba270df55,0xf6b0a7b7baa1ebba,0xbb65f6b6ba2b7b65,0x52b52b05f006b6b,0x4475f84f66bb5560,0x484f470df15f594f,0xf046f78f43af094f,0x6f4af06ba0bbbb31,0xf466f2b2bc1f75f5,0x31fa594f4470dfc0,0xecbbbbecaeca07fa,0x55f58f2ba0eec17f,0xf27f1af2ba76f5cf,0xe6f65fa2b6bbb5a4,0x2af54f6b483f5a2b,0x2b5af2b17f98f88f,0x6b6b2baf2f25fa1e,0xb5470df98f27f4bb,0x7fb60df2b01e56b6,0xa2ba0037faa05afe,0x7b7bac0faa2b3afa,0x505a0bbc5bc78f0a,0xbbcbc0bbc77bbc0,0x4a6644a6a2bcbc3b,0x3d0b80b3d86]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w1,w2,w69,w184,w89,w124],[w311,w1,w168,w100,w89,w124],[w1,w2,w168,w69,w106,w124],[w119,w2,w100,w69,w89,w124],[w169,w102,w1,w2,w69,w124],[w311,w102,w1,w100,w89,w124],[w144,w102,w1,w69,w89,w124],[w115,w1,w2,w100,w89,w124],[w1,w2,w100,w184,w89,w124],[w19,w1,w168,w100,w89,w124],[w186,w1,w2,w168,w100,w89],[w312,w1,w168,w100,w89,w124],[w1,w313,w168,w100,w89,w124],[w144,w1,w168,w100,w89,w124],[w102,w1,w2,w168,w100,w124],[w1,w2,w168,w100,w106,w124],[w119,w2,w100,w89,w124],[w186,w1,w2,w100,w89,w106],[w169,w186,w1,w2,w100,w89],[w169,w102,w1,w2,w100,w124],[w314,w102,w1,w100,w89,w124],[w102,w19,w1,w100,w89,w124],[w102,w186,w1,w2,w100,w89],[w102,w1,w313,w100,w89,w124],[w144,w102,w1,w100,w89,w124],[w1,w2,w315,w69,w89,w124],[w1,w2,w168,w89,w316,w124],[w208,w202,w1,w2,w89,w124],[w144,w208,w1,w69,w89,w124],[w196,w2,w69,w109,w89,w124],[w114,w160,w1,w69,w89,w124],[w162,w160,w1,w154,w89,w124],[w160,w1,w69,w89,w155,w124],[w160,w1,w69,w89,w170,w124],[w191,w162,w160,w1,w89,w124],[w160,w1,w195,w69,w89,w124],[w162,w317,w160,w89,w124],[w162,w160,w1,w89,w318,w124],[w162,w160,w1,w195,w89,w124],[w207,w160,w69,w109,w89,w124],[w319,w1,w69,w89,w124,w98],[w111,w1,w100,w69,w89,w124],[w111,w1,w100,w89,w124],[w112,w1,w154,w100,w89,w124],[w191,w112,w1,w100,w89,w124],[w320,w112,w100,w69,w89,w124],[w320,w112,w100,w89,w124],[w112,w1,w168,w100,w89,w124],[w112,w1,w100,w89,w106,w124],[w169,w112,w1,w100,w89,w124],[w102,w112,w1,w100,w89,w124],[w1,w154,w69,w89,w321,w98],[w1,w322,w154,w69,w89,w124],[w208,w1,w154,w89,w124,w98],[w102,w1,w154,w69,w124,w98],[w191,w1,w168,w89,w124,w98],[w186,w1,w168,w69,w89,w98],[w208,w1,w168,w89,w124,w98],[w102,w1,w168,w69,w124,w98],[w1,w168,w89,w250,w124,w98],[w1,w168,w121,w69,w89,w98],[w118,w1,w168,w69,w89,w98],[w114,w186,w1,w69,w89,w98],[w114,w1,w100,w89,w124],[w118,w1,w154,w100,w89,w98],[w1,w154,w100,w106,w124,w98],[w102,w1,w154,w100,w124,w98],[w1,w154,w100,w109,w89,w124],[w188,w100,w89,w124,w98],[w102,w1,w89,w250,w124,w98],[w1,w100,w109,w89,w250,w124],[w1,w100,w89,w155,w124],[w164,w1,w69,w89,w155,w124],[w323,w1,w69,w89,w155,w124],[w138,w1,w121,w69,w89,w98],[w118,w138,w1,w69,w89,w98],[w186,w1,w69,w89,w170,w98],[w1,w168,w89,w170,w124,w98],[w1,w121,w69,w89,w170,w98],[w118,w1,w69,w89,w170,w98]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 194) (nx := stop_x_4) (decHints stop_P 309 [0xaa8f3d3d47f0d6af,0x6cfb8f7af26a8f3d,0x56ba2b6a26d6f262,0xd26b666b3d57f622,0xb3daa3d3d2ea8af3,0x8af56b6b42ba7cf6,0xfa6aafb8f9af8cf2,0x6b69af266b464f9c,0x8f2004acfacf7256,0x7b0bba6f460645f6,0x2ba2baed2066a2b2,0xbba27d28cbb2b8ca,0xba62ba6a0e6aa55a,0xbbdbbbb6bb50b022,0xb1ea55a2baadc222,0x2bbdc8fbafaa48f2,0xd58cbba2b2babb2b,0xacafa2ba8c8ca2bb,0xa2b2ba2bbd0ea0e5,0xf2ba18fa2bbaf58f,0xa6e6fa2b2ba56b1a,0xb2af82fc8f6b52ba,0xdc3b3ba02dc3b3bb,0x22b2b77f6bb4f67f,0x85fdc77f55f65462,0x1fdc6b6b4021dfdc,0x4a7b46285f27bdc8,0xf266a121df0e64aa,0x3f56b0d2b121df87,0x7fb4f4bb2b2b38f7,0x35f40e6442264668,0x4bb0b2b6bcffd6bb,0x2d8f6ba0421dfbb5,0xdaf695f6dc]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w1,w100,w69,w89,w170,w124],[w1,w100,w89,w170,w124],[w118,w191,w1,w100,w89,w98],[w191,w102,w1,w69,w124,w98],[w191,w1,w100,w89,w170,w124],[w191,w1,w100,w106,w124,w98],[w191,w102,w1,w100,w124,w98],[w191,w102,w1,w89,w124,w98],[w191,w1,w100,w109,w89,w124],[w191,w1,w193,w89,w124,w98],[w1,w69,w193,w109,w89,w124],[w149,w1,w100,w109,w89,w124],[w208,w149,w1,w89,w124,w98],[w118,w102,w1,w69,w89,w98],[w118,w1,w100,w69,w109,w89],[w118,w1,w168,w100,w89,w98],[w118,w1,w100,w89,w106,w98],[w118,w169,w1,w100,w89,w98],[w118,w102,w1,w100,w89,w98],[w118,w1,w100,w109,w89],[w118,w208,w1,w69,w89,w98],[w162,w173,w1,w100,w89,w124],[w320,w162,w1,w100,w89,w124],[w1,w69,w184,w89,w124,w98],[w320,w162,w1,w89,w124],[w320,w1,w69,w109,w89,w124],[w1,w168,w69,w106,w124,w98],[w187,w1,w168,w69,w89,w98],[w1,w168,w121,w100,w89,w98],[w162,w1,w168,w100,w89,w124],[w119,w100,w69,w89,w124,w98],[w1,w121,w100,w89,w106,w98],[w1,w100,w69,w109,w106,w124],[w169,w102,w1,w69,w124,w98],[w169,w1,w121,w100,w89,w98],[w102,w1,w121,w69,w89,w98],[w187,w102,w1,w69,w89,w98],[w102,w1,w121,w100,w89,w98],[w102,w162,w1,w100,w89,w124],[w102,w1,w100,w69,w109,w124],[w102,w1,w69,w89,w203,w98],[w102,w1,w69,w205,w89,w98],[w102,w186,w1,w69,w89,w98],[w194,w100,w89,w124],[w1,w195,w100,w89,w124],[w1,w168,w100,w109,w89,w124],[w1,w100,w109,w89,w316,w124],[w208,w1,w100,w109,w89,w124],[w202,w1,w100,w109,w89,w124],[w1,w100,w89,w197,w124,w98],[w115,w1,w100,w89,w124,w98],[w173,w1,w100,w109,w89,w124],[w1,w100,w89,w324,w124,w98],[w1,w100,w184,w89,w124,w98],[w320,w1,w100,w109,w89,w124],[w186,w1,w168,w100,w89,w98],[w169,w1,w168,w89,w124,w98],[w102,w1,w168,w100,w124,w98],[w114,w1,w168,w100,w89,w124],[w1,w168,w100,w106,w124,w98],[w1,w168,w89,w106,w124,w98],[w187,w1,w168,w100,w89,w98],[w119,w100,w89,w106,w124,w98],[w119,w100,w89,w124,w98],[w199,w100,w89,w106,w124,w98],[w186,w1,w100,w89,w106,w98],[w169,w1,w100,w106,w124,w98],[w102,w1,w89,w106,w124,w98],[w1,w100,w109,w89,w106,w124],[w1,w100,w109,w106,w124],[w1,w100,w89,w125,w106,w98],[w126,w1,w100,w89,w106,w98],[w1,w100,w89,w155,w106,w124],[w169,w1,w100,w89,w170,w124],[w169,w186,w1,w100,w89,w98],[w169,w102,w1,w100,w124,w98],[w169,w102,w1,w89,w124,w98],[w169,w1,w100,w109,w89,w124],[w102,w1,w100,w89,w203,w98],[w102,w1,w100,w205,w89,w98]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 194) (nx := stop_x_4) (decHints stop_P 379 [0xf2b2bdaf95f23b7b,0x95f22eaf97fd8f65,0x7fdaf6b6b465223d,0xd67fa7feaf97f22a,0x563b2c21dfb21dff,0x1f60e6b667f7b66b,0x3d46bfafdc47f668,0x3d6b4f8ffaf2be8f,0xb09f6b66cf6b4daf,0xf8f641e2b446b552,0x6b62b2bed6b6b09f,0xbba2b2b6562bbbba,0xea2ba55a8caa0e2a,0xfafccf7b2aabb2b0,0x7f0d0bf231dfdcdc,0xfdce8f1bf7bdcdc4,0x4bf3bfdcf2b1bf2b,0xf5f8f4bfdc2bf6b4,0x19fecf95fdc19fcc,0x6b63d6bdca7f6b7b,0x526c31df19fb31df,0x7bdc6cf5bfd31df6,0xdf56b0b509fc31df,0xb1eed2b2b6b0bf31,0xcdc0bf0e42b443e2,0xb1e40e60e4d31dfd,0xbfdc4466224bb2b2,0xb56b6bfb4f4d6645,0xfadc66b59c141df2,0xffcf07f2bb203f7b,0xa2b6b5fcf7bfbb03,0xdf2a1fcaf2a3f17f,0x7fa2b6b5aaa1f441,0xc541df85f285f227,0xb4f6bf641dfdc3dd,0x41df2b3d021df47f,0xa41df941df841df7,0xb41dfadc3d1bf2ea,0xd8bfaa3daac41dfa,0xbf41df2be41df2bb,0x26b49bf2ba051df6,0xbb41df87fa5f297f,0x1dfa56b0da5f6bf2,0xbf27f8bfac41df74,0x3d4bfa5f4ddc6bf9,0x551df529f351df0d,0x6b4529fbd841df55,0xdf551df2b941df6b,0x7fe41dfa41df5651,0x8f297f651df42fd8,0x9feaf541df751dfd,0xfd4851df641dfdc1,0xabf5951df6b851df,0x39fb51df6b65aaf]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w202,w102,w1,w100,w89,w124],[w102,w186,w1,w100,w89,w98],[w187,w102,w1,w100,w89,w98],[w102,w1,w100,w109,w89,w124],[w102,w1,w100,w109,w124],[w174,w1,w100,w109,w89,w124],[w207,w1,w100,w109,w89,w124],[w1,w100,w109,w89,w155,w124],[w162,w173,w317,w89,w124],[w1,w315,w69,w89,w124,w98],[w1,w168,w89,w316,w124,w98],[w208,w202,w1,w89,w124,w98],[w208,w186,w1,w69,w89,w98],[w208,w1,w121,w69,w89,w98],[w196,w69,w109,w89,w124,w98],[w175,w1,w69,w89,w124,w98],[w186,w1,w172,w69,w89,w98],[w144,w140,w325,w69,w89,w124],[w144,w140,w326,w69,w89,w124],[w209,w1,w154,w69,w89,w124],[w1,w2,w327,w69,w89,w321],[w328,w137,w1,w69,w89,w124],[w329,w1,w154,w69,w89,w124],[w188,w2,w69,w89,w124,w330],[w221,w138,w1,w2,w69,w124],[w105,w0,w25,w109,w89,w101]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 194) (nx := stop_x_4) (decHints stop_P 102 [0xfaaf5bf87fd51df2,0xf6b46be51df6951d,0x61df6b66cfdcf49,0x851dfa5f87f6b526,0x9f55abf22fda5faa,0x51df161df49f98f3,0x52b2b061dfc31df8,0xfa6b5a22b5af2b6b,0x2fd161df6b4f261d,0xbbb2ba2b2ba2b56b,0xecabbaa0e6a7d7db,0xb4f361df200b0aec,0x141df461df361df,0x561df03ba37f200b,0xe7f6a5c]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (((((((stop_d_5_0 ++ stop_d_5_1) ++ stop_d_5_2) ++ stop_d_5_3) ++ stop_d_5_4) ++ stop_d_5_5) ++ stop_d_5_6) ++ stop_d_5_7)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) stop_l_5_2) stop_l_5_3) stop_l_5_4) stop_l_5_5) stop_l_5_6) stop_l_5_7)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 586 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w85,w2,w331,w69,w89,w124],[w332,w85,w2,w69,w89,w124],[w246,w2,w331,w69,w89,w124],[w1,w2,w210,w69,w89,w124],[w191,w1,w2,w333,w89,w124],[w1,w2,w210,w331,w69,w89,w124],[w211,w1,w2,w331,w69,w89,w124],[w211,w1,w2,w69,w89,w124],[w1,w2,w331,w154,w69,w89,w124],[w332,w1,w2,w154,w69,w89,w124],[w332,w191,w1,w2,w69,w89,w124],[w1,w2,w210,w154,w69,w89,w124],[w1,w2,w334,w69,w89,w124],[w212,w1,w2,w69,w89,w124],[w1,w2,w335,w154,w69,w89,w124],[w191,w1,w2,w335,w69,w89,w124],[w85,w2,w215,w69,w89,w124],[w213,w1,w2,w69,w89,w124],[w1,w2,w215,w154,w69,w89,w124],[w149,w1,w2,w215,w69,w89,w124],[w85,w2,w69,w89,w124,w216],[w1,w2,w154,w69,w89,w124,w216],[w1,w2,w69,w89,w250,w124,w216],[w191,w1,w2,w69,w89,w124,w216],[w149,w1,w2,w69,w89,w124,w216],[w8,w85,w2,w154,w69,w89,w124],[w191,w8,w85,w2,w69,w89,w124],[w8,w1,w2,w69,w238,w89,w124],[w8,w246,w2,w154,w69,w89,w124],[w191,w8,w246,w2,w69,w89,w124],[w8,w103,w1,w2,w69,w89,w124],[w8,w1,w2,w224,w69,w89,w124],[w1,w2,w336,w154,w69,w89,w124],[w8,w188,w2,w69,w89,w124],[w8,w214,w2,w69,w89,w124],[w85,w1,w2,w337,w69,w89,w124],[w246,w85,w107,w2,w89,w124],[w103,w85,w1,w2,w89,w124],[w144,w137,w85,w1,w69,w89,w124],[w103,w137,w1,w2,w69,w89,w124],[w103,w137,w1,w2,w89,w124],[w137,w1,w2,w69,w89,w124,w321],[w338,w137,w1,w2,w69,w89,w124],[w137,w2,w69,w89,w124,w101],[w148,w137,w2,w69,w89,w124],[w137,w1,w339,w2,w69,w89,w124],[w137,w1,w313,w2,w69,w89,w124],[w137,w1,w340,w2,w69,w89,w124],[w137,w1,w69,w89,w124,w98],[w144,w137,w1,w2,w69,w89,w124],[w144,w137,w1,w69,w89,w124],[w137,w1,w2,w121,w69,w89,w124],[w118,w137,w1,w2,w69,w89,w124],[w137,w1,w2,w69,w295,w89,w124],[w290,w137,w1,w2,w69,w89,w124],[w85,w138,w2,w69,w89,w124],[w85,w1,w2,w224,w89,w124],[w144,w341,w85,w1,w69,w89,w124],[w148,w225,w2,w69,w89,w124],[w225,w1,w313,w2,w69,w89,w124],[w289,w225,w1,w2,w69,w89,w124],[w225,w1,w340,w2,w69,w89,w124],[w225,w1,w2,w69,w89,w124,w98],[w225,w1,w69,w89,w124,w98],[w144,w225,w1,w2,w69,w89,w124],[w144,w225,w1,w69,w89,w124],[w288,w225,w1,w2,w69,w89,w124],[w225,w1,w2,w69,w295,w89,w124],[w290,w225,w1,w2,w69,w89,w124],[w107,w2,w69,w89,w124,w232],[w1,w69,w89,w232,w98],[w1,w2,w69,w342,w89,w124],[w85,w1,w2,w69,w233,w89,w124],[w1,w2,w69,w233,w89,w124],[w343,w107,w2,w69,w89,w124],[w343,w1,w2,w154,w69,w89,w124],[w343,w191,w1,w2,w69,w89,w124],[w344,w1,w2,w89,w124],[w144,w85,w107,w1,w69,w89,w124],[w85,w107,w2,w147,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 586) (nx := stop_x_5) (decHints stop_P 1118 [0xd3397d3311660303,0xecec1188f1f8c7d7,0xc8890e1b661b1b33,0x1b7d1e31133111be,0x1130e100e11b1b8c,0xb1b118801b0030e0,0x23b3b93b91b1b331,0xb0e3c1ff5f9c23b,0x2322113b2f330b55,0xb2f0d6b6b66b2f0e,0x2383c1f3380e3b2f,0xf3b223b711733c1f,0xb550b22388323c1,0xf82881e3a1f03f0d,0x6b79c6b56b5633a1,0xb33b2f3a1f20d675,0x3b23b333b73b7337,0xb288238837b0d332,0xb223b9889330b550,0x1e00b550b0028823,0x2770023c4fa3f04d,0xc4f73072702a3f7,0xc998808c0011e030,0x82003b223b97790e,0x52f00d000b550b28,0x3f052f8288002c2f,0x990e08cc2f808281,0x1008c8c08c008c40,0x30df88ece30df0e0,0xf6b006b69c02990f,0x8086b56b6fd200b3,0x20d4f060d6b70702,0x7d90864d6b8086b5,0x23b02023807d900,0x20760eded00ed6cb,0x3b2910202913b210,0x83b9a3f52f209c31,0xb77968896993b83b,0x6193b993b49b3f97,0x693b83b83b6a7b0e,0x3b993b9d4f13f988,0xe93973b6aa0e619,0x19099881e1919191,0x88398bc8301b91b1,0x3fa93399332e9339,0xb33adad23f70f7b2,0xf30e962f3bc91e3c,0x5a9390b99e1fa9c3,0xe3c3fa990b33fa93,0x32f43fa3d3f0b0b0,0xb90b90b991e3ae3f,0xb990b39a40df9390,0x23b223b33f3fa0b0,0x3b23b223be4fcb3b,0xea51f933b95c3b93,0xa0e5a0bbbab40df0,0xa32f43faa22a0b0b,0x51faad2f53fbbbba,0xba3b223b93b6b3ba,0xf70f70faa6b3b6b3,0xb550badadc40dfe1,0xb950badadf3fe3f0,0xcb53f72fa3930b50,0xb530fcb0b50b904f,0x30b50b950b3d2f30,0x50b50b924f314fa9,0x9779393987bc780b,0xfa9ec19988997d93,0x977987bc78993306,0x3334fa9339893893,0x31bad7b34f06f51f,0xfbfb9f0b0b99310e,0x2c9f33b23b223b33,0x5c3b3b2b2f33b23b,0x33b223badd9f33b3,0x363fe2fbb7c0df22,0xb550baa1b6604006,0x9f0ebbaa16f22bb0,0xbe2fadbbf4f2ebbb,0xe2f3b223b6b3b6b3,0x6bbe2f6b3b6b3b,0xb550b51fad06606,0xb50badadfbf0ead,0x550b050dfbb26f35,0x305f36fe7f30b50b,0xf0e30b50b90b515f,0x300a2b46f2ba250d,0x46fa1b44a997712e,0x50b440b552b1ba1b,0x54054bb54bb4bb1e,0xb93b0e53b7e54545,0x30b35523b23b0b90,0x550b950b0e50e30b,0x997979910e93970b,0x6f81b81b5523b23b,0x79550b550b9966f5,0x393997791b90990e,0x56f71b779332ba99,0x1e89366f7791b7,0xe09e143341e30e03,0x651f41bcb40e01b3,0x9880023f6ad7b67b,0x376fa944f3930e93,0x3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w103,w85,w107,w2,w69,w89,w124],[w103,w85,w107,w2,w89,w124],[w85,w107,w2,w69,w89,w124,w150],[w85,w2,w69,w89,w124,w150],[w264,w85,w2,w69,w89,w124],[w85,w107,w69,w89,w124,w98],[w144,w85,w107,w69,w89,w124],[w118,w85,w107,w2,w69,w89,w124],[w290,w85,w107,w2,w69,w89,w124],[w144,w91,w85,w1,w69,w89,w124],[w85,w2,w69,w89,w124,w345],[w346,w85,w69,w89,w124,w98],[w144,w346,w85,w69,w89,w124],[w85,w2,w69,w89,w101,w98],[w85,w69,w89,w101,w98],[w85,w2,w69,w235,w89,w124],[w85,w2,w69,w310,w89,w124],[w148,w85,w2,w154,w69,w89,w124],[w148,w191,w85,w2,w69,w89,w124],[w347,w1,w2,w69,w89,w124],[w85,w348,w2,w69,w89,w124],[w85,w1,w349,w2,w69,w89,w124],[w85,w1,w349,w2,w89,w124],[w173,w1,w2,w69,w89,w124],[w85,w1,w2,w100,w69,w89,w124],[w85,w1,w2,w100,w89,w124],[w85,w1,w2,w69,w109,w89,w124],[w173,w1,w69,w89,w124,w98],[w236,w1,w69,w89,w124,w98],[w85,w1,w154,w69,w89,w124,w98],[w191,w85,w1,w69,w89,w124,w98],[w118,w85,w1,w69,w89,w98],[w85,w1,w100,w69,w89,w124,w98],[w85,w1,w100,w89,w124,w98],[w162,w85,w1,w89,w124,w98],[w85,w1,w69,w109,w89,w124,w98],[w159,w85,w1,w69,w89,w124,w98],[w144,w85,w1,w154,w69,w89,w124],[w144,w191,w85,w1,w69,w89,w124],[w118,w191,w85,w1,w2,w89,w124],[w350,w1,w2,w69,w89,w124],[w85,w351,w2,w69,w89,w124],[w85,w1,w2,w352,w89,w124],[w353,w1,w2,w69,w89,w124],[w85,w1,w2,w303,w69,w89,w124],[w354,w107,w1,w2,w69,w89,w124],[w354,w1,w2,w69,w89,w124],[w1,w69,w355,w89,w124,w98],[w356,w1,w69,w89,w98],[w144,w1,w69,w355,w89,w124],[w107,w1,w357,w69,w89,w124],[w358,w1,w69,w89,w124],[w107,w1,w2,w69,w238,w124],[w148,w1,w2,w69,w238,w89,w124],[w1,w2,w69,w238,w89,w124,w98],[w1,w69,w238,w89,w124,w98],[w144,w1,w69,w238,w89,w124],[w1,w69,w89,w359,w98],[w144,w1,w69,w89,w359],[w107,w1,w2,w69,w89,w359],[w1,w69,w89,w359,w360],[w361,w1,w69,w89,w359],[w88,w103,w1,w2,w89,w124],[w144,w88,w107,w1,w69,w89,w124],[w88,w1,w349,w2,w89,w124],[w1,w2,w69,w240,w89,w124],[w88,w1,w2,w100,w89,w124],[w88,w1,w2,w69,w109,w89,w124],[w1,w69,w240,w89,w124,w98],[w1,w69,w240,w89,w124],[w88,w1,w100,w89,w124,w98],[w88,w1,w69,w109,w89,w124,w98],[w362,w1,w69,w89,w124],[w363,w1,w2,w69,w89,w124],[w1,w242,w69,w89,w243,w124],[w1,w242,w69,w243,w124],[w1,w133,w242,w69,w89,w124],[w1,w133,w242,w69,w124],[w246,w107,w242,w69,w89,w124],[w107,w1,w242,w69,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 586) (nx := stop_x_5) (decHints stop_P 1834 [0x4f393193391e3817,0xf2fa925f399a1e95,0xba9925f44f739a0f,0xec0cfecec44991b1,0x42f88ec42f7d7dec,0x8997d90e80e913ec,0x4ecec1b9ec91b998,0xaa7b7ba1b1b67b4a,0xa1b1ba662ea46f2b,0xbbbb7d7daec0cfec,0xf1ff1f1ea64f42f,0x67b67b6a0ef1f0,0x676f2b2bad7b7bad,0x19adadecec00f2f6,0x364fec83830fcb94,0xf51f667bec771993,0xb1e311ad7b34f6f1,0xec1b3881b1b7d1b1,0x1ba1b66bb1b1191b,0x1b2b7b7b001b7d1b,0xe2b1b2b2b1b1b2b,0xbf1f00670f01b4e0,0x60f01b1b7b7b0e01,0xc9ec904bba0e060f,0x60f060f060f040e,0x90ecec86fecbb42e,0xe4bbbbabb32fa0e0,0xb4bbbbaecec96fa0,0x4ec4e9fbb400bb4b,0xfececa6fbb00bbbb,0x7d3344110ec0ecf7,0x808f3842f42f007d,0x1b1becec9ec111e3,0x1b1399880e1b7d33,0x93891b31989cb81b,0xb3b9cb93b223b993,0xb99cb97d0b950b33,0x7895d8ccbcb960fc,0x9cb7790902299878,0xec19988997d6b95c,0x911229f1f8ccbcb9,0xb2fb2f2210e210e6,0x7d7d1b2fb2f16b6b,0x2f8c60f60fb2fb2f,0xed93b90e0b93b99b,0xb90e3b90b1cf779,0xb8c99ec92b2e97d9,0xd1229622b8c8c2b2,0xe644bb6918c6b5e,0xd10e218c56a0e28c,0xba0e5a6b63fa3dae,0xa2b1a7d8c7d8c6b6,0x48caec86feca2ba1,0x8c3939252b8c8c2b,0x8f7b7baed0ea4a91,0x8ca0b0ba0e3ba0b1,0x8caec96feca2b0ea,0xcbb8c8c2bbda7d7d,0x7d68c2b8c73f82f8,0xb1b228c20a448c22,0x3ba3b0b0baa7b7bb,0xbeca2b0ea8ca0b3b,0xb2bbb7d8c7daaecb,0xba8c2b8c8c35f8cb,0xdfbba1b40ebb07b1,0xbb7ba1ba01b7bb50,0x40b40b4b6fbb4bb,0x1b66400e404040b0,0xb6b2bbb81fbbd2f4,0xcec2b64f1b6642b6,0x5ed0228c42bb6f4e,0xd048cbb4a1bbb26b,0xed00e21b8c0e42bb,0xba0e5a6bf4fa2cfa,0x35f8ca0e28c8c6b6,0xece9feca2ba0a2b0,0x442bbda7d8c7d8ca,0x1b04a48c2b8c28f,0xa6bbbabba668c1e4,0xc282f8ca6b6b4454,0x7da44bb4a2ba8c28,0xb5bbabba668c7d8c,0x8f8ca6faa1b273f6,0xfa6b5a1ba7bbb7b2,0xf0ad7b07b051ff7,0xad7b06f051f007b7,0xb223b99b6f0e30e4,0xb950b30b0b9cb93,0xcb959878782ba9ec,0x9ec19988997d9577,0x557710e7155442ba,0xcbcb1cbcb160f60f,0x3b99cbcb2b2becec,0x70b0b770b2b93b22,0x2ba9ec2b9960f0b7,0x7887117178911919,0xe1881198833b223b,0x301b1b2e10b550b0,0xe64642e07b01b443,0x2b0b440b0042b440,0xb441e04000e2b22,0x3b4403b01e40b466,0x50501b01b406044,0x3b1e54646546464,0xb003e64e064003b,0x938896220e90b44,0x93993939396b95c9,0x2b3e60e29e6332ba,0xe91e6b5e61e6b1e,0x937393978bc87988,0x91b9cb911c6fa937,0xf9f874f623b23b91,0x44bbaa0a0a44cb22,0x40b66438f4466046,0xb63b66dc223cf0b4,0x6f070f051f664663,0xb440b1e6060670fc,0xb441ba1ba4466440,0x60b464641e50b440,0x41e52e46465460b4,0xe642be63b0e6443b,0x1e41b2b1b2b3e620,0x889695c0e91e45e6,0x3993939394959393,0xa2ba446644332ba9,0x64641e56b445442b,0x52e46465464466b4,0x1e41e2b3e64ee61e,0x9cb2e90af91e45e6,0x67b60bdd6fa33889,0x61b2bc6f7bf1f51f,0xb660e265d68c6d6f,0x6aa66a116b6b0e6c,0x3b63b1e64a2929a6,0x6a6a640b63b0b40b,0xf0e68282a240e646,0xb3b63b0b0b6a77f9,0x62b65660e2668c60,0x6b6b66546674f63d,0xf85264a6644a116a,0xa28ca446b5f9f84c,0xa1e40262a21ea4a2,0xa7b7b3cf4464645f,0x660b3b3b63b0b0b4,0xb464640e6dcaa48f,0x1e4bb442ba2b2ea2,0x446446464464645f,0xb663b0e4adca58f6,0xf41af42b48c2e463,0x2446b6b445446b38,0xe64aa4a0045fa40e,0x53cf62af0e6ae6f0,0x6006006e6f48f26b,0xf0bd60601e62626e,0x1e6b5e606b06b070,0xb48843b223b9119,0x40b0b477cb0b0b88,0xf2e184f59f14cb1e,0xe301b2022e02e159,0x5c5c6b1e1b116362,0x1b7e05e184f6e16b,0x1b6e11e1b5e30e0,0xb5c5c6b113663022,0xe11e1b1e301b1e06,0xe01e1b1e31e011bd,0xb0159f11e30e01b3,0x11b1184f59f1317,0x201a3300e1b11660,0x6b5c5c6b11366302,0x3301b1b11a0e1310]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w91,w1,w242,w69,w89,w124],[w244,w1,w69,w89,w124],[w1,w242,w154,w69,w89,w124],[w191,w1,w242,w69,w89,w124],[w245,w1,w69,w243,w124],[w245,w1,w133,w69,w89,w124],[w245,w1,w133,w69,w124],[w246,w1,w69,w89,w134],[w246,w245,w107,w69,w89,w124],[w1,w133,w2,w69,w243,w124],[w246,w107,w2,w69,w243,w124],[w1,w69,w243,w124,w98],[w144,w1,w69,w243,w124],[w246,w107,w133,w2,w69,w89,w124],[w246,w107,w133,w2,w69,w124],[w107,w1,w133,w2,w69,w89,w124],[w107,w1,w133,w2,w69,w124],[w91,w1,w133,w2,w69,w124],[w133,w2,w69,w89,w124,w101],[w148,w133,w2,w69,w89,w124],[w137,w1,w133,w2,w69,w89,w124],[w103,w1,w133,w2,w69,w89,w124],[w1,w133,w69,w89,w124,w98],[w144,w1,w133,w69,w89,w124],[w1,w133,w2,w154,w69,w124],[w191,w1,w133,w2,w69,w124],[w133,w2,w69,w124,w101],[w148,w133,w2,w69,w124],[w137,w1,w133,w2,w69,w124],[w103,w1,w133,w2,w69,w124],[w1,w133,w69,w124,w98],[w144,w1,w133,w69,w124],[w107,w2,w69,w89,w124,w247],[w1,w2,w154,w69,w89,w124,w247],[w191,w1,w2,w69,w89,w124,w247],[w1,w2,w69,w364,w89,w124],[w1,w2,w69,w364,w124],[w248,w107,w2,w69,w89,w124],[w248,w1,w69,w89,w98],[w246,w137,w107,w2,w69,w89,w124],[w246,w103,w107,w2,w69,w89,w124],[w246,w107,w69,w89,w124,w98],[w144,w246,w107,w69,w89,w124],[w246,w69,w89,w101,w98],[w246,w2,w69,w235,w89,w124],[w148,w246,w2,w154,w69,w89,w124],[w148,w191,w246,w2,w69,w89,w124],[w1,w139,w69,w89,w124],[w246,w1,w154,w69,w89,w124,w98],[w191,w246,w1,w69,w89,w124,w98],[w141,w1,w69,w89,w124],[w144,w246,w1,w154,w69,w89,w124],[w144,w191,w246,w1,w69,w89,w124],[w246,w138,w2,w69,w89,w124],[w1,w2,w142,w69,w147,w89,w124],[w103,w1,w2,w142,w69,w89,w124],[w107,w1,w2,w249,w69,w89,w124],[w107,w1,w2,w142,w69,w250,w124],[w149,w107,w1,w2,w142,w69,w124],[w107,w1,w2,w252,w69,w89,w124],[w254,w1,w2,w69,w147,w89,w124],[w254,w103,w1,w2,w69,w89,w124],[w254,w107,w1,w2,w69,w250,w124],[w149,w254,w107,w1,w2,w69,w124],[w137,w1,w2,w147,w89,w124],[w137,w1,w2,w69,w89,w124,w150],[w266,w137,w1,w2,w69,w89,w124],[w137,w107,w2,w69,w89,w124,w101],[w144,w137,w107,w1,w69,w89,w124],[w1,w2,w69,w147,w89,w124,w150],[w264,w1,w2,w69,w147,w89,w124],[w148,w107,w2,w69,w147,w89,w124],[w107,w1,w69,w147,w89,w124,w98],[w144,w107,w1,w69,w147,w89,w124],[w214,w107,w2,w69,w89,w124],[w107,w1,w365,w69,w89,w124],[w107,w1,w2,w69,w89,w366],[w259,w103,w1,w2,w89,w124],[w259,w1,w2,w69,w89,w124,w150],[w144,w259,w107,w1,w69,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 586) (nx := stop_x_5) (decHints stop_P 1435 [0x5c6b11366302201a,0x9e03301b0e1a6b5c,0xad55fadf6f9e00e2,0x6f9c202013135e6b,0x66b5c5c6b66359ff,0x59f02203113659f3,0x55f0d6b5c5c6b663,0x8f1b9e02e136659f,0xb5e35e17b4e11e06,0xf1b3e03b03b011e7,0xf132e17b75f10065,0x1136631b3e194f75,0x2e11e1b1e31b551b,0x194f11e03af1b9e0,0x1e1b1e311b2e135e,0x8f7b1e050f2e01e3,0xe050e03af65f1e06,0x2b5e078f063e02b0,0xb62b62b2b6bb6bb0,0xb1131260df1012e2,0xb11b194f75f117b7,0xb11660078f1b0e01,0x100e1717cb7331b1,0x731e01b3e1cb130e,0xe301b1e01e1b1137,0xf011cb1cb1bcb1b1,0x11b1cb1317b01184,0xb3300e1b1133001b,0xb1b07b0cc1b01b01,0xbcc01b01b001b001,0xe2b1b2b1e1bbb7b7,0xb2b7b2b1b7b1b1b3,0xb2e01b01fe07b2b7,0x1e7b1e1b1e7b5e07,0x1cbcb118cb75f7cb,0xe11b3194f00e17cb,0x1801b331b1b33000,0xb1e31e00e1cbcb71,0x71b113101cb111e1,0xb1e31e00e1cb01b7,0x13101e1cb1bcb1bc,0x10b0b113301b771b,0x113e3004af1b2e01,0x1e1b4411b1e11e1b,0xb00b0b11a40df911,0x317f307f1b1b2b02,0x3933183938cb1e1b,0x1b01b07b01b35cf,0x40df66a01b4af1b0,0xb0b1b0e52b0b00b,0xbba4fbb27f2b222b,0x1e2b1e1b0e2b1b,0xf1b6e01b3e03b03b,0xb550b00c40df6651,0x31e1bad88fad83f0,0xc81307f31cbcb331,0x5d0cb05cf883183b,0xb2bcb1b3cb83f27f,0x3cb0cb5d00e3113c,0x4f8817f31bcb2bcb,0xe11e1b1e31e088fa,0x31e11e098f1b4e01,0xb1b01e1b11b4e13e,0x2b2b00e11b331b01,0x301e1b37f335af0,0x31b30e1b01b1b02b,0x62f05d5d033cb3cb,0xe35af31b2b2b1b3,0xe311347f6af62f,0xb2b2b1b362f05d5d,0xa8f0e362f37f0e31,0xb01b01b01b01b7af,0x1b001b1b98f1b001,0x1ba8fbbbb6af01b0,0x1e1b1e2b0e1b2b1b,0x9e01bee03e2b1b2b,0xe1b7afadad47f01b,0x1b1bcbcb1b2b115,0x91b2b1b337b1b01b,0x8f1cb951b69c1177,0xb2e171760d1b757b,0xe38383051e023b23,0xde11e50b550b111,0x6cf15e51e30e057e,0x1b110e71317b00e1,0xb2e0330057f1b011,0x2e03b3b2e03b4e0b,0x54554bb4bb5e057f,0xe38cb8afcb72e54,0xc1b3138cb97cfcb7,0xb01b7bcc7b1ba1bd,0x8cf2b0e1b57f1b01,0xed1b1b2b1b2b0066,0xb3e02e2b1bbbbbed,0xb0f1f070f01b0e07,0x1b1b006601b007b7,0x8f4af4e0bb00adad,0xbb2b4e00b0e00b09,0x431f42b2b3e04bb4,0x2b31f31f2b1e02b,0x801b1e01e130e11e,0x91cbcb1e1b111e38,0x7f1a40df31f1b07f,0x1b1b0ed1b1b01b1,0x1b01b08cf1b01b1b,0xed2b2b000e1b001b,0xb03b3b2b1b1b4e2b,0xe1bbbaafbb9af003,0x7fcca0cc02e1b2b1,0xf0bbdc09af9cbb42,0xa4f7b9cf007bb40d,0x202be0bbaaf0dbb4,0x6b6baf6acf06bae0,0x7b06acf1e6b66b6,0x6baf70f083f7b51f,0xf7bc8f007bc40df0,0x73997b7b0e3cb388,0xf1188eded3b8f30e,0xbcb33c8f9cf31f31,0x2023b808caf2007,0x3b4facb67f00283b,0x19b4fcaf3b80977f,0xf0385f0377b85f37,0x83b021df23769f77,0x7f121df07910e939,0x21df7bbcf9006098,0x9bcf121df37b1e04,0x95fa933939d8f30e,0xb97fa93dafa39499,0x70f6ac3f3eaf3a90,0x1ba0f44fe1f95fad,0x581b51b8b21dfa7f,0x91b941b99c21df0b,0xb40df6a1334a40df,0xb1b00ebb1baa4a7f,0x7b76fc40df695f2,0x9190987bc7807bad,0xfaf3998899a93977,0x8896220e933e8fa9,0x93939396b95c9393,0x9695c0e9332ba939,0x9393939495939388,0x9d8ff8f9332ba939,0xcfaf09fa3399cb2e,0xf51f0bdadaf1b555,0x9f61b2bc6fe8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w103,w107,w1,w133,w2,w69,w124],[w103,w367,w1,w2,w69,w89,w124],[w251,w103,w1,w2,w69,w89,w124],[w103,w368,w1,w2,w69,w89,w124],[w103,w1,w2,w69,w89,w124,w150],[w264,w103,w1,w2,w69,w89,w124],[w103,w266,w1,w2,w69,w89,w124],[w103,w18,w107,w2,w69,w89,w124],[w19,w103,w107,w2,w69,w89,w124],[w103,w107,w2,w69,w89,w124,w101],[w148,w103,w107,w2,w69,w89,w124],[w103,w107,w1,w69,w89,w124,w98],[w144,w103,w107,w1,w69,w89,w124],[w103,w107,w1,w2,w154,w89,w124],[w149,w103,w107,w1,w2,w89,w124],[w149,w103,w107,w1,w2,w124],[w103,w138,w1,w2,w69,w89,w124],[w269,w103,w1,w2,w69,w89,w124],[w103,w1,w2,w270,w69,w89,w124],[w271,w103,w1,w2,w69,w89,w124],[w103,w272,w1,w2,w69,w89,w124],[w278,w103,w1,w2,w69,w89,w124],[w103,w1,w2,w69,w89,w124,w279],[w280,w103,w1,w2,w69,w89,w124],[w103,w1,w281,w2,w69,w89,w124],[w103,w18,w1,w2,w69,w89,w124],[w103,w369,w1,w2,w69,w89,w124],[w103,w2,w69,w89,w124,w101],[w148,w103,w1,w2,w69,w89,w124],[w148,w103,w2,w69,w89,w124],[w103,w1,w339,w2,w69,w89,w124],[w370,w103,w1,w2,w69,w89,w124],[w103,w1,w313,w2,w69,w89,w124],[w289,w103,w1,w2,w69,w89,w124],[w103,w1,w340,w2,w69,w89,w124],[w103,w1,w2,w69,w89,w124,w98],[w103,w1,w69,w89,w124,w98],[w144,w103,w1,w2,w69,w89,w124],[w144,w103,w1,w69,w89,w124],[w288,w103,w1,w2,w69,w89,w124],[w103,w1,w2,w154,w89,w124],[w149,w103,w1,w2,w89,w124],[w103,w1,w2,w121,w69,w89,w124],[w118,w103,w1,w2,w69,w89,w124],[w103,w1,w2,w69,w295,w89,w124],[w290,w103,w1,w2,w69,w89,w124],[w148,w107,w2,w69,w89,w150],[w107,w1,w69,w89,w150,w98],[w107,w1,w2,w69,w250,w124,w150],[w149,w107,w1,w2,w69,w124,w150],[w107,w1,w2,w146,w69,w89,w124],[w1,w69,w89,w150,w98],[w1,w2,w154,w69,w89,w124,w150],[w149,w1,w2,w69,w89,w124,w150],[w1,w2,w146,w69,w89,w124],[w107,w296,w2,w69,w89,w124],[w107,w1,w2,w297,w69,w89,w124],[w264,w107,w1,w2,w69,w250,w124],[w264,w149,w107,w1,w2,w69,w124],[w1,w2,w297,w69,w89,w124],[w264,w1,w2,w154,w69,w89,w124],[w264,w149,w1,w2,w69,w89,w124],[w371,w107,w1,w2,w69,w124],[w371,w1,w2,w69,w124],[w299,w107,w1,w2,w69,w89,w124],[w148,w107,w2,w69,w89,w101],[w107,w1,w69,w89,w101,w98],[w299,w107,w2,w69,w89,w124,w101],[w299,w107,w2,w69,w89,w124],[w107,w2,w69,w89,w101,w98],[w107,w69,w89,w101,w98],[w107,w2,w154,w69,w89,w124,w101],[w118,w107,w2,w69,w89,w101],[w107,w2,w108,w69,w89,w124],[w107,w2,w294,w69,w89,w124],[w148,w107,w2,w154,w69,w89,w124],[w148,w107,w2,w69,w250,w124],[w148,w149,w107,w2,w69,w89,w124],[w148,w149,w107,w2,w69,w124],[w372,w1,w2,w69,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 586) (nx := stop_x_5) (decHints stop_P 1107 [0x87f354f362f71cb3,0xb33b0bf231dfccf0,0xf1bc21df03baa323,0xb1b51b1bdcf2bf1b,0x9f4bf33bf25f3580,0xb31df91b1b43ecf1,0xfcb30b2b1b0b530b,0x1df5bf3d31dfc31d,0x7f6bfcb030acb7f3,0x3313a141dfa1d7f6,0x7fcf37bfc3f121f1,0x441df3bf91b3cbcb,0xfaa2b1b1bbb1b7b6,0x541df7bfaf31df4b,0xf2f09fe1f07b07b6,0x780e930e978641df,0xcb3cb3e3741df3cb,0xfb31df19fbcf77f3,0xdf541df441df33d7,0x3cba20e937378641,0x3b2841df03b841df,0xdf23cbb4fcb33b5d,0xf30941df3b25d941,0x35c41dfb41dfa41d,0x3cb5bfe41df8bfcb,0x2b051df0bf41df1b,0x3cbecf0b0b5f41df,0xbf0b1b5a5f9bf52b,0xb551df29f351df39,0x51df13b293bcb5d3,0x10bcb2b0b3751df6,0xf951df851dfa40df,0xbf330b0b113313c3,0xdfd51df39fb51dfa,0x73a40df4e349fe51,0x3199334439191494,0x61df0b0b1b1b37f,0x61df33261df161df,0x1dfcb03b23b223b3,0x7fcbd7f33b23b246,0x23b3b3fd3b303b2d,0x1df023b6262ccf30,0x61df303b5c5c3b56,0x50b03b223bc40df6,0xfabf861df22761df,0xea007b3a61df79,0x51df1b1ba8f46bb,0x61df0b55a5f50b0b,0x51dfbbaac61df22b,0xd61dfbb061df39fb,0xdff61dfe61dfbbbb,0xdf271df171df071,0x23b6b3b6b3b79fc4,0xf6b3b6b3b79f03b2,0xe1f7b007bb40df79,0x50b007af66ad051f,0xdfd51dfd6f23f0b5,0x71dfadad371df161,0xdf571df350b50b4,0x8bc83e51df50b0b4,0x49fcb9cb95cf8839,0x3371dfd61df261df,0x3883cb399671df0e,0xdf561dfcb361df1e,0xb771dfcb471dfe61,0x3871df30b530b550,0xbf61dfa71df971df,0xfcb0b90b5b71dfc,0xdf0b3071df30b533,0xf1bf350b1b0b3c71,0xb1b4541e71dfd71d,0x9f71df0e9771df50,0x1df1b91b93bf9919,0xbfaa7f0ea181df08,0x1b2baa55a0b1e1b4,0xdfaa0a9d2b01ba2b,0xa2b481df381df281,0xdf73081df1b08d1e,0xf73181df19f1b281,0xfb21df0b81b9381d,0xb0cfa37481df91ec,0xb551ba1ba2b1ba1,0xfc0f581df3e50b55,0xfe5781df5681dfc0,0x1b581df3b0e53b03,0x8581b5faf1b41435,0xb90b93681df881df,0x5781df1e523b23b0,0x550b950b30b0b31e,0x995c79bc975981df,0x797792b900e9591b,0x980ba81df21f2ba7,0xf1b7919b81df5993,0x1b1bd81df21fc81d,0xdf1bc81df3a81df3,0x523b23b998989b31,0xb550b1b881b991e,0xb88955f81dfe81df,0x1df8891b8e81df81,0x90977333e791bf8,0x1e701b1b91b93939,0x3e09e11e1b1e31e0,0xa90e170b1e30e01b,0x113910e939900b0b,0xf0a00bb44a0a3319,0xa0e0a0aa6b6bab7,0x8d1ea00ebb0a0a2e,0xf21f00119091df10,0xb2b115d5d1e7191d,0x33a21f291df21fa2,0xabfa0aa0391df21f,0xe0a0a0a0a0aa0a00,0x491dfbbbb1b007b2,0x1ea691dfa591df0,0x7bfabb32fa097b7b,0x291df091df0e039f,0x91df0ea791dfab7f,0xebbc0fbbbb991df8,0x1dfbb57f00a91df0,0xd91dfbbaac91dfb9,0x91dfe91dfc0f009d,0x8d2b0a1dfc0faaf,0x13991df49f137b0a,0x2b31baa441a1dfcb,0x1f3e3391df2e392b,0xf491df1e011fcf32,0x31142f42fa91df42,0xb2b2e31a1df93377,0x1b01bf71df33cbc,0x1b991b1b2b2b7b1b,0xb71b1b3311b1b0e7,0x7b7b773261df199c,0x2a1df1e31b31b1e3,0xf30f3330f081df3,0x61df91b7791b1e33,0x2e37b7b770e31b33,0xdf3441df2e311b1b,0x3b223b990e30f181,0x930b950b3933b3b9,0x335da]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w373,w1,w2,w69,w89,w124],[w374,w107,w2,w69,w89,w124],[w375,w107,w2,w69,w89,w124],[w107,w376,w2,w69,w89,w124],[w377,w107,w2,w69,w89,w124],[w107,w1,w2,w378,w69,w89,w124],[w107,w1,w2,w378,w69,w124],[w149,w289,w107,w1,w2,w69,w124],[w174,w1,w2,w69,w89,w124],[w105,w1,w2,w69,w89,w124],[w107,w160,w2,w69,w89,w124],[w112,w107,w2,w69,w89,w124],[w107,w1,w2,w69,w250,w124,w98],[w149,w107,w1,w2,w69,w124,w98],[w107,w1,w2,w100,w69,w89,w124],[w107,w1,w2,w100,w89,w124],[w162,w107,w1,w2,w89,w124],[w107,w1,w2,w69,w109,w89,w124],[w107,w1,w2,w69,w109,w124],[w174,w1,w69,w89,w124,w98],[w105,w1,w69,w89,w124,w98],[w107,w160,w69,w89,w124,w98],[w112,w107,w69,w89,w124,w98],[w107,w1,w154,w69,w89,w124,w98],[w107,w1,w69,w250,w124,w98],[w149,w107,w1,w69,w89,w124,w98],[w149,w107,w1,w69,w124,w98],[w118,w107,w1,w69,w89,w98],[w107,w1,w100,w69,w89,w124,w98],[w107,w1,w100,w89,w124,w98],[w162,w107,w1,w69,w89,w124,w98],[w162,w107,w1,w89,w124,w98],[w107,w1,w69,w109,w89,w124,w98],[w107,w1,w69,w109,w124,w98],[w159,w107,w1,w69,w124,w98],[w144,w107,w1,w154,w69,w89,w124],[w144,w107,w1,w69,w250,w124],[w144,w149,w107,w1,w69,w89,w124],[w144,w149,w107,w1,w69,w124],[w300,w107,w1,w2,w69,w124],[w379,w107,w2,w69,w124],[w107,w380,w2,w69,w89,w124],[w290,w149,w107,w1,w2,w69,w124],[w381,w1,w2,w69,w89,w124],[w382,w107,w1,w2,w69,w89,w124],[w382,w1,w2,w69,w89,w124],[w107,w383,w2,w69,w89,w124],[w384,w107,w2,w69,w89,w124],[w107,w302,w1,w2,w69,w89,w124],[w107,w1,w2,w69,w385,w89,w124],[w107,w1,w2,w69,w385,w124],[w107,w386,w2,w69,w89,w124],[w107,w1,w2,w303,w69,w89,w124],[w1,w69,w89,w124,w387],[w1,w388,w69,w89,w124,w98],[w1,w69,w89,w389,w124],[w1,w69,w89,w390,w124],[w144,w1,w388,w69,w89,w124],[w369,w1,w2,w224,w69,w89,w124],[w148,w1,w2,w224,w69,w89,w124],[w1,w2,w224,w69,w89,w124,w98],[w1,w224,w69,w89,w124,w98],[w144,w1,w224,w69,w89,w124],[w288,w1,w2,w224,w69,w89,w124],[w1,w69,w89,w391,w98],[w1,w2,w304,w69,w89,w124],[w91,w1,w69,w89,w101,w98],[w91,w1,w2,w378,w69,w124],[w1,w2,w69,w89,w165,w124],[w91,w149,w1,w2,w69,w124,w98],[w91,w1,w2,w100,w69,w89,w124],[w91,w1,w2,w100,w89,w124],[w91,w1,w2,w69,w109,w124],[w1,w69,w89,w165,w124,w98],[w91,w149,w1,w69,w124,w98],[w118,w91,w1,w69,w89,w98],[w91,w1,w100,w69,w89,w124,w98],[w91,w1,w100,w89,w124,w98],[w91,w162,w1,w89,w124,w98],[w91,w1,w69,w109,w124,w98]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 586) (nx := stop_x_5) (decHints stop_P 1916 [0x93b3b33b223b7887,0x33a0e30b550b1881,0x79191987878335da,0x1fa95c0988229397,0x1b779190e1cb133f,0x1b305c5c1188221,0x7113191133221a33,0x920e723301b1b117,0x1df2b997797b910e,0x3309d7f99220e93a,0x1122962335daad7f,0xfa10e21a22a1e7b9,0x5d5da1a5d17b7bd7,0x1df37b3600775daa,0x3b90e0b93b997b56,0x3b90b2b94a1df889,0xb72272ba92b0b90e,0x88761df3ba0e0ba3,0xbaa0b3b3b0b1771a,0x72bbd2baa2ba2ba2,0x2e95590992297272,0xa997b7b997792b91,0xbbf5a1df2baa2b2b,0x217b71713190e1a1,0xb7b1e301b3055112,0xa1df7b35a1dfbb07,0xf9a1df3078a1df37,0x1df69f3bbfbbbb69,0x61df9ba1df9623aa,0x60df6b5a61df66a7,0x72b1b591df2ba19c,0xaaa1df7a1dfca1df,0xada1dfa56a0e2a6a,0xba0e5a6b2baea1df,0xba2bac60df1ea6b6,0x2b0ea691df2b0ea2,0xb1dffa1df2baa2b,0xb3362263cb6e3838,0xb1e3e60dfa36b556,0x6b51229522baa33c,0xb7b2ba1b7b7b917b,0xbaa55a10e21a22a7,0xa2b12ba7baf60df7,0xd332ba2baa2ba2b1,0x2ba1b1df660ea2bb,0xb0ea0b0ba0e3ba0b,0x2baa2bbdaa791df2,0x20a66b61dfa227ba,0xb3b3ba3b0b0ba1b2,0xbd1ea891df2b0ea0,0xfaa3b1dfa2b1df2b,0x1b7b0e2aa2ba4b1d,0xba2baa22aa0e5a1b,0x1b1ba7b8d8daa7b7,0xaa2bbd6b1df5b1df,0xfa9b1dfcbfa7b1df,0xa1ba1ba2baaab1d,0xa1b7b7b01b07b07b,0x1bbbbb221b0e5a00,0x1eacb1dfabb1df2b,0x81dfd61df4064a00,0x7b7bbb991dfa1b45,0x281dfbbdb1dfbbbb,0xebb1bbb000ebb30f,0xf2ebb5b1dfbb30f0,0x1dffb1df1ebbeb1d,0xba01b67b7bbbbb0c,0x81dfe61df61b2ba1,0xbbb01b1b0ebbcc46,0xbbcc1c1df3ebb00b,0xf381dfbb541df0e,0xb6b1dfbb30f2ebb3,0xf4569fadbbdbf0eb,0x2b02b452b543c1d,0x1f8d02b2b1b1b57f,0xb1b071df66d2f2b8,0x1b2b64f2b6b6b2b1,0xbbbbb2b2b1b81f2b,0xab61dfa4c1dfa1e2,0x2b1df26b5171df44,0xbb1dfb91df2ba1ba,0xfeb1df01b5c1dfcc,0x7c1df6c1df2bbddb,0xba9c1dfa8c1df0ea,0xe2aa6b6ba0e5a6b2,0xea2ba2ba3b1dfaa0,0xcb1df3eac91df2b0,0xdf2bbdbc1dfac1df,0xadc1dfacc1dfa6c1,0xba1ba6ec1df6a2ba,0x5271df66a1b8dbbb,0xbbbb7b1dfbb2ba6b,0x6fc1df66c1df2bbd,0xc1dfbd2bbbbba2ba,0xb6ba0e5a6b2b1ea6,0x1df2b0ea2baa22a6,0x2aa2b1eacbf1ead9,0x2ba1b4b1df26b502,0xcc1df9b1dfe91dfa,0xa0e5a00e21baacca,0xf2ba0a2b02baa22a,0xbbaaab1df1eaf91d,0xc1dfa7c1df2bbdbb,0xb07ba2ba2baccaad,0xe5a7b7baccbbbb07,0xa0a1df2ba2ba22a0,0x51f7b7baa2bbd1e,0x7bad70f0371df606,0xd1dfadad7b7bbb2e,0xad07b007badad7b0,0x51f0060e7bad30f,0x69f1e7b471df6e8f,0xbad00adad0e0adbb,0x1ead641dfadad1e7,0xe37b3377114e730f,0xd1dfdb1df2a1df1,0x1e1b1e31e09e10e7,0x1cb1e30e01b3e0,0x19117b011b1b1188,0xf41b3301b1b17171,0x9771df1bebf3a81d,0xb3930b0b93b223b9,0x7178332ba930b950,0x190b0b33b223b788,0xe30e2b30b550b188,0x995398895c70e871,0xb1332ba939779190,0x11b77917b00e1c,0x71751e301b551188,0xcb914519193c1df1,0x52b1515130f30f0e,0x2b12b30f2b2b30f5,0x1a0f771e2b130f,0xb1e713117b015511,0x1b719454930b3301,0xe01e6b1e7bde0ebf,0xe06040e21e01e6b1,0xb67b7b41e01bcc0,0x1b7b7b2b222b0b55,0xb01b002b2b1b2b0e,0x1b01b7b0cc1b1b01,0xcc001b001b01b01b,0x2b1e1b1e2bbb7b7b,0x1b7b1b7b2b7b2b1b,0x7bee03b03b1b1b7b,0x1e6b1e01e6b1e01e,0x1e03b03b0e020200,0x67b7b60e07b3e01b,0xdf1b1b7b7b0b550b,0x4912b0bcb0b7b2d1,0xb07b23b23b191949,0x4d1dfcb223d1df50,0xbbbbbccccaa0a0a3,0xdc6bb01b7bcc47b7,0x2289f0b55dc50b0b,0xdfdcdcbb7b7bbbdc,0xb3b6b3b1e7bdc6d1,0x34f070f051fcc7b6,0x70f0e07b61e7b70f,0xcc70f0e7b0b550b6,0x1ba1ba50b050b50b,0x50b552b1b7b7bcca,0xf5cc7b7bcc1e50b5,0x3b0e53b03fe57d1d,0x23b23bcbcb0b90b9,0xb770b1e57d1df1e5,0xd0a55cbcb0b770b0,0xb6ba9d0a00bb44a9,0xa00ebb0a2e0a0aa6,0x7b5d7b22a7b07b1e,0x7b7ba7b777ba11cb,0xa0b3b7b7ba7b2929,0x3d1df7ba0b7b3b0b,0xb3b0b72722bbd8a8,0x9d1df7b8d1df30b3,0xa3d1df7ad1df7623,0xf72b1b6b54d1df66,0x2a6aa9d1df3dbd1d,0xd1dfacd1dfa56a0e,0xa6b6ba0e5a6b2bad,0xd2baa2b2b0ea2b2e,0xb27b27ba7bed1df3,0x7baa7b11a7b552b7,0x2a2a2ba2bbd337ba,0x1df2bbd6a689f1ea,0xb027b2aa0e1dfafd,0x3b3b7b3b0b0ba7b7,0xebbccbbcc1e7b0b,0xdf0ebb7b7b00cccc,0x7bbb2e1df1ebb1e1,0xb00452b5481f457b,0xf2b81f7b02b2b1b1,0x6b6b2b1b1bdc6681,0xbbbbb2b1b1b81f2b,0xa89f7b3e1df7b1e2,0xfd1df26b56d1df44,0xf5e1df01b4e1df7b,0xa6e1dfdc2bbd2e1d,0x2ba8e1dfa7e1df0e,0xe2aa6b6ba0e5a6b,0xf1ea2b0ea0e1dfaa,0xadc2bbdae1df9e1d,0xa2baace1dfabe1df,0xe5a6b2b0ea6adc6,0xbbbba2ba22a6b6ba,0x2b3ea2b1eadcbd2b,0x27b27ba0e5a2b1ea,0x1df2bbdbbbb1ea00,0x1e7baace1dfa6e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w144,w91,w149,w1,w69,w124],[w91,w1,w2,w69,w385,w124],[w148,w305,w2,w69,w89,w124],[w305,w1,w69,w89,w124,w98],[w144,w305,w1,w69,w89,w124],[w305,w1,w2,w154,w89,w124],[w1,w2,w154,w69,w89,w124,w345],[w346,w69,w89,w101,w98],[w148,w346,w2,w154,w69,w89,w124],[w346,w1,w154,w69,w89,w124,w98],[w144,w346,w1,w154,w69,w89,w124],[w1,w2,w154,w69,w89,w101,w98],[w191,w1,w2,w69,w89,w101,w98],[w1,w2,w108,w69,w89,w98],[w1,w2,w100,w69,w89,w101],[w1,w2,w100,w89,w101],[w160,w69,w89,w101,w98],[w112,w69,w89,w101,w98],[w1,w154,w69,w89,w101,w98],[w191,w1,w69,w89,w101,w98],[w1,w108,w69,w89,w98],[w1,w100,w69,w89,w101,w98],[w1,w100,w89,w101,w98],[w162,w1,w89,w101,w98],[w1,w69,w235,w89,w101,w98],[w392,w1,w69,w89,w101,w98],[w1,w69,w109,w89,w101,w98],[w159,w1,w69,w89,w101,w98],[w137,w2,w154,w69,w89,w124,w101],[w1,w2,w306,w154,w69,w89,w124],[w1,w2,w306,w69,w89,w124],[w1,w2,w154,w108,w89,w124],[w1,w2,w154,w69,w235,w89,w124],[w138,w2,w69,w89,w124,w101],[w1,w2,w69,w89,w307,w124],[w118,w1,w2,w69,w235,w89],[w1,w2,w306,w69,w235,w89,w124],[w234,w1,w2,w69,w235,w89,w124],[w234,w1,w2,w69,w89,w124],[w308,w1,w2,w69,w89,w124],[w1,w2,w154,w294,w69,w89,w124],[w191,w1,w2,w294,w69,w89,w124],[w309,w1,w2,w69,w89,w124],[w1,w2,w154,w69,w310,w89,w124],[w149,w1,w2,w69,w310,w89,w124],[w393,w1,w2,w154,w69,w89,w124],[w1,w2,w394,w154,w69,w89,w124],[w148,w137,w2,w154,w69,w89,w124],[w148,w395,w2,w154,w69,w89,w124],[w148,w188,w2,w69,w89,w124],[w148,w138,w2,w69,w89,w124],[w148,w214,w2,w69,w89,w124],[w1,w396,w2,w69,w89,w124],[w1,w397,w2,w69,w89,w124],[w1,w2,w69,w89,w301],[w398,w1,w2,w69,w89,w124],[w347,w348,w2,w69,w89,w124],[w399,w1,w2,w69,w89,w124],[w160,w1,w2,w154,w69,w89,w124],[w160,w1,w2,w69,w89,w250,w124],[w191,w160,w1,w2,w69,w89,w124],[w149,w160,w1,w2,w69,w89,w124],[w111,w1,w2,w69,w89,w124],[w1,w2,w168,w154,w69,w89,w124],[w1,w2,w168,w69,w89,w124],[w118,w1,w2,w154,w69,w89,w98],[w1,w2,w154,w100,w69,w89,w124],[w1,w2,w154,w100,w89,w124],[w1,w2,w154,w69,w109,w89,w124],[w188,w2,w69,w89,w124,w98],[w1,w2,w100,w89,w250,w124],[w1,w2,w69,w89,w155,w124],[w1,w2,w69,w89,w170,w124],[w118,w191,w1,w2,w69,w89,w98],[w191,w1,w2,w100,w69,w89,w124],[w191,w1,w2,w100,w89,w124],[w1,w2,w69,w193,w89,w124],[w149,w1,w2,w100,w89,w124],[w149,w1,w2,w69,w109,w89,w124],[w118,w1,w2,w69,w109,w89]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 586) (nx := stop_x_5) (decHints stop_P 1835 [0xbad7b70f7bbb0e7b,0xcb2bcb7b7b0070f7,0xb3772b2b11552b0e,0xb000b0b391e11b31,0x60041b33de1df1b1,0x22b0b550bbb46a00,0x1df01bbb1b0e02b2,0xe2b1b2b1b1bbbee,0xf3e01b1e03b03b00,0xb0e00b550bad6651,0xbc811b1badfe1df1,0xe1df31cb31388318,0xb33fe1dfee1df00d,0xd00bb2e04941b2bc,0xbb2b2e00b0e00b09,0xb3e03e2b1e0bb01e,0xf91cbcb1e02b01e2,0xc0ee1df4a040de1d,0xfe1df651f060bbd,0xf1df66b06b00a70f,0x606b6b0a061f1df0,0xf000b0b1e062f1df,0xc3b03b5c03b0491d,0x5c05c05c0040e05,0x5c55bb0f1df66004,0x86fbba2b93f1df95,0x6b2b591df0e2ba2b,0x546b50b40b5c0b6b,0xf556b6b555c56b54,0x2e5bb2f1dfbb1f1d,0x2b4f1dfa556b5c6b,0x2ba2b691dfa2b2ba,0x56b555c6b50e6b2b,0x6b0e56b55c6b56b5,0xf7f1df6f1df5f1df,0x2ba2b96fa5e58f1d,0xb2b2ba2b791dfa2b,0x1dfbb9f1df0e00e6,0xe56b6b0e5005bbaf,0xe06b0556b6b55000,0xe00b0bf1df2e0bb3,0xbb51e01ebb5000b0,0x1e00e56b6bcf1df5,0xfdf1dfa3e056b6b5,0x91dfbbbb0bb0a032,0xbc0fbb9f1df44bb9,0x6bef1dfbb00bb44b,0xbb4c0fbb4ff1df6b,0x102dfbbbb002dfbb,0xac0f0e0bba680fbb,0xbb44bbc0f202df,0xbb302df6b6bc0fbb,0xbbaf1df44bbc0fbb,0xbb402df0ebb44c0f,0xbb0b040b0bb67b,0xbb0bb0a91dfbb004,0x55d1f2ebb1e0502b,0xbb4bb4002dfbb6bb,0x2dfbb454502dfbb,0x6f802dfa702df556,0xa2be9fbba02b0a09,0x56b6b2bb91df0e2b,0xfef1df6b6bbb52b5,0x1f5d1f902dfc0fc0,0xbb102df4453b060d,0x5502df5bbbb402df,0xa02dfbb546b6b42e,0xb2ba2bb02dfa61e5,0x6b2b2ba2bc91dfa2,0x1df52b56b56b550e,0x2dfd02dfc02dfcf,0x5bb2e5d1f5f02dfe,0x6b1e56b6b012df3e,0x4bba42b2b40e56b5,0x5bb5bb54554bb4bb,0xe6b2b2ba2bd91dfa,0x6b6b5e56b6b52b50,0xb6556b6b570df1e5,0xd0b00b00b9d9d00b,0xebb4bb4bb053e09,0x56b6b50c0f00550,0xf0e0b0e00e5c0f0e,0xc0f00bb44bb9d0c0,0x3e0c0f0bb56b6b50,0x50e0c0f5500ebb05,0xdf112dfa2ba6f00e,0xfe91dfa02b0a0791,0xe52b6b6b2baf91d,0x2df4212df4ef1df,0xb55012df5a02df56,0xb6b1e5c0f50056b6,0x2ba55670df55c0f6,0x4c0f312dfac0f0e0,0xf50056b6b412df4,0xa1dfc0fa2bf7f5c,0xe5702df556b6b2ba,0x349f1556b56bc0f2,0x3512df1cb33df1df,0x2df23b23b0b90b93,0xb0e3812df712df61,0x31a1df11330b950,0x2dfb50df0f1df0,0x471717b50dfb50df,0x2df8381833773554,0x3250df0b0b113351,0xa12df202df912dfa,0x70b73399774e37ba,0x2dfb12df23b23b0b,0x181338381e3a0fc1,0xb335544350b950b8,0x53388556b6b330b0,0xf08f138812df3385,0x3b223b711733812d,0x50b11388313812df,0xfe12dfd12df330b5,0xb223b98890e3512d,0xb0b550b1b1b58893,0xb1b022dff12df1e1,0x3f12df77971b69c1,0xdf760d1b757122df,0xb1b3b223b9779022,0xf1b1b0b550b58891,0xf88981b322df222d,0x1b858422df1b222d,0x56fe81df1b322df8,0xb4f12df222df969c,0x9cbcb343261df19c,0xb80b80b907fde1df,0xd0f779488969a990,0xb440b990b191949,0x7122df97b90b70b7,0xb990b19a40df9397,0xb80b80b33522dfa0,0x91949422df9889a0,0x2e18787440b990b3,0xb1138893b223b1b,0x7273301b00300b55,0x168863b223b0e162,0x5c696601b0b550b1,0xb3a1df9669669669,0x5c8e66b9592b2b92,0xb223b991e58e6566,0x90b950b277208893,0x779cb90220e96a5d,0xe9cb997d6b95c9cb,0x95d8ccbcb960fcb0,0x928823b3b92293b9,0xa5d97b90b950b088,0x88940262b9cb947b,0x756b20095a1df62b,0x982b8640290972b,0x3b223b7227bbf642,0xb2e10b550b113883,0xf2dc9c41e301b301,0xb19193d722df622d,0xf9c0bdc3b0b9c0b3,0xa22df0d922df822d,0x863d3d0b3b3b0b4d,0xe4626cb6b6b66b6,0x9c6722df70d7279c,0x1f1df2ba2ba270df,0x9c25dc69c26970df,0xc270df9c9c270df4,0x6b556b660d727279,0xc452c22df77b22df,0x4a6aa6622df88289,0x42e67b67b2e63939,0x86868d22dfa0e646,0x7a1df6fd6677b77b,0x2b62b66d22df6a3d,0x26262566fd6644bb,0xb6b660d64d3d3d64,0xa1df6fdfd6654666,0x67b2e64bb19197b8,0xb63b0b40b3b63b7b,0x2fd267b40e646640,0xb0b0b672720e6828,0x7b19190d7b0b3b63,0x3b0b0d0b3b7b7b0d,0x22df9c0e7b0d0b7b,0x2dff22df80d80d8e,0x860b3b3b0b828203,0x762032df6b66b6b6,0xa6132df7449c9c72,0xd563d0e20d6a2b2b,0x556b669c3d0e20d0,0xa70df2f1df3d0d6b,0x2df0e3d0d0d3d40d,0x9a1df191964d3d23,0xb40b3b664bb8d1df,0x824d2644d60b63b0,0x3b0b4d779c3d6682,0x6262466a62b60b3b,0xdf64d6b6469c6fd6,0x4d6644bb9d1dfaa1,0xd46b59c828527764,0x5446b6b55332df84,0xb5c0b5c52b2b335c,0xb6b886b55c6b0b50,0x6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w173,w1,w2,w100,w69,w89,w124],[w320,w1,w2,w100,w69,w89,w124],[w320,w1,w2,w69,w89,w124],[w1,w2,w168,w100,w69,w89,w124],[w1,w2,w100,w69,w89,w106,w124],[w169,w1,w2,w100,w69,w89,w124],[w102,w1,w2,w100,w69,w89,w124],[w102,w1,w2,w69,w89,w124],[w173,w1,w2,w100,w89,w124],[w320,w1,w2,w100,w89,w124],[w1,w2,w168,w100,w89,w124],[w1,w2,w100,w89,w106,w124],[w169,w1,w2,w100,w89,w124],[w102,w1,w2,w100,w89,w124],[w174,w1,w2,w69,w109,w89,w124],[w207,w1,w2,w69,w109,w89,w124],[w207,w1,w2,w69,w89,w124],[w1,w2,w168,w69,w109,w89,w124],[w1,w2,w69,w109,w89,w316,w124],[w208,w1,w2,w69,w109,w89,w124],[w208,w1,w2,w69,w89,w124],[w202,w1,w2,w69,w109,w89,w124],[w160,w1,w154,w69,w89,w124,w98],[w160,w1,w69,w89,w250,w124,w98],[w191,w160,w1,w69,w89,w124,w98],[w149,w160,w1,w69,w89,w124,w98],[w162,w160,w1,w69,w89,w124],[w162,w160,w1,w89,w124],[w160,w1,w69,w109,w89,w124],[w400,w1,w69,w89,w124,w98],[w111,w1,w69,w89,w124,w98],[w112,w1,w154,w69,w89,w124,w98],[w191,w112,w1,w69,w89,w124,w98],[w112,w1,w100,w69,w89,w124],[w112,w1,w100,w89,w124],[w137,w1,w154,w69,w89,w124,w98],[w140,w1,w69,w89,w124,w98],[w395,w1,w154,w69,w89,w124,w98],[w1,w168,w154,w69,w89,w124,w98],[w1,w168,w69,w89,w124,w98],[w114,w1,w69,w89,w124,w98],[w118,w1,w154,w69,w89,w98],[w1,w154,w100,w69,w89,w124,w98],[w1,w154,w100,w89,w124,w98],[w162,w1,w154,w89,w124,w98],[w1,w154,w69,w109,w89,w124,w98],[w188,w1,w69,w89,w124,w98],[w188,w69,w89,w124,w98],[w379,w69,w89,w124,w98],[w1,w100,w89,w250,w124,w98],[w401,w1,w69,w89,w98],[w1,w69,w89,w155,w124,w98],[w1,w69,w89,w155,w124],[w138,w1,w69,w89,w124,w98],[w1,w69,w89,w170,w124,w98],[w118,w191,w1,w69,w89,w98],[w191,w1,w100,w69,w89,w124,w98],[w191,w1,w100,w89,w124,w98],[w191,w162,w1,w89,w124,w98],[w214,w1,w69,w89,w124,w98],[w1,w69,w89,w402,w98],[w1,w69,w193,w89,w124,w98],[w149,w1,w100,w89,w124,w98],[w149,w1,w69,w109,w89,w124,w98],[w1,w403,w69,w89,w98],[w118,w1,w100,w69,w89,w98],[w118,w1,w100,w89,w98],[w118,w162,w1,w89,w98],[w118,w1,w69,w109,w89,w98],[w118,w159,w1,w69,w89,w98],[w173,w1,w100,w69,w89,w124,w98],[w320,w1,w100,w69,w89,w124,w98],[w320,w1,w69,w89,w124,w98],[w1,w168,w100,w69,w89,w124,w98],[w1,w100,w69,w89,w106,w124,w98],[w169,w1,w100,w69,w89,w124,w98],[w102,w1,w100,w69,w89,w124,w98],[w102,w1,w69,w89,w124,w98],[w162,w1,w100,w89,w124],[w1,w100,w69,w109,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 586) (nx := stop_x_5) (decHints stop_P 2252 [0x1df92b8c6b6ed162,0x526621622b2b8c3f,0x3b992b2ba2ba2b96,0x922988923b3b9229,0xb0b99090b432df77,0xbaa2b2ba992b2e90,0x2df0d7532df9c622,0xfd2b732dfa22df63,0x22df4d7632df263d,0xd9c9c625662623db,0x2662726832df73d0,0x32dfa22df932df4d,0xb9119232dfc22df8,0xdf224d883d23b223,0xca1df0b550b9ca22,0x22dfa32df4dbd1df,0x28c6aa3d132df3d7,0x32dfa3daeda56a0e,0x7d8c6b6ba655a6bb,0xeca2b0ea2baa7d8c,0x8c2b2b8caec4f1df,0xa56a0e2a68ca2b8c,0xe5a6c32dfa3da2b,0xb2b0ea2b2ea6b6ba,0xa2bad32df9c2baa2,0x9c26e32df5f1df2b,0x532df9c25f32df62,0x3d142df9c9c042df,0xf6b656b4d242df0d,0xdfd242df3d3d342d,0x442df3da3dfa1df3,0xdf6f1df2b3d2ba2b,0x253d6fd3d3dfd542,0x3d342df3dfd2fd26,0x6b6b3d3d0d3d4d0e,0x20d6a2b2ba6553d5,0x6bfd3d9c3d563d0e,0x2df7f1df3d0d6b65,0xe3d0d0d3d3d0d64,0x2dfa2b2ba3d742df,0xdffd3d6224d24684,0x42df4d6b5569c242,0x8f1dfed1df0b1df9,0x42df932df4da42df,0xd242dfc42df4d4db,0x6b52b1523d742df3,0x9aa2b97b2125a92b,0x2d42df8893b223b9,0x92b92b90b900b277,0x42df4d89c522ba2b,0xd8e42df254922dfe,0xdf922df0d82556b0,0x2df3b223b9119f42,0xd0b660b28829c92,0xb332df622df052df,0x46b59c9c52152df2,0x480f2ba2baf42df8,0x352df252df29f1df,0xb1ba5b1df462b66a,0x2b7b2452df56bbbb,0xf47b552df2a1ba7b,0xb5a62b6652dfaf1d,0xbbbbb6b1df462bb6,0xbb01b02bbb01b1b2,0xb02b52b752dfbb22,0xe2ba2b82fbba22b,0x7b1df2ba2ba2b0e6,0xfbb352df2b552b2b,0x52b5bd6bbbbb652d,0xe2ba82fa0e2ba6b,0xfbb952dfbb852dfa,0xe2bd6b52b56ba52d,0xdf52b56b2ba2ba0,0xba2bcbfa2b6b6557,0xb2b6b0e52b56b2b2,0x2b1b2b73f226b556,0x52b2b7b7b2b07b1b,0xb52df2b02b5670df,0xb2baab1df9b1dfa0,0x5222bbdbbbb2b552,0xbb7b7ba006224550,0x228c0b0b1b566a0b,0xb01bbb1b01ba008c,0x21b008c8c2b1b7d1,0xa0b00c52df66a7b2,0xe0a22a0b0b1b0e5,0xbb1b1b01bbf1df1b,0x52dfad52df2b1bbb,0xdfbb64a0a0e01eae,0xdfbb64a007ba0f52,0x2b6a2ba644a22062,0x62b52bd52df2ba46,0xf2ba2ba162dfa2ba,0x222b5bb52b2bbb1d,0x2dfbbf52df02b0bb,0x2b52b5bd6bbbbb06,0xba42b45fa2b0e26b,0x2b6be52dfa2ba2b2,0xdfa2b2ba6b52b0e5,0x2ba2bcb1dfa2b262,0xb55cf1df52b56b2b,0x2df462df362df2b6,0xb2b55bd6b662df56,0xfbbd61df06b556b6,0xabbdf1dfadc4762d,0x5a0b47b06cc607ba,0xcadcaa22a0b0ba0e,0x70faadcdcbbbbaad,0x62df9c27fee1dfaa,0x62df962df2bbdc08,0xdf0a0adc9cb62dfa,0xf0dd62dfc62dfef1,0xdc0b3b3b0b4de62d,0x72dfb62dff62df9c,0xc822df9c9c172df0,0x9c229c27bdca00a9,0x9cdc0b3b3b0b4226,0xc252df272dfff1df,0x9c9c372df9c2edc9,0x40b4bb49c70f9cdc,0x1bdc1bd2f461e40b,0xc6b6b172df66481f,0x9c4472df681f446d,0xa62dfccdc20d7b22,0xa44472df970df464,0xc970df102df2ba2b,0xd7b0e29c9cf52df9,0xc229c9c6b556b440,0xb7b572df372df9cd,0x270df970df672df7,0x9c270df9c772df44,0xa2ba9c1e47bdc0e4,0x6b669c352df4bb2b,0x229c669c229c6b44,0x6772df962df4dc26,0x4a0b07b7b1b06646,0xa4664a22a0b0b445,0xea1e4bb4a4bb7b7b,0x7b7ba4664664a441,0x64641ea0e4bb44bb,0x4646872df4644644,0x40600e67ba7bcc2e,0x4004001b1b01b7b0,0x64464464641b01b0,0xb2b7b2b2e46462b4,0x4a5e1dfeb1df0e07,0xd4bb2b42b44872df,0x44d972dff62dfbbf,0xb4fda72df40d0e64,0x72dffd46b50e46b6,0xb44040446642242b,0xe463b661e40b4660,0x52b7b7b2b46643b0,0xf1e546465464641e,0x2df4bb0a0accfb1d,0x62fd24ccbbfdfd45,0x4646b72dffd1e462,0x47bfd7bcc7b27b24,0x2e60b3b3b63b0b0b,0xc7b7b0c1dfcc4664,0xbd72dfbbc72dfbbc,0xf44646cc1e4bb44b,0xcc64460e4646b72d,0x63b663b4e47bfd7b,0x641bb40df60a7b7b,0xa22a0b0ba0e5a0b0,0xdf912dfa7b7b9cfa,0xfe72dfbbbb1ea202,0xdf0a0a7b7baaf72d,0xc0d552df082df302,0xd20d2182df9cccc,0x482df382df282df2,0xb62420d0d582df0d,0x41e7b0b3b3b0b7b7,0x81f461e4bb40b40b,0xf66481ff72df1b1b,0xf4b6f382df6b6b81,0xc227b4682df46681,0x782df7b482df29c9,0xba4682dfa70df464,0xb62df0e20d0da2b2,0xe20d0d6b556b449c,0x2df582df0d882df0,0xdf062df0da70df40,0x2dfa82df982dfb62,0xc82df443da70dfb8,0x6a2b2ba4dc0d3d0d,0xe40d220d6b446b6,0xd652df4bb0d0e4dc,0xbbb7b0a06641e60,0xa66a22a0b0b4454a,0x664a44aa44bb4abb,0xe50440441e2b4664,0x65460b460b464641,0x3b6643b41e52e464,0xbb1e1df1c1df0a0a,0xdf4462624d2bb4d4,0xd229c44664d44d82,0x60b3b3b63b0b0b44,0x4a42b4664de82df6,0x6b6b445446b9c4fd,0x2e1dfdbf4d262446,0xf0e647b7bbb4d4bb,0x6b59c220e64df82d,0x82df092df6e82df2,0xb0e00bae041e04df,0xe42b2e41e02b2e00,0xb6b3b66542b552b1,0x2b0e4660e6b0b6b0,0xb2b52b442b1b2b1b,0xdf81f81f172df6b6,0x682df4472df66192,0x5292df4466b46b64,0x6b6b0b4554552b45,0x46b46b5545456b0b,0x56b56b55e2bd1f54,0x92df492df392df2b,0xb792df50e4692df5,0x2e451e40e6b556b6,0x646446446446b0e6,0xb556b6b51e2b50e4,0x545466b6b52b56b6,0xf50e2b1b2b1b2b1e,0x292df6892df6172d,0x581f6b6b55792df5,0xb52b454681f6b6b5,0x81f2b1b1b2b556b6,0x2b2b581f6b6bdc66,0x6b5ed06b56b81f55,0x2bbd8c802dfa2bbb,0x24420992df2bbdbb,0x162df2ba2ba426b5,0xaa92df2bbdbb2bbd,0xdf7b7ba22a60a28c,0xa60b0ba500a0bb92,0xbbd3ea2b0ea44a22,0xd92dfc92dfabbaa2,0xfe92dfdc0d7ba2ba,0xdff92df072dfe62d,0x2df1a2df392df0a2,0xbdc4d7be92df2b2a,0xf4242982df572df7,0x4a2dfdc492df3a2d,0x7b482df9c9c2456b,0xdf6a2df7bdc5a2df,0x266b524427bdc592,0xf7a2df5a2dfe62df,0xdfa82df672df8a2d,0x2dfaa2df692df9a2,0x4d66972df2a00aba,0xca2df0b9ce62df22,0x42260b0bda2df0e5,0xf902df4e1df5c1df,0xdf972dfa62dfea2d,0x2df7a2dfb82df782,0x4464da32df1e4d19,0x460e20e46fa2df2b,0x6d1f0e460b2df464,0xdf2b82f992df46b4,0xb6c1df2bc92dfa92,0xdf46b4bb46b2bdc2,0xe46baa2dfdcdc1a2,0x2df73f6b446b1e60,0xdf0e2be6f2b28fd9,0xdfa02df6e1df7c1,0x4a2df67b4cc422d7,0xd70dfba2df7bcc7b,0x2df61b2df5470df5,0xdf44b2df63b2df2b,0x2dfc82dfa72df772,0xf5d70df6bd70dff8,0x65226b792df5292d,0x55]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w173,w1,w100,w89,w124,w98],[w320,w1,w100,w89,w124,w98],[w1,w168,w100,w89,w124,w98],[w1,w100,w89,w106,w124,w98],[w169,w1,w100,w89,w124,w98],[w102,w1,w100,w89,w124,w98],[w1,w100,w109,w89,w124],[w194,w69,w89,w124,w98],[w317,w1,w69,w89,w124,w98],[w317,w69,w89,w124,w98],[w1,w195,w69,w89,w124,w98],[w162,w194,w89,w124,w98],[w162,w317,w1,w89,w124,w98],[w162,w317,w89,w124,w98],[w162,w1,w89,w318,w124,w98],[w162,w1,w195,w89,w124,w98],[w162,w1,w89,w177,w98],[w174,w1,w69,w109,w89,w124,w98],[w207,w1,w69,w109,w89,w124,w98],[w207,w1,w69,w89,w124,w98],[w1,w168,w69,w109,w89,w124,w98],[w1,w69,w109,w89,w316,w124,w98],[w208,w1,w69,w109,w89,w124,w98],[w208,w1,w69,w89,w124,w98],[w202,w1,w69,w109,w89,w124,w98],[w171,w1,w69,w89,w124,w98],[w1,w172,w69,w89,w124,w98],[w144,w137,w1,w154,w69,w89,w124],[w144,w140,w1,w69,w89,w124],[w144,w395,w1,w154,w69,w89,w124],[w1,w69,w89,w404,w124],[w144,w188,w1,w69,w89,w124],[w144,w188,w69,w89,w124],[w144,w379,w69,w89,w124],[w144,w401,w1,w69,w89],[w144,w138,w1,w69,w89,w124],[w144,w214,w1,w69,w89,w124],[w103,w137,w1,w2,w154,w89,w124],[w1,w2,w154,w69,w89,w124,w321],[w137,w1,w405,w2,w69,w89,w124],[w137,w1,w2,w327,w69,w89,w124],[w406,w137,w1,w2,w69,w89,w124],[w140,w1,w340,w2,w69,w89,w124],[w144,w140,w1,w2,w69,w89,w124],[w1,w407,w154,w69,w89,w124],[w1,w2,w154,w69,w89,w124,w408],[w409,w1,w2,w154,w69,w89,w124],[w1,w2,w154,w69,w89,w124,w410],[w411,w1,w2,w154,w69,w89,w124],[w406,w1,w2,w154,w303,w89,w124],[w1,w2,w154,w303,w89,w124],[w296,w1,w2,w154,w69,w89,w124],[w412,w188,w2,w69,w89,w124],[w413,w188,w2,w69,w89,w124],[w1,w69,w89,w124,w414],[w415,w401,w1,w69,w89],[w416,w401,w1,w69,w89],[w138,w1,w2,w69,w89,w124,w417],[w418,w138,w1,w2,w69,w89,w124],[w138,w1,w2,w121,w69,w89,w124],[w118,w138,w1,w2,w69,w89,w124],[w290,w214,w1,w2,w69,w89,w124],[w149,w296,w1,w2,w69,w89,w124],[w149,w1,w2,w303,w89,w124],[w419,w1,w2,w69,w89,w124],[w420,w1,w2,w69,w89,w124],[w421,w1,w2,w69,w89,w124],[w290,w422,w2,w69,w89,w124],[w423,w1,w2,w303,w69,w89,w124],[w423,w1,w2,w69,w89,w124],[w299,w0,w107,w25,w89,w101,w98],[w299,w0,w107,w25,w89,w98],[w424,w107,w25,w89,w101,w98],[w0,w174,w25,w89,w101,w98],[w105,w0,w25,w89,w101,w98],[w425,w0,w107,w89,w101,w98],[w0,w107,w25,w109,w89,w101,w98],[w0,w107,w25,w109,w101,w98],[w159,w0,w107,w25,w101,w98],[w424,w107,w160,w25,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 586) (nx := stop_x_5) (decHints stop_P 1664 [0xb2dfa5b2dfaed0ea,0xf8ca6b6ba0e5a6b6,0x2dfeca2b0ea2ba35,0xbda7d8c7d8caecb0,0xb2df82f8c992df2b,0xdfa2ba8ca8c2b8c7,0xa0e5a6b9b2dfa8b2,0xea45faa0e2a46b6b,0xf2bbd262df3ea2b0,0xaab2dfc92dfaa92d,0xdfc02df2ba2baa2b,0xdcb2df362df9cbb2,0xdf6b556b4ddb2df0,0xffb2df372df9ceb2,0xdfdb2dfcb2df0c2d,0xf9c1a2df1c2df0a2,0x1df9c142df9c1b2d,0x2df2c2dfa9e1dfac,0xdf2b4c2df2ba2b3c,0xf462dffd5c2dfd02,0xdf6c2df0c2dffb2d,0xd3a2df7c2df4d7c2,0xc2df6c2df0dfddc3,0xc2dffdfd9c2dffd8,0xf6b55bc2df56b6ba,0x22fd2b72dffdcc2d,0xcb2dfa2b2bafd3d4,0xf6b556bfd6c2df9c,0xe02df582df0ddc2d,0xb2df562df0dec2df,0xd2dffc2df6c2dfc,0x1d2df0ddc3d6a2df,0xc2dfa2b2ba0d3d0d,0xd2df6b9cdb2dffd7,0x2df6b6b3d2df0e52,0xbc1df4d224d2444d,0xd5d2dff02dfae1df,0x7c2dfdb2df662df4,0xf9a2df0d2dffc2df,0x7d2df4daa2df6d2d,0xc42df4d4d8d2df4d,0x2bab2df2b7b2df4d,0x2bad2df2b2b9d2df,0xdf2bdc1dfcc1df2b,0x2df56b2bce1dfbe1,0xf1b2dfd70df6b501,0xdf1d2dfb72dfbd2d,0xdf8c2df1b2df44b2,0x2df7d2df1d2df9c2,0x470df55d70df6b8d,0xe56b6b1e56b0e26b,0xb01b1b04601b46b1,0xb01b1b00400401b1,0x44644644646401b1,0xed2e46446fa2dfed,0xba0a0e244660e01e,0xb0b4400a0bbb7b7,0xba2b4a66448c228c,0x7d8c1e4bb4a42ba2,0x464646648c448c7d,0xc0e4bb44bbabba2b,0x4464464648c7d7d8,0x7d7d8c2e46468c46,0x52df4bb0a0a0e68c,0x40b664dc0e2449c7,0xe46dc469c229c0b4,0x669c9c440b2df9c0,0xd1e4644646462b44,0xe42b443e2bfa2dfe,0x1eed1e41eed2bed0,0x8c1e462ba46a40e6,0xb4454a6bbbabba66,0x8c228c282f8ca6b6,0xca1e4bb4a42ba2ba,0x8c8c7d8c7d852df8,0xe4644646462b4466,0xe4bb44bbabba8c1,0x48c8c7d7dcd2df8c,0x6440e68c7d7d8c1e,0xa2ba0d0e4dc4dc64,0xd660d952df4bb2b,0x660d220d6b446b0d,0xdf9c1e46dc6dc0e4,0x52df4bb2ba2ba0b2,0xc229c6b446b669ca,0xb4646446440e60e9,0x5441e2bd1f5440e6,0x51e4556b6b2b50e4,0xdf6b52b00e656b6b,0x9d2df112dfa2b4b1,0xdfa2ba27b6b5a20,0x60eaad2dfb52dfb6,0xa0b27b02dd2df6,0xba2baa227b0b0ba5,0xbbdaab60df2b0ea2,0xed2dfdc4d6a2baa2,0x6ed2df1b2dfd62df,0x7b62cc56b0d2b2df,0x3b2dffd2dfd62df2,0xb24629cd62dfa00a,0x212df0d227b0b560,0xf092df962df0e2df,0x2df0d0d892df1e2d,0x59c9c2e2df2b0d05,0x2dffd2df6e82df6b,0x1b3e2df66a7b7b4b,0x2a0b0ba500a0b022,0x12df2ba7b7b2baa2,0xb7baccaa2bbd1ea3,0xb4e2df412df0a0a7,0x29c0b560b62247b7,0xc9c9cdcdc7b7b9c2,0xfad371df07b7b9cc,0xf6b3b6b3bad70f70,0x1f70faa6e2df5e2d,0xb550b60067b007b5,0xf51f67e2df3e70f0,0x7b1e670f083ffe1d,0x1e6bde61e6b1e61e,0x3e63b63b626620e6,0x40b07b7b00660664,0xbe61e41e7b1e60b4,0xe45e61e41e7b1e64,0xe61e45e6be04be01,0x41e61e49e6426620,0x6b3b1e61e7b1e61e,0x51f7b7ba0e7b6b3b,0xb550b0660c40df00,0xa12df7b7bc8f06f0,0xe63b63bad7b522df,0xbad0051f06606641,0x9844ade8f660b440,0xe2df762df39cb3cb,0xb9c3b233b0b14358,0xe2df0b930be4f933,0x4f24f9e2dfa930b8,0xc3b4530f930b1490,0x9393b6b3b70f3b95,0xc20201313a3b223b,0x5c6b0e359fae2df9,0x51b69c359f336b5c,0xf25d96913b0b941b,0x3b4656b69c52260d,0x54cb482b94910b0b,0x85bc4821f21f55cb,0xb21f884cb55cb44,0x7b779688960e9493,0x1e6960e949be2df9,0x79488969a0e96a7b,0xe40e9394949d0f7,0x6bde61e6b1e7b1e6,0xe49e64660e21e61e,0xe61e7b1e61e41e61,0x51e42e5464641e54,0x2b4662e46b4660e4,0x390b9964642b7b7b,0xb0ba990b7ba735a7,0x2df7ba3930b50b92,0xf7399549ce2df7e7,0x99539f72df30b530,0x454a81df7982b0b3,0x844cbebf44cb421f,0x138893b223b78878,0x301b1b0e10b550b1,0x3b223b7117cb1b1e,0x1e140b440b114884,0x8893b223b9944044,0x442b90b940b57794,0xe48846ecec69339,0x92b945144cb3e4cb,0x1b88958893b223b9,0x2ba2b90b0b99590b,0xdf9b9b0e4b091df,0x80df291dfb80dfa8,0xb9b9bbb61fa80dfa,0xbb80df61f9b9b4b4,0xbbbbd91df1ebb1e9,0xb9b4c9b4c9b9b10f,0x91f9b4c1e9bbbbb9,0x91dfd80df92f9b9b,0xc9b4c0e9b92f92f7,0x1f4b4b1e9be80df4,0x1dfd80df92f0e9b6,0xe2df1e9b92f92f89,0x80dfbb92f9b4c9bd,0xb030f30fd91dfbbd,0x9b4c9b00e9bbbbb9,0xf9b9be60df9b4c1e,0xf9bde2df4b9be91d,0x91dfd80df92feb02,0xb9b9bbbbb92f92ff,0xf30f9b9b4c9b4b4,0xdf9b4c9b02f9b9b3,0xf9b4cbbbbeb9b090,0xdf92f9b02f30f30,0xe9b92f92f0a1dfd8,0x2c2cebeb9b9b61f0,0xbbbbbcbf41f0e20f,0xe9b0edb9b4c9b5b5,0x41f41f9b9b91f4c1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w105,w0,w1,w25,w109,w89,w124],[w425,w0,w107,w160,w89,w124],[w0,w107,w160,w25,w109,w89,w124],[w0,w107,w160,w25,w109,w124],[w0,w111,w25,w89,w101,w98],[w0,w174,w25,w109,w89,w101,w98],[w0,w171,w25,w89,w101,w98],[w207,w0,w160,w25,w109,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 586) (nx := stop_x_5) (decHints stop_P 105 [0xf20fde2df4b1df0c,0x41f22cbf20f41f20,0xc9b5b5b20f20f41f,0xdf4c1e9b0edb9b4,0xbdb5b9b1df9b9be6,0xfab1df41f20f0ee,0xeb5b5b9bbbbb20f2,0x9bdbdb9b4b5b5b4b,0x90df4c9b4beb4c4b,0xf010f41f41f9beb0,0x9b9b10f10f00bf1d,0x4b1e9b009b9b1e4b,0xe80df4c4b112df4b,0x2dfd80df92fde2df,0x4b4b9b9b92f92f31,0xeb9b02f1e9b61f9b,0xb52df5beb]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4) ++ stop_d_6_5) ++ stop_d_6_6) ++ stop_d_6_7) ++ stop_d_6_8)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6) stop_l_6_7) stop_l_6_8)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 648 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w85,w2,w7,w69,w89,w124],[w246,w2,w7,w69,w89,w124],[w107,w1,w2,w7,w69,w89,w124],[w91,w1,w2,w7,w69,w89,w124],[w1,w2,w333,w69,w89,w124],[w1,w2,w331,w69,w89,w124],[w332,w1,w2,w69,w89,w124],[w1,w2,w7,w154,w69,w89,w124],[w191,w1,w2,w7,w69,w89,w124],[w1,w2,w335,w69,w89,w124],[w1,w2,w215,w69,w89,w124],[w1,w2,w69,w89,w124,w216],[w8,w85,w1,w2,w69,w89,w124],[w8,w85,w2,w69,w89,w124],[w88,w8,w1,w2,w69,w89,w124],[w8,w246,w2,w69,w89,w124],[w8,w107,w1,w2,w69,w89,w124],[w91,w8,w1,w2,w69,w89,w124],[w8,w1,w2,w154,w69,w89,w124],[w8,w1,w2,w69,w89,w250,w124],[w191,w8,w1,w2,w69,w89,w124],[w149,w8,w1,w2,w69,w89,w124],[w426,w85,w1,w2,w69,w89,w124],[w246,w85,w1,w2,w89,w124],[w137,w85,w1,w2,w69,w89,w124],[w137,w1,w2,w69,w89,w124],[w341,w85,w1,w2,w69,w89,w124],[w225,w1,w2,w69,w89,w124],[w1,w2,w69,w89,w124,w232],[w343,w85,w1,w2,w69,w89,w124],[w343,w1,w2,w69,w89,w124],[w85,w1,w2,w427,w89,w124],[w85,w107,w1,w2,w69,w89,w124],[w85,w107,w2,w69,w89,w124],[w91,w85,w1,w2,w69,w89,w124],[w346,w85,w2,w69,w89,w124],[w85,w2,w69,w89,w124,w101],[w148,w85,w1,w2,w69,w89,w124],[w148,w85,w2,w69,w89,w124],[w370,w85,w1,w2,w69,w89,w124],[w85,w1,w2,w69,w89,w92,w124],[w289,w85,w1,w2,w69,w89,w124],[w85,w1,w2,w69,w89,w124,w98],[w85,w1,w69,w89,w124,w98],[w144,w85,w1,w69,w89,w124],[w85,w1,w2,w154,w69,w89,w124],[w191,w85,w1,w2,w69,w89,w124],[w118,w85,w1,w2,w69,w89,w124],[w85,w1,w2,w69,w89,w124,w428],[w290,w85,w1,w2,w69,w89,w124],[w107,w1,w2,w69,w427,w89,w124],[w1,w69,w427,w89,w124,w98],[w144,w1,w69,w427,w89,w124],[w1,w2,w69,w355,w89,w124],[w356,w1,w2,w69,w89,w124],[w1,w357,w69,w89,w124],[w1,w2,w69,w238,w89,w124],[w1,w2,w69,w89,w124,w359],[w1,w2,w69,w89,w359],[w88,w246,w1,w2,w89,w124],[w88,w107,w1,w2,w69,w89,w124],[w148,w88,w1,w2,w69,w89,w124],[w88,w289,w1,w2,w69,w89,w124],[w88,w1,w2,w69,w89,w124,w98],[w88,w1,w69,w89,w124,w98],[w144,w88,w1,w69,w89,w124],[w290,w88,w1,w2,w69,w89,w124],[w246,w1,w242,w69,w89,w124],[w1,w242,w69,w89,w124],[w246,w245,w1,w69,w89,w124],[w395,w1,w2,w69,w89,w124],[w246,w1,w2,w69,w89,w243,w124],[w246,w1,w2,w69,w243,w124],[w1,w2,w69,w243,w124],[w246,w1,w133,w2,w69,w89,w124],[w246,w1,w133,w2,w69,w124],[w1,w133,w2,w69,w89,w124],[w1,w133,w2,w69,w124],[w1,w2,w69,w89,w124,w247],[w248,w1,w2,w69,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 648) (nx := stop_x_6) (decHints stop_P 4864 [0xe10e63b00e33b30,0x3606303130df05e3,0xb50f08c7d07d07d0,0x33131f5f31868131,0xb636363631c1f331,0xb2e13b11b60f60f1,0x3113b3b811813b13,0xe01b3e032e0108e1,0x5e103f1181180e10,0xb1e1b6363636311b,0x6637b17b3b223b17,0x1e18d016b556b113,0x30191b117b0e137b,0xb11b1778d131301b,0x17b3b223b17b3311,0x16b556b1136638d,0x1911b0e17b131e1,0x11b1777b131301b3,0x1863b1831e23311b,0x316b13131161133b,0x250fde23b0e23b21,0xb6b337373a1f31e,0x6a3f33630b6b5353,0xb5c5c6b6b6366b6b,0x77b3b178d3e28d26,0x18d03f131f5f33b1,0xe23b215c16b117b1,0x4f28dbe28d0e23b0,0xe2c2f52f8383a1fc,0xf0b6b55c55c0b6b0,0xe6b5c36b337b3313,0xb13b10b0e6b5c5c0,0xb3e23b3b6b20b6b3,0xb50e6b86b86b56b3,0x1e251e26b6b76b76,0xb11b11b1b131c1f3,0x226bbe252116b116,0x63635e6b3d4f3b3f,0x3b23b39c3313130e,0x2a1f23f380f9c332,0x3f3883232cbcb323,0xb6637b4b3f343771,0x3b311367b366b556,0x37b7272237373b22,0x636b556b6637b62f,0x37b0d0e37b330e63,0x343777b38838a3f3,0x3b002e23667b4d4f,0x2e23b2be0803b080,0x205e200e204e203b,0xb0c3f07070e01e,0x6b633f6e1f0b0e05,0x6b5c5c6b6b65c66b,0x3f0703b0703b03e2,0xde23b0e23b2be0d,0xb00e243f08080e02,0xf7b7b32f0b0e0500,0x5c5c6b6b5c5c6be3,0x3bce0f3f002e26b,0x202201e20b03b00b,0x3b03b1e23b0e207e,0x6bd2f53fc7fe4f22,0x6b80e0806b06b51e,0x291e270e0706b01e,0x1993b93b8823b83b,0x90909090090e8991,0x113b3b90e293b990,0x10130196b9593939,0x30909090900190,0xb9893b83b9908c8c,0x8c9008980093303,0xb908c9f3f09d3f09,0x939390e03b309333,0x7d50f0630360393,0xf7d50f08c7d08c7d,0x60f6e30df604f672,0x30df60f60fe30df6,0x293b3b83b3b9828e,0xb90e293b130df992,0xc59914f97b9113b3,0xe89911996b6b995,0x9011909090909009,0xe11e0aa006011,0x3b10ed5e0ed00808,0x130df003b3b00100,0x5e030e0101001001,0x6f624f0e0ed00ed,0x31f31f1b631f61b6,0x93b7723b73b2921b,0xe7990909117b993b,0xe293b9909090090,0x9591134f9693b3b9,0x39019010901196b,0xb73b3b9727330aa0,0xb90e293b992293b3,0x6b95911b9f9693b3,0x90e79909091199,0x901190901190909,0x9c23366330a7b003,0x9c0fbf02cb20cb02,0xe4f432f779ce1f88,0x4f72f1919633649c,0x323b80f3b29c23b2,0x67b7b80f9c9c80f3,0x30e67b7b66b556b6,0x802627b777b68866,0x364fdc7f40608828,0x606191c9f69331e6,0xd2623b23b63b7b0e,0x6b6b667b1e67b66f,0x707007b72765c566,0xb0e27b3b9119227b,0xb556b669c7b3b3b7,0x777b33f880d33666,0x4f633640d53f47b,0x67b7b0d7b7b3306f,0x92268080068287b6,0x623b3b6d9f961016,0x666b6569c0e63b22,0x2f4e3f774d688663,0x4d0e6331e63644dd,0x396993b997b1e64d,0x92b97c0df9cb9009,0x9393909309221e94,0x330e960e93396b93,0xe850f8c8c50f339,0x909090e8de10e8bc,0xe2f1101e13939393,0x1b0e01b3e011b5e1,0x39098c9cb997991e,0x3930e9492b93963f,0x9933939339933939,0xcb93316fa9330e93,0xff4f3ba292a3b9cb,0xe7f0b90e3840df26,0x393939390b36f595,0x6f315f905f393939,0xa66facbcb56fa334,0xcb33cba54f76f44f,0xfcb0cf3f2f325f33,0xc986f99b1f99cb64,0x9492b93996f39098,0x393397799393930e,0xe9fa9330e9399339,0x3233b383737380e3,0xb1f1e38383133b32,0xf00fe30b353530b3,0xf08fcbcbf7f2e3a6,0x6f35f73f82f18f1c,0xe5cb28fcb2cf7e3b,0xe5341e3c6f334431,0x54450b4840b58540,0x3b5545574f0e542e,0x544344343253b525,0x545540b4150b4354,0xb990e570e575f9f,0x9cb91b39098c9499,0x939395930e93938f,0x30e9499334955993,0x253b94492ba99339,0x57975591b553b529,0xf9394959590e53cf,0x4453495592b3930a,0x44cf4d6f41e542e5,0xf83809090e84553e,0x8181e14939393945,0xe80e01b3e01e85e1,0x9878b1f9941bcb45,0x799110930e989877,0x98c0e939393390e,0x92b91163f390e899,0x931e2f3193139394,0x8993348fa3939331,0xf37b3937b9897987,0x933797339350dfe2,0x8c98ca930af9c6f3,0x6f1af89858f39f1f,0xff6f984f2af90e3e,0xacbcbf1fa33f1f42,0xcba68ff1f55faf1f,0x2f365f342f33cb33,0x87889797cb75fcb4,0x8c9650df99b1f998,0xb91196f390e89909,0xe799110930e9492,0x1191931933939339,0x318c012e394fa933,0x31650df0e3818310,0x30e10033003313af,0xb0303032b2e37373,0x1b4af078f2b05d0c,0x10330cb2bcb1b5e3,0xe30b341e305f30e,0xf060f030400e40b4,0xf017f11f07fec060,0x3438c0131011f411,0xec48418134344344,0x311f0e3115cf34ec,0xb90b8890b80b599,0x1b390e899091b0e9,0x1096b0e9111b9cb9,0xb0b995590b39391,0x939391b319413939,0xb80b991b1b41331,0x91b8c98c1b90b989,0x1bf6f91b1b8981b4,0x1b339390e327f1b9,0x30b9a6f39315f91b,0xfec60f44ec0b3493,0xfec11fec460fec60,0xcec3e483f4a4f411,0x93b2123b63b2924e,0x8c8088696161693b,0xe233b8868c646cb6,0x56b37b3a803b3b60,0xf33a00e8663636b5,0x3b0e68c8c60e8060,0xfcb9cb77cb003b22,0x556b3cb377977388,0xb9cbcb06607d7d6b,0x60f60f3cb19198fc,0xb50f8ccb8ccb0cb0,0x29242bcb4008cb8c,0xc97d7b97b232337b,0x88c8ccbcb9317d18,0xc2b40037f5af8c0e,0x228c23b3b50f6648,0x6b556b08f77a003b,0xa06608c7d8c7d50f,0xcb08c50f60f60f5d,0xb3b50f6650f8ccb0,0x3b3b50f228c228c3,0xe5a0b18f7b7ba00,0x292236af8c90b0ba,0x8c8c7d1b50f38c32,0xec02ba06601b8c7d,0x8c7d937d190ec07f,0x50f8c50f8c4450f1,0x1f0e450f50f0408c,0xc88c8a8f8c47f2b1,0xe400cb8ccb7af88,0xbccaccbb44fa0e1b,0xa74f5bb2b0b482fb,0xc28cb8fa0b0bbb45,0x1b1b0e41b46cfa28,0xb1b478f1ba1b55fa,0xabb411f1b17f11fb,0x48af457f1b0e8c1b,0x9af8cf47cf4411f4,0x9cf42b2b4aaf48c4,0xf3b00e50facf8c8c,0xf006b50f3b06b50,0xf050f0606050f005,0x16f0e00e611f0e50,0x5fad7be9f7bad54f,0x6000b452b52b0b43,0xf094f068f48f000e,0xbaf011f1b11f044a,0x842b2b464646c8f6,0x9773b1fcb969c368,0xe30e73cb8313177,0xb9331972f34d6f34,0xa4f33cb30e81cbc,0xe8cbbaf57f8c0cb,0xb50df8cb8842bcb4,0xb1f9cb7170e37978,0xcb8c086f9cb13139,0x36884cb2b40e8cb0,0x340e30e73cb8360d,0x33cb30e804f344cf,0x8cbc8f8af8b2f83f,0x1140b40b594caf1e,0xc40494141490b90b,0x6b61e84cb42b8408,0x430b3cb3f2f8366b,0xf30e860f30b0b445,0x447cf42b44343365,0x6b5442b40e84caf8,0x50bcb77cbcb1b56b,0x377977367fcb90b5,0xb1b44cb60f60f3cb,0x191b4fcb9ececcbc,0xbcb8c0cb02b2b3cb,0xcb4cb8cb8cb877fc,0x35332b595cb2b0e4,0xec1f6f9ec85f92b5,0x1df882b08c8c0931,0x56b6b544cbcb4402,0x550b28f7764f1b1b,0x5f1b441b60f60f0b,0x2b11f2b2becec2b7,0x38831e01cb4cbcb4,0x1b1b41187f1121df,0xb11350df1e131104,0x331901b01101b11c,0x411b11b0e10e71cb,0x1b01b41b0404641b,0xe4601b01b0040040,0x6462b46446446460,0xb0e40cc440bcf44,0xb40b0421df1e400b,0x9e01e2b2e4024202,0xe060045e03b0e03b,0x7b0e0d8f05e606d,0x101e40b040e00b0e,0xb117cb117cb3e810,0x1e811b1411cb11c,0xb0cb02cb3b02cb3b,0x3fe84d8f0bcf2b0c,0xcb40b45cb5cb0b40,0x43b00b41e10b44cb,0x540b2e80b83b0242,0x3e810100e8447474,0x1e81141141cb11b,0xe40421df4540505,0x5f3e81e2451e47e8,0x21e86b5c36b3cb39,0xb5c5c6b5e82daf5e,0x3b1fcb3e8614f366,0xbcb397fcb73cbcb7,0xcb3b61e84eaf343c,0x7f6cb6cb62cb3b62,0xfe84c21df6b21dfa,0xb40b45cb5cb0b403,0xcb32b3e865564cbc,0xb4540b2e45450e43,0xfaf4546656561e80,0x624243b644e8f466,0xb0e80bae8243b43b,0x45472e45450e4880,0x3f8f3e865c360e87,0x5c65c61e845543cb,0x5545e84ccf609f56,0x101fe818845f1884,0xbcb40e01b3e00afe,0xb1f9987877989841,0x9995fa99650df99,0x997fcb90e799118d,0xa0e99d1b99f8f2b9,0x11231df390e89909,0x31931311939492b9,0x90b90b889330bfa9,0x99091b0e90b80b59,0x9111b9cb91b490e8,0x1150995c6b9911f9,0xb995490beaf9d0f9,0x80e41193941190b0,0x8c62268687b7b682,0x776003b3b60e263b,0x1196b6b665c566cb,0x1bf6a0e80e6cb9,0xcb00e6006a64a2b4,0x62263b3b68c66a60,0xa7f67b6003b3b622,0x268680b0b665460b,0x66a1b62bfa68282,0x60a6a2e619190060,0x868dcfa0e6464660,0x1f4400cbacb3bf86,0x21df446cc4464461,0xb0e46faf0e40b6b,0xf4bf4426220e460b,0x1ba1ba41b4464419,0x4641ba1ba0e4bb44,0xe4646ecf46446446,0x3b00e6dcaab31df2,0x663b63b0c31df0e6,0xf6640e60606062e0,0x1df0e67b0e60e050,0xb1e6e8f4660b6c2,0x70f00bf61e0660b,0xf42b882e45e60404,0xa09119884545d31d,0x442b44cb0e48840a,0xcb770e45546b5c6b,0x41b440b0b445440b,0x13113b02e144cb3e,0x6bf1e1f31df5bf1e,0x16b0e15c0e1141df,0x1b5e17bf134e101e,0x1e1b5e30e01b7e01,0x441df1fcf13131e2,0x2541df9e215c16b1,0xc36b3741df3641df,0x120116b5c5c6b6b5,0x1e1841df7b1e132e,0xe150e1a41df941df,0xb41df1b9e02e11b0,0x5e1c41df163e11e0,0x11e1b6363636311b,0x3b3b112122113b1e,0x510b199f99f11311,0x1b7e011bde10b0e1,0xe1cb1bcb1b5e30e0,0x71e1317b0115bf01,0x1b199fcb18bfcb17,0x41dfcb130e1011b1,0x81818350dfcb3e1e,0x18382e301b5e01b1,0x141bcb4cb1bcb1b1,0x41df01e1f31df04e,0xb0e199f8bf113118,0xf134e101e11b0e11,0x1b7e011b5e1e41d,0x10cb1bcb1b5e30e,0x3011b11b3e713131,0xf0f41df2b01e75d0,0x732b31b1e71b051d,0x116bf0117cb0e11e,0x8bfcb1e131941df0,0x50df9bf11b11b1e1,0x9bf130e101818183,0x138831e01b3e1a5f,0x1e301b1e041b1b41,0xf01e178bf2e11e1b,0x311a41df01e1141d,0xe1a5f11b0e11b0e1,0x31e011b1e134e105,0xe30e01b3e01e1b1e,0x10817cb817351df1,0x1129f351df131310,0x51df11b11551dfcb,0xd25d3b01751df1b6,0x383b1f851df3b025,0x1b0e1840df951df8,0xd0300b1b52b52b0b,0x2b05d5d005dcb005,0x39fcb1bb51df0abf,0x2b31b33d51dfcb33,0xf1bcb0e2bcb1b1b3,0x31310101551df129,0x149f1be51df11b1,0x61df33061df05d5d,0xb05d0301b2b2b1b1,0x1b1b361df0261df2,0xdf1b1413101032b3,0x41151141b11b1461,0x505040810b5810b,0xb025253b04505505,0x61df4561df253b53,0x50b41b545441b446,0xe5751b545540b45,0x3b112122113b4e17,0xdf1171771e13113b,0x9f6e1511861df761,0x1e0a61df58e05e17,0x4553e4343]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w246,w107,w1,w2,w69,w89,w124],[w246,w107,w2,w69,w89,w124],[w91,w246,w1,w2,w69,w89,w124],[w246,w346,w2,w69,w89,w124],[w246,w2,w69,w89,w124,w101],[w148,w246,w2,w69,w89,w124],[w246,w1,w69,w89,w124,w98],[w144,w246,w1,w69,w89,w124],[w246,w1,w2,w154,w69,w89,w124],[w191,w246,w1,w2,w69,w89,w124],[w107,w1,w2,w142,w69,w89,w124],[w254,w107,w1,w2,w69,w89,w124],[w137,w107,w1,w2,w69,w89,w124],[w107,w1,w2,w69,w147,w89,w124],[w259,w107,w1,w2,w69,w89,w124],[w103,w107,w1,w2,w69,w89,w124],[w103,w1,w2,w69,w89,w124],[w346,w107,w1,w2,w69,w89,w124],[w346,w107,w1,w2,w69,w124],[w107,w1,w2,w69,w89,w124,w150],[w1,w2,w69,w89,w124,w150],[w264,w107,w1,w2,w69,w89,w124],[w264,w1,w2,w69,w89,w124],[w107,w1,w2,w69,w95,w124],[w107,w1,w2,w69,w89,w124,w101],[w107,w2,w69,w89,w124,w101],[w148,w107,w1,w2,w69,w89,w124],[w148,w107,w2,w69,w89,w124],[w107,w1,w2,w69,w429,w89,w124],[w370,w107,w1,w2,w69,w89,w124],[w289,w107,w1,w2,w69,w89,w124],[w107,w1,w2,w69,w89,w124,w98],[w107,w1,w69,w89,w124,w98],[w144,w107,w1,w69,w89,w124],[w107,w1,w2,w154,w69,w89,w124],[w107,w1,w2,w69,w250,w124],[w149,w107,w1,w2,w69,w89,w124],[w149,w107,w1,w2,w69,w124],[w107,w1,w2,w69,w89,w124,w430],[w118,w107,w1,w2,w69,w89,w124],[w290,w107,w1,w2,w69,w89,w124],[w431,w1,w69,w89,w124],[w1,w69,w89,w95,w124,w98],[w144,w1,w69,w89,w95,w124],[w1,w2,w388,w69,w89,w124],[w432,w1,w2,w69,w89,w124],[w1,w2,w224,w69,w89,w124],[w1,w2,w69,w89,w124,w391],[w91,w346,w1,w2,w69,w124],[w91,w1,w2,w69,w89,w124,w101],[w148,w91,w1,w2,w69,w89,w124],[w91,w370,w1,w2,w69,w89,w124],[w91,w1,w2,w69,w89,w124,w98],[w91,w1,w69,w89,w124,w98],[w144,w91,w1,w69,w89,w124],[w91,w149,w1,w2,w69,w124],[w118,w91,w1,w2,w69,w89,w124],[w305,w1,w2,w69,w89,w124],[w1,w2,w69,w89,w124,w345],[w433,w1,w2,w69,w89,w124],[w346,w2,w69,w89,w124,w101],[w148,w346,w2,w69,w89,w124],[w346,w1,w69,w89,w124,w98],[w144,w346,w1,w69,w89,w124],[w346,w1,w2,w154,w69,w89,w124],[w148,w1,w2,w69,w89,w101],[w1,w2,w69,w89,w101,w98],[w1,w69,w89,w101,w98],[w1,w2,w154,w69,w89,w124,w101],[w191,w1,w2,w69,w89,w124,w101],[w118,w1,w2,w69,w89,w101],[w1,w2,w108,w69,w89,w124],[w1,w2,w69,w235,w89,w124,w101],[w1,w2,w69,w235,w89,w124],[w392,w1,w2,w69,w89,w124,w101],[w1,w2,w294,w69,w89,w124],[w1,w2,w69,w310,w89,w124],[w148,w1,w2,w154,w69,w89,w124],[w148,w1,w2,w69,w89,w250,w124],[w148,w191,w1,w2,w69,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 648) (nx := stop_x_6) (decHints stop_P 5000 [0xd011fcf01e1cbcb1,0x9f351df10e711918,0x8831e01cb1b11b12,0xf31101041b1b4113,0xb11b0e1cb11311e2,0xf07b10ecb3301b11,0x2f38d7bc41df017b,0x77e41dfcb1650dfe,0x461df1b1a5f9bf71,0xed5ded5d01b79f1,0xe1c61df8383b61df,0xb05d0301b1e2b1b0,0x1df0d61df2b05d0c,0xb31b33cb33cb1be6,0x87f1cbcb2bcb1b32,0x138831e0350df1cb,0x441df01e14cb1b41,0xfcb10e711917b011,0x30e1011b11b1551d,0x78113301b1b1e1cb,0x11460df04e181718,0x2e11b1e17170e13,0x11350df1e18183e1,0x5e30e01b7e00e11b,0xf4e135e1cb1bcb1b,0xb2e10b1e51df651d,0x8e00b0b811810b10,0x4302e11e0f61df1b,0x181180e143443443,0xb2e1071df141b1b4,0x41b0ed0e1b00e411,0x1e11e1b2b1b1b848,0x1b111f1b31b011b0,0x149f751df1b1b10e,0xf031f0400b411b0b,0xf41b01b1b031f031,0xb1b3e4271df4171d,0xe1b011f1b1b44041,0xabf0e1b0f41dfcc0,0x51b0b0b00261df,0x220e1b00b4a61df5,0xb1b371df2b1b1b20,0xb0d61df1b41b4401,0x1bf61df1b0041b01,0xdf0ed1b1b01b001b,0xb441b44571df4471,0xb1b42b4ed42b2b42,0x3b1e02beded2b41,0xfe03b03b0671df0e,0xf7b1e050f2e01b00,0x61dfb51df1e0051d,0x63e00b0e0500b03,0x771df01b5e0e61df,0x1b1b464646871df6,0xf633641df9c36884,0x1fcb377177313180,0xf439fcb30e73383b,0xb3131324f343561d,0x71df33cb0e831cbc,0x71df471dfed0cb01,0xcb8842bcb40e8cb7,0x3737840df3cb7178,0x971df3cb0e13311,0x4cb2b40e8cb0cbed,0x7b633741df0d3688,0x4d51dfcb30e73383,0xb0e8306f343661df,0x1df571df271df33c,0x98d097b7b0e8cb87,0xdfaa71dfa3b0e022,0x7b96b5c5c6b00b71,0x7b7b17178d77b98d,0x8d99a5d07b7b05da,0xda33c71df8daa8da,0xd71df1b2ba1b1778,0x8d97b993b99e71df,0xb92b9009f71df939,0x81df98d09221e91,0xb96b95c909181df9,0xf8da95d997b95d97,0xcb99899381df281d,0x2b9339840df909a9,0x481df39a9a0e91b9,0x581df93926ff4f99,0xb9b61df9a9681df9,0x3881dfa9781df99c,0x6081dfa71df63cb3,0x840df3889481df39,0xdf981df433840df3,0x73958f393d7f4a81,0x3cb33350df317173,0xfc81dfa030b81df3,0xe73cb1e3cb99d81d,0x9b1f9932b31b1130,0x99f81dfa99e81df9,0xf2b9997fcb9398d0,0x69a0e99d1b99091d,0xdf939191df398899,0xa939939393949291,0xdf177cb81e3391df,0x990aa07350df1c61,0xf351df491df0e731,0xdfcbcb1b2b2b1b29,0x1df181dfb71df591,0x91df39326ff4f969,0x1df891df791df331,0x91dfb91dfa91df99,0xb3c61df9e6f1af9c,0xdfe91dfd91df3cbc,0xf331a1df0a1dff91,0x83837cb3a1df2a1d,0xbbf3b5a1df74a1df,0x4f3b8a1df27a1df2,0xf8cb83313b1f26ff,0xf99f99f161df951d,0xa1df5aa1df0b9a1d,0xf3da1df0bca1df5b,0xf3231df3363f3334,0xdf3ea1df3cb3840d,0xdf31b1df0b1dffa1,0xb4b1df3b1df332b1,0x1df6b1df5b1dfcbc,0xfab1df9b1dfcbf7b,0x3cb33cb1dfcbbb1d,0xb1df3eb1dfdb1df3,0xcb1c1dfcb0c1df3f,0xb11b1313101010e7,0x101e1b1e31e00e71,0x301b07701b13e713,0xe7bc1e71b71b377,0x3909090e74e133e1,0xe132e1011b91b939,0xf1e30e01b3e011b5,0xf581df55c5c52ba0,0x1b891df291df981d,0xb0e1b5599d1b91b,0xa0f2b1b2b2af2b2b,0xd2b17dbf2b92b91b,0x2b3c1df2ba172b79,0xd5c1df4c1dfa0a0a,0x2b9d32b36c1df2b9,0xb84f2b1e5997179d,0x51b2b1b2b2b1b2b1,0xe50b5750b572e52b,0x3b5253b2e57c1df9,0x1dfa0fa0f8c1df25,0x585ac1df2e59d59c,0x150b59d2e59d580e,0xc1df990b990e50b5,0x1b9cc1df93909a9b,0x1df9595c0e92b91b,0x955991b9991df9a8,0x2b992b92b9a99d1b,0x59ec1dfdc1df2ba9,0x85593b529253b92b,0x90e51b55fc1df589,0xb92b1b91bf6f9595,0xf0d1dfce59591b91,0x90e75e5ebfd0fd0,0x1df72d1df7393909,0xe17175e11b91b93d,0xe70e01b003e71e01,0x431e01a0f1e72e32,0x14d1df0b550b1134,0xa0f0e13131010b7f,0xb00e189f1b11b1e1,0x12e30110e06d1df1,0xf05d5d0197179d31,0xdfd91df3305f781d,0x1b2b2b0b1b0e1fa1,0xb7f8d1df7d1df0b,0xdf2b05d0a0f05d03,0xd1b9d0ad1df9d9d1,0x33bd1df07b117b09,0xd1df2b39d1b33a0f,0x1b379f11dd1df33c,0xb7a0f1719d1b2b2b,0x790b70b59989f9d1,0x939091b0e90b90b7,0xe9111b1b90e7991b,0xb110b1df949096b0,0x1b91b90b0b995590,0x91b1b191b11b91b9,0xb99330e1b189f1b1,0xb91b7b90b9790b70,0xd1df1b91b0af97b1,0x89f0e1b7971b1b9e,0x9b81df15f9a9a99d,0xb90e1b1b1dfe91df,0xa2b0b9d1b9dbf2b0,0x2b9da1ba2ba2ba2b,0xe1dfd0ffd1df1b9d,0x1b2e1df1e1dfd0f0,0x7b1b2b2b1b1b2b2b,0x1df3938833b223b3,0x4e1df3a8898833e,0x91e38d7b36b556b0,0x6e1df31915e1df3,0x8da38d3030a307b3,0x232b31b377cb3300,0xdf1a96962a26a629,0xa00338e1df9a17e1,0xbae1df9e1dfa0e7a,0xe2a3b7b7b1ba2b1,0x3b1df88a3b3b8d,0xda8d7b337b6b556b,0x8d3030a5d07b7b05,0x23b7b3b292338daa,0x7b17b17b93b93b21,0x7b1b707b33a777b9,0xb3b7b0e2a3b777ba,0xb556b705b1df66a3,0xd00e75da7ba0e7b6,0x1df77ba0e70a7ba5,0xa22a3b3b8d7b7bbe,0x7b1df66a3b3b8d22,0xfa90b0ba0e5a0b00,0xe1dfaa22922ace1d,0x8d7b1ba1b8d7b8dd,0xd1df2b007b7b02ba,0xdfa191ee1dfa90a9,0xa8da8da8da8dfe1,0xf1df0e1b8d8d01b,0xfa2f1df2bbd1f1df,0x1df4f1dfa3a33f1d,0xa007a7a76f1dfa5f,0x4a4c81df44facccc,0x2b0b1e1bcbff91df,0xd1b5a7c1df53c1df,0xa2a2a7f1dfa0b0b9,0xdf1ba1b55fa8f1df,0x1e1bccacc1b1bd61,0x9d1bad1df9d6d1df,0xf1ba1b9f1dfa9d1b,0xcf1dfccbf1dfaf1d,0x9d1bef1dfdf1dfcc,0x2df1bff1df2b2b,0x2df202dfaa102df,0xdf402df1b2b2b1b3,0xe8d602dfccaa502,0xb06b8d3b06b8d3b0,0x7b08d08d007b007,0x81df0e7b9d8d8d7b,0x6391df6d81df54f8,0xb1b0e0ab1df0a1df,0x8f48f0b1b52b52b0,0xe7b00e61df00bf06,0x2df09d1b9d01b000,0x902df7b802df7b70,0xb1b1b2b2b1ba02df,0xcb969c9c6777b2b7,0xbcb13188988cbb1f,0xcb1dfcb1a1df0e8c,0x7b40d1df8c1df473,0xcb1cbcb9cbcb197b,0xfd1dfbd1df30e7cb,0x7702dfbf1dfa0cb0,0x30e7cb2bcb1b3737,0xb281dfd71df7b0e7,0xdf30f7b02df73e37,0xe37b330fdc1df4c1,0xdf1e3c02df713e77,0xf1df7b3e72e30e1,0x730f802df7bcf1df,0x51df38983e71e373,0xf139b1f9381899f3,0x3a0e81df931d02d,0xd4d6771b32b37377,0x1df32a1df0e83364,0x7b4ebf9c1df473db,0x69f1e1df332e70e3,0x2dfdf1dfbe1df77,0x37e02df730f2e739,0x1312e31399f29f0e,0xf69f0e71e30e73e3,0xf3e369f381dfe71d,0x1df5c1df30f33a1d,0xe1dfbe369f330fec,0xf1df1f1df30f2e32,0xb1e330fa02df69fe,0xb0e388366b6b63c,0x89883f02df390b55,0xe32b112df3012df8,0x91212df392b33cb2,0x3a0302b2b312df31,0x532b737cb1e31b0e,0x49452b54412df459,0xa0979f12b10af92b,0xf2b0e72b2b1b1b0a,0x6cbcb33612df512d,0x3fb1df88f2f66b6b,0x2b0b0b9d0e52b0b3,0x2b33cbcb32b65f2b,0xf1df2b2b32bcd1df,0xb9d1b331b332b2bf,0x90b1150b9d0b5952,0xf92b1712df12b90b,0x12df332b0aa0bc1d,0x464f56b6b52e71b8,0xe52b0b71b1c1df4,0x72b75f7b7b0b0b9d,0x9de02df71e2b1b0e,0xf221e75e20e71b2b,0x6b1e713130e2912d,0xe76b5c36b1e715c1,0xb7bcc1b1b01b01b1,0xb001b000e1b01b01,0xf1bbb7b7bcc01b01,0x1e1b41b1b040a12d,0x1b1bcc7b3e2b1b2b,0x1b7b2b7b2b7b1b7b,0x2b1b1b0b051b500b,0x1b0221b1b20b12df,0x3b0e03b03b00fe0,0x7b3e01b00c12df0e,0x2e0d12df01e7b8e0,0xb01e7b07b01e1b6,0x3118310100b050e0,0x13133e7113113118,0xe73030233b0233b0,0xbd12df0a12df2b01,0x53530b382e781e71,0x51e71e31b33e70b3,0x253b3b500b51e10b,0x1b58580e53b02255,0x310100e70b2e70b7,0x50501151153e7131,0x51b51e75505501e7,0x1fcb3b9f37b3e71e,0xb3396f383cbcb83b,0xf12df3e12df3e73c,0xb2cb3b7b2cb3b7b3,0xf022df7b1e7cb337,0x322df222df7b122d,0x5cb0bcb834e781e7,0xcb3cb34e70bcb5cb,0x71bcbcb2b1e51e73,0xe50b52b2e52b53e,0x422df1e51e71e50b,0x51e7253b5253b2e5,0xe585522df2e5b7f,0xf14e70b0e70b4e78,0xe133e1ce71773d1d,0xf1e30e01b3e001f,0x50b1134431e09d1a,0xe1a0f139d1a0f0b5,0xe0622df1b01e11b1,0x717a0f3112e30110,0x70b5990b90b77919,0x991b939091b0e90b,0xb99d99111b1b90e7,0x90b11f12df949096,0x1b1191b90b0b9955,0x667b727330e1b119,0x27b3b8d7b227b767,0xcb887b3b3b7b0e,0x7b003391196b556b,0xb1b722df7ba0e77b,0x30307b007b331ba2,0xb7b8d7b337ba7b7b,0xb3b7b227b227b3b3,0x7b0b00022df667b3,0x27b77b70b0b7b0e5,0x1b7b822dfa7b7272,0xb1919007b007b7ba,0xb7b07b01e7ba7ba7,0xbd922df7b1b7b1b7,0x3a3b22dfaa22df2b,0xb77b7c22dfa7bcba,0x4cccc7b9dcca0077,0x1b1b7b122dfcc47b,0x7b422df5cc2b0b7b,0xb2acc7b0b0bcc1b5,0xca1ba1bad22dfa27,0x2df1b1bcc0e1b7bc,0xc1ba1bab7f1b1b62,0x1be22dfcc7bcc7bc,0xdf1bf22df2b2bb7f,0x32dfdcaa132df032,0x332dfcc7b2b7b1b2,0x7b3b00e7bcc7ba7b,0xb007b006b7b3b06b,0xc0e7b07b07b07b07,0xb67b60e7b8d7b7bc,0x57b0b7b0e0222df7,0xb070f094f0b7b57b,0x7b01b01b7b1e07b7,0xb1b2b2b1b432df2e,0x1e736e73773771e7,0x2fe30e72e313133,0xdf7be22df922df7b,0xb47751e3170df432,0xaa091197745cb54c,0xdfcb2b0e70ecb1b0,0xb66b6b62bcb33532,0xcb0e5cb0b33cb88c,0x2b2b33cb33cb0b0b,0xb331b332b2bf22df,0x233b0837171830ec,0x8383b1f30e13b023,0x10100b353530b0e3,0xdf33131313113113,0x5d0cb03003001632,0x1b832df0732df2b0,0xcb1b32b5e3932df3,0xb1313af31010cb2b,0xb511511511b11b1,0x50505050710b571,0xf253b0253b055055,0x851b2e53d0f3a32d,0x50b51b2e51b580e5,0x3b121213b4e10b0e,0x15119d11318180e1,0x1e30e057e09e132e,0xb19d1136e15e535,0xb0b711710b10b2e1,0x11e0b32df1b8e00,0x11e1b1e1317e31e1,0xe1b11b1171170e,0xe1b332b1b001b1b0,0x1b10101e11b71b71,0xb19d1b1b632df313,0x2b02b0300b1b11b0,0x2df1b1b01b1b02b0,0xe1b31b31b3d0f3c3,0x1b4041b1b01b1b01,0x1b0b09d1b1b732df,0xb2021b1b00b1b505,0xe1b01b078f1b2b1,0x2df1b001bcc0e1b0,0x1b02b1b001b1bb3,0xe1bbbccbbd32df1b,0xe2b1e1b3e2b1b2b1,0xfe03b0e03b1e01,0x832df0e063e01b,0x4af00b0e0500b08d,0xe32df01b1e07b7e0,0x7b1b7b2e1bad7b7b,0x881883131639c677,0x2df330e833b1fcb3,0x337b43a32df47393,0x30e70e31cbcb3131,0xd32df5d0cb0c32df,0xb2bcb1b7377e32df,0x90090090e0b30e7c,0x1bc0e0b595935955,0xe0b1e189f2e132e,0xf6e05e11e31e15e0,0xe0b1e09d1df2e007,0xe05c0e05c5e05000,0x3b1e03b05c0e05c0,0xbbf32df0e0b003b0,0x1e0142df0bb042df,0x6b6b342df5242df5,0x3b0056b6b51e00e5,0xbb017fbb3b1e03b,0xad1df6d1dff61df,0xb0e0bb32df0622df,0xdf542df050442df2,0xdfbbbb742dfbb642,0x42dfbba61df00842,0xfb42dfbb55a42df9,0xe42dfd42df00c42d,0x33b0503b5f42df55,0xf331313105f052df,0xb06b00e43433bd1d,0xf642df90ff32df6,0xb443a0f9c63690f9,0x252df3152df0b550,0xa0f34cb3cb113113,0xdf83838352df1e34,0xf0e10e390f737452,0xf06b6b0552df3a0,0x1137370b550b443a,0xf33652df3a0f717,0x71f042df0e43433a,0xd63671f71f742df,0x37a0f8381e344a0f,0x545344544553d0f7,0x5845545450e0b40e,0xdf0e344331e58584,0x8e54450e0b1e3cd1,0x2df5584584554343,0x840b18310101e575,0x1dd1df31141130b1,0x33b0233b01514313,0xf505c05c03004002,0x11f0842df11f142d,0x373252df30e111f4,0x2df30b41e50b4337,0x4554454544343435,0xd0b10b10b9d9d113,0x42df54e01e152e19,0x350e343430110e0c,0x71a0f0b550b11311,0xf3101015a0f3e155,0xb179d071df1315c,0x11a0f119d0b17a0f,0x25c3b05c0301511b,0x505c005c0025c3b0,0x252df852df59d09d,0xdf83a52df952df83,0x559d1b33a0f33452,0x1e50b1b0e13752df,0xe0b111b1e51b0b1b,0x1134431e09d1a0f0,0xf139d1a0f0b550b,0x42df50e01e152e1a,0x5311350e30110e0d,0x5c35150e1717a0f5,0x41b3830b1b840b45,0xb31b3ed1df1b31b4,0x21b25c3b53453541,0xc5445525c3b1b3b5,0x541b51b545c55c55,0x52df1b71b70e1b0e,0xc52df0b410e50b4b,0x55445450e4d52df4,0x2e1b27f1b55c5c54,0x4e1b71b0b1b71b0b,0x25c3b55c55c51b55,0x1b555c55c525c3b5,0xe52df1b80e1b51b5,0xdfd0fd0ff52df81b,0xb1b0e51b551b062,0x41b1e51b0b1b10e5,0x1b5162df969c9c64,0xb262df1b5cb9cbcb,0xd1dfc52df88d6f1,0xf362df933f52df77,0xfa4f1b462df19115,0x34c32dffd1df171d,0xf90f90f6b06b043,0xd0f40b550b44d0fd,0x48846fdfd60e4d0f,0x89884549d0f77d0f,0xdfd0f30e431b41b8,0x4191562df49330e1,0xc46b06b54044341b,0xb44d0f1e4d0f0e45,0xf1b7790b50e40b0,0xd644771b5d0f91bd,0xfd52df884cf60d0,0x11b1d0f933d0f77d,0xf06b6b0662df9d0f,0x83f0b550b4490fd0,0xf4334d0fd0f271df,0xd0f44d0f71f71]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w148,w149,w1,w2,w69,w89,w124],[w374,w1,w2,w69,w89,w124],[w375,w1,w2,w69,w89,w124],[w1,w2,w69,w434,w89,w124],[w435,w1,w2,w69,w89,w124],[w1,w376,w2,w69,w89,w124],[w377,w1,w2,w69,w89,w124],[w1,w2,w378,w69,w89,w124],[w1,w2,w69,w89,w124,w436],[w370,w1,w2,w154,w69,w89,w124],[w191,w370,w1,w2,w69,w89,w124],[w348,w1,w2,w69,w89,w124],[w348,w2,w69,w89,w124],[w437,w1,w2,w69,w89,w124],[w437,w2,w69,w89,w124],[w1,w2,w438,w69,w89,w124],[w439,w1,w2,w69,w89,w124],[w1,w440,w2,w69,w89,w124],[w441,w1,w2,w69,w89,w124],[w1,w349,w2,w69,w89,w124],[w1,w2,w69,w89,w124,w442],[w289,w1,w2,w154,w69,w89,w124],[w149,w289,w1,w2,w69,w89,w124],[w160,w1,w2,w69,w89,w124],[w112,w1,w2,w69,w89,w124],[w1,w2,w154,w69,w89,w124,w98],[w1,w2,w69,w89,w250,w124,w98],[w191,w1,w2,w69,w89,w124,w98],[w149,w1,w2,w69,w89,w124,w98],[w118,w1,w2,w69,w89,w98],[w1,w2,w100,w69,w89,w124],[w1,w2,w100,w89,w124],[w162,w1,w2,w89,w124],[w1,w2,w69,w109,w89,w124],[w160,w1,w69,w89,w124,w98],[w112,w1,w69,w89,w124,w98],[w1,w154,w69,w89,w124,w98],[w1,w69,w89,w250,w124,w98],[w191,w1,w69,w89,w124,w98],[w149,w1,w69,w89,w124,w98],[w118,w1,w69,w89,w98],[w1,w100,w69,w89,w124,w98],[w1,w100,w89,w124,w98],[w162,w1,w69,w89,w124,w98],[w162,w1,w89,w124,w98],[w1,w69,w109,w89,w124,w98],[w159,w1,w69,w89,w124,w98],[w144,w1,w154,w69,w89,w124],[w144,w1,w69,w89,w250,w124],[w144,w191,w1,w69,w89,w124],[w144,w149,w1,w69,w89,w124],[w137,w1,w2,w154,w69,w89,w124],[w1,w2,w69,w443,w89,w124],[w140,w1,w2,w69,w89,w124],[w395,w1,w2,w154,w69,w89,w124],[w444,w1,w2,w154,w69,w89,w124],[w1,w2,w69,w89,w124,w445],[w406,w1,w2,w154,w69,w89,w124],[w406,w1,w2,w69,w89,w124],[w118,w1,w2,w154,w69,w89,w124],[w290,w1,w2,w154,w69,w89,w124],[w188,w1,w2,w69,w89,w124],[w188,w2,w69,w89,w124],[w379,w1,w2,w69,w89,w124],[w379,w2,w69,w89,w124],[w446,w1,w69,w89,w124],[w401,w1,w2,w69,w89,w124],[w401,w1,w2,w69,w89],[w1,w447,w2,w69,w89,w124],[w138,w1,w2,w69,w89,w124],[w1,w2,w69,w89,w124,w448],[w118,w191,w1,w2,w69,w89,w124],[w1,w380,w2,w69,w89,w124],[w214,w1,w2,w69,w89,w124],[w1,w2,w69,w89,w124,w402],[w290,w149,w1,w2,w69,w89,w124],[w383,w1,w2,w69,w89,w124],[w384,w1,w2,w69,w89,w124],[w1,w2,w69,w449,w89,w124],[w1,w403,w2,w69,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 648) (nx := stop_x_6) (decHints stop_P 4798 [0x448845491b41b889,0xf77ebf488464d4d6,0xdf9411b14943062d,0xb90f0e406b6b0762,0x1df1e1df3440b440,0x20e8d0f4e434332e,0x83b83b0e83b2e23b,0xb93379733e1df98,0xf93e83e20b6b5953,0x805c930930905e1d,0x5c6b5e8250f5e21e,0x3b14e23b20e86b5c,0x7170e1883b83b0e8,0xb0e1510b1862df1,0xe16e1df13e83e212,0xb5e8205e23e815c5,0xe81e280f26b5c5c6,0x13cbcb133e1dfcb1,0x3e86b5c36b37b3cb,0x8280f9e23b0e23b2,0xb6bae83b0e83b0e,0x5c5c6b0b6b55c55c,0x26b6b16b16b56b6b,0xb80b83b3e23b3b6b,0x76b76b56b0b83b83,0xb1e81e2520e86b6b,0xe80e6b56b6b3cb32,0x51e6b7e8226b7e23,0x17e1df2e1616e26b,0x13b13b282823b25e,0x7171962df13b1818,0x9e20b150e10b0e1,0xb1e26b5c5c6b5e62,0x803b93b628288223,0xb95d67976693b689,0xb0b0e69a62df5660,0xe1df960906964e20,0x2261e209095d0908,0xb5c5c6b5e6265e26,0x16b62df610e61e26,0xb7bae1df9e1df1e6,0x6b5c5c6b5d722df7,0x626be2823b2823b2,0x60b60e23b686863b,0xb5c5c6b7e60b0e65,0x61e6b1e2b2e62e26,0x262261e210e6166b,0xb63b22823b0e267e,0xb63b60b63b8e6823,0xe270e6766b61e6b0,0xb73b2cb2886369c0,0xe76cb863b63b7723,0xcb0a6369c640e60,0xe8623b63b2cb23b,0xb556b0e87b69ccb6,0xb73b3b672787b886,0x7b3ba007b227b3b3,0x56b0e87b3b3b60e2,0x767b86886360d6b5,0xe866360d640e60e,0xb20e70e87b60d7b6,0xd898cb88f93b2e23,0xb9773b73b0e75d5,0x98f95e20b6b5955c,0x6b95e75d0cb9cb0,0xe23e71e26b05c95c,0x76b5c5c6b1e728d1,0x5dcbcbc62df1e21e,0xe71e26b5c5c6b1e7,0x5c5c6b1e728d1e23,0xe13b2e23b24e76b,0x1773b73b0e731818,0xe1315e20b0e1510b,0x15c0e16b15e71130,0xb1e7201e21e71e21,0x731311e21e76b336,0xe21e71e26b15c11e,0xb5c36b1e72460df1,0xb1cb88fcb1e21e76,0xc6b1e7cb66cb10ec,0x5e23b0e23b26b5c5,0xb781e7280f1e23e7,0x55c55c0b6b873b73,0xb65c66b6b3e70b6b,0xb6b16b16b56b1e76,0x56b3b3e23b3b6b26,0x3b70b76b6b86b86b,0xcb2b1e20e70b73b7,0xe71e21e6b1e72bcb,0x51e6b1e7226b3e23,0xb2e13e211e23e76b,0xb27722723b125e17,0x71713b0e18181313,0x2020b150e10b13b1,0xc6b6b336b1e3209e,0xb272723b1e26b5c5,0x3b95d7b8987b7b93,0x5955c0b93b7b7970,0x907b909093e20b6b,0xe7b27b9e209097b0,0xb5c5c6b6b5c5c6b1,0x17bd62df7b10e7b6,0x5d1bf6637f5af1e2,0x23b26b5c5c6b1e7b,0x7b863b60e23b2727,0xb55c55c0b6b3b7b8,0x7b67b7b27bbe20b6,0xc6b6b65c66b6b7b6,0x7b1e2b1e2526b5c5,0x25216b56b14e6b1e,0x2723b0e26b4e255e,0xe6b1e7b723b6b3b2,0xb6b51e6b86b56b84,0x20b6b3b6b0b6b3b6,0x3b2cb2777b339c0e,0x87bcb3b63b8823b8,0x7b49c7b4760e7b0e,0xb3b2cb23b0cb0a9c,0x7b9c0e76cb7b23b7,0x2860e76b556b7677,0x62263b3b83b3b68,0x6773b3b60e263ba0,0x66777b334d6b6567,0x44d7b4767b67b0e8,0xd0e70e67be1df4d6,0xb0b223b1e20e7664,0x82b6af93b1b20b20,0x972bce1df92b2b89,0x93b3b2b50b92b2b7,0x909091b4e20b003b,0x5950092b090ee1df,0x2b5e22b222b1e200,0x72dff62dfe62df2,0xb556b6b556b172df,0x20b20b0b223b1e26,0x170e1318180e13b1,0x3b13b10b1272df17,0xfe1df2e13e2120b1,0xb1e3209e202155e1,0x80f6b556b6b35536,0xf32df0a0a80f9c9c,0xf3b39c3e62df90f,0xc23b80f3b29c23b8,0xf9c80f9c4480f29,0xb0e480f80f6469c8,0x372df0b550b667b7,0xb229c22cb472df9c,0xdf90f67b7b6cb9cc,0x8772df9c672df572,0x679c7872df89c89c,0x6a7b0f1df6fdfd0e,0xdf4bb2b6060972df,0xb7b67b2e63fd3f62,0x62623b63b2623b63,0x2dffd4e67b64642e,0x77b77b67b86868a7,0xdffd60b54660b0b6,0x7b66868226828b72,0x27b227b3b3b7ba00,0x50b669c7b3b3b7b2,0x7b727227b77b70b5,0xf7b0d0d7bc72df0d,0x30d3072df71f042d,0xb7b6461e7b0d447b,0x2df71f7b667b0e47,0xd8f72df0de72dfd7,0xe677b77b80d80,0xb3b62262263b3b6a,0xb0b665460b9c0e63,0x2df4d68282268680,0x2df1f1df64d4d608,0xe634d3172df4bb92,0xb0e64642e64d64d2,0x86868182df4d0e67,0x50456674d7282df,0xb4656b46b3b3b564,0x6b863b645450e0b3,0x5c6b5c6b563b3b84,0x6b56b52e2b662b56,0xc6b565c646465635,0x572df0e0b5c6b565,0x5866b86556d72df6,0xf2e2556b6b382df5,0x2df12b6af482dfd1,0xa8f47f12b682df58,0x2f1df2b2bdcf62b6,0x42df56b2ba22df2b,0x20b23b2b70df6b52,0xd1f44e20b243b20b,0xf1e2d1f5e2d1f0e2,0xf7882df472df782d,0xbb82dfa82df7982d,0x72df0b63b63b50b6,0x72dfa72df6772df6,0x6b6b182df6f72dfe,0x2e26b556b6b65456,0xbd82df2bc82dfd1f,0xb2bb22df2b3f1df2,0x2b70df6b5342df56,0xd1f5e2d1f22d1f1e,0x92dff82dfe82df2,0xb556b6b556b192df,0xf1e2570df204fe86,0xe26b556b3cb34f1d,0xdf26b556b2570df5,0x2b3bf2b7af1e2670,0x2df12bce1df292df,0xf5f1df12b492df39,0xb2bc22df7b7b6f1d,0x3b2e2670df26b556,0xe20b2cc3b20b20b2,0x92df2670df3e2cc2,0x92df8692df472df5,0x72df8992df892df7,0x70df6b282df7b7b8,0xb6b0e26b382df55c,0x1e56b0b6b3b53b50,0x2b4a42bb8fa0e26b,0xbcca2b2b7f1dfa2b,0xb53b3b2b50b6b2b2,0x1ba21b20b0b2b6b3,0x2b1ba1b9f1dfa1ba,0xb6b55442df52b56b,0xb92dfa92df1b3e22,0x55bd6bd92dfc92df,0x2df2e92df3e26b2b,0xe20a2df26b556bf9,0x1b4041b1b01e22b2,0xb1b0cc1b1b01a2df,0x3b50b0b002a2df1,0x1b21b20b6b3b3b0,0x1b01b0af1df1b01b,0xb20055542df5006b,0x4a2dfbb3a2df2e21,0x2df26b2b551b6bbb,0xb556b2e26a2df25a,0xdc44f7a2df202e26,0x1b9a2df8a2dfdc1b,0xcbf1df471df4457f,0x42df90f4d32dfccc,0xc9ca92df90f490f6,0xc0b1e40ecc3a2df9,0xdfaa2df0b4590f5d,0xca2dfdc29c29cba2,0xdf4490f0e40ecc44,0xc4fa2dfea2df4da2,0xdf490fcc40b2df49,0x640e80fcc9c9c1b2,0xbcc7b7bcf1dfcc46,0x6463b2df42b2df4b,0xe4bb444b2df41b44,0xcc44bbfdfdb92df0,0x2df464461e464644,0x7bcc2e4cc446465b,0xdf1e460b0b447bfd,0x2df7b2df440b66b2,0xc7b0e6462244268b,0x9b2dfcc1b7b1bccc,0xb5cc0b1e490fcccc,0xc27b20dcc7b0b457,0x571df448afab2dfc,0x42df71f4cc7b7bcc,0xd0dc92df71f471f7,0x4cc1e4cccc4a2df0,0xcb2df4bb2df4471f,0xb4eb2df40d4db2df,0x461e7b0d7bcc4cc7,0xf1e46fb2df4461b4,0xe460c2df0e40b690,0xc2df42624460b0b0,0xbef1dfdf1df46641,0xe4bb44bbe22dfccb,0x4644bb4d4dd92df0,0x2c2df4644644cc0e,0xc4d4d3c2df2e4646,0x61df54c2df450e6c,0x4543b545450e0b4a,0x2bff1df2b447cf3b,0x2df2b552b2bf22df,0xdf5c2df4bb2df4da,0x8c2df7c2df4546c2,0xbb8fac2df9c2df55,0xb2bcc2dfbc2df1b2,0x2becf42b49af8cf1,0x2b032df2b002df2b,0xb70df6b5942df56b,0xdc2df0e25a2df2e2,0xc2dfccec2dfba2df,0xf6b1d2df0d2dfccf,0xbd1f53b50b0bb70d,0xfea2df2420b6b3b3,0xfcb2df5b2df4fa2d,0x70df6b2c2df4db2d,0x5c2df454b70df6bb,0xf243e26b6b6c2df5,0x3d2df26b556b2d2d,0xdf2b4d2df2d1f2e2,0x32df2b102df2b5d2,0xdf6b5a42df56b2b1,0x6d2df6a2df2e2b70,0xb9d2df8d2df7d2df,0xdf26bd1f55b70df6,0xad2df26b556b22d2,0x2df1b0e462d1f2e2,0xdd2dfcd2df0e46bd,0xed2df446cc4460e2,0xb46b3b63b3b440b6,0xb44646aaf42420b0,0xb46b2bdc2b202df2,0xf41e2e92df246b4b,0x6b46eb2df4460b2d,0xc2df1e46e70df6b4,0xb2e22d2df2426b67,0x2df2b4262e26b446,0xdf41e2df0e2df4fd,0xe2df46b3e2df42e2,0x22d2df2e70df6b44,0x6b2b232df2b302df,0xf2e70df6b5b42df5,0x2e26b556b1e2f92d,0xb31df2b9cf2570df,0x1b2b7f1df5e2df2b,0xdf1b2b7e2df6e2df,0x32dfcc2b502df402,0xdf6b5e42df56b2b3,0xe2df1e20a2df2c70,0xe2df49e2dfba2df8,0xb2df4ce2dfbe2dfa,0x70df6b3c2dfcccc1,0x3d2df26b8c2df55c,0x3b50b6b5e2ad2df2,0x1e56b2cc20b6b3b5,0x7b2670df2cc3e26b,0xe2dfcc1b7b1b2bcc,0x2dfcc47b4cccc7bd,0xb3b53b50b6b0e2ee,0x2bdc2bacf2cc20b6,0xb2bcc7b7b602dfcc,0x2f70df6b5f42df56,0x70df6bcc7b7bcc1e,0x56b3e26b9c2df55f,0xf627b3e2cc26b1e,0x3b66b80f3b680f68,0x80f7b67b2e66b80f,0xf54ffe2df90f80f,0x1f2df0f2df70f07,0xb702df771df66baf,0x490f90f4e32df7b7,0xf570f0b40e60e7b,0x464660e7b660b459,0x3b63bae6490f7b46,0x4662f2df0e63b0e6,0xf61e7b802df7b1e6,0xe6064f2df63f2d,0x9e67b661e45f2df6,0x41e60b0b661e467b,0x66b7b3b60b66f2df,0xb2e67b67b66b7b3b,0x7b00e7bcc0e7b67,0xe680f7b7b7f2df7b,0xc8f0b457b57b0b40,0xf71f41e7b871df66,0x64647b1e67b7b471,0xe63b0e63b647b7b4,0xe68f2df60600e64d,0xe60b0e6460b680f2,0xf7b7ba02df902df1,0xe67b3e61e4ad432d,0x3369c9c6cbcb1e41,0xe3cb1dfcb9f2df1,0xbcb34162dfaf2df4,0x62df052df3cbcb9c,0x7a2dfacbcbbf2df3,0xf2df0e3cbcbfe2df,0x3cbcb3cbdf2dfcbc,0x11e05e1cb5e132e1,0xe01b3e0213b1213b,0x71815e3817181710,0xcb0b150e10b18171,0x292cb3b9b1fcb91e,0x3897cb8983793bcb,0xcb595cb0b98cb797,0xb9cb393cb939390b,0xcb33cb3939cb393c,0x2df8a2dfaef2df2e,0x33cb33cba0f2dfff,0x9c36331ecb3cb3cb,0x1fcb380f633003df,0xf439fcb3932df33b,0x3cbcb3131343103d,0x9a2df5d0cb0462df,0x2bcb1b0e3cb1f2df,0x203df339c3cb33cb,0x40e60e7b3b66cbcb,0x65dcbcba49c303df,0x7b80f9ccbcb62cb2,0xb7b66b5c5c6b667b,0x5542ecb44cb1e567,0x2e544510e5152b54,0xb253b5253b541e54,0xb4754544cb44cb4c,0x58540e5cb40b4750,0x3162df0e50b4840b,0xb4469c9c6403df3,0xb0e4603dfcb503df,0xc52bcbcbdf2dfcbc,0xe4cbcb90f90f5c55,0x4cbcb4cb4cb55cb0,0x25253b52b51510e5,0x2b4e50e471f553b5,0x45542bcbcb2b2b44,0xcb4cb41e542e5445,0x9c46434d6f4553e4,0x40b7740b70b5cb46,0xf880e40e74cb840b,0xdf6b66b6433cb3f2,0xe8cb44da2df4572,0xb0e80b0b4454cb0b,0x330d1dfcb40e848c,0xb5cb569c9c6703df,0xcbcb0b40b8840b80,0xe74603dfcb21f0e8,0x6b56b51bcbcb64f0,0xe5cb0b747790f90f,0x4cbcb41e70b0bcb0,0x3b629233b90e80e7,0xb459530b95e75e8,0x5e75e866c9f93369,0x71e844562df93349,0x43f2df62b2dfa61e,0xe86803df361e75e8,0x71e84903df341e71,0xdf63b2df972df61e,0x3b10e81e75e844f2,0x1716e75e83b12121,0x100e1010b0e1510b,0x14e7c02df7175e81,0x1e71e8111b0e14,0x801011e75e80e01b,0x8411b1c02df2e71e,0xdf04b2df2b01e71e,0x1e81e21e75e845f2,0x1e80e2a03df221e7,0x1e75e86b5c36b1e7,0x243b3b4644141454,0x70b2e80b83b62244,0xe865560e80b2e70b,0x71e8445450e41e71,0xf4666b2df454661e,0x45455e79e8446f2d,0xe86c03df54b03df6,0x81e71e865c361e71,0x2e1010e71e81e71e,0x3b111b1e13e71e13,0x7118181313b12121,0xb150e10b1778780e,0xe70e01b001e71e00,0x7b292a3b94e71e31,0xf4a1df8983b1f93b,0xf0b9778780e7840d,0xb90be03df595d03d,0x1df39386f97b3937,0x2df9552df393e797,0xdfa7b1e7a337b366,0xf32e7a7f2df7b9b2,0xe51e73013df3f03d,0xb545541e72b442b1,0x541e7544510e5152,0x1e7253b5253b541e,0x50b471f5454471f4,0x870b7870b4e70b45,0xb5cb40b40b7740e7,0x460d464344cf0b70,0x33cb880e40e74cb8,0xe8cb66b6b6013df,0x8caf0b0b4454cb0b,0xb44bb2df4d72df43,0xe10e8cb40e840e8c,0x6e1d02df113e8101,0x12211213b3b0e11b,0x17199f99f115e83b,0xe80b150e10b0e171,0xbcb45e80e01b3e01,0x83b629233b90e841,0x30b9337973b1f95e,0xe86d9f93390b4595,0xf93393393e81df93,0xfa6a6cb61e84762d,0xb45e848f2df6fb2d,0x2b1e865564113dfc,0x8145413e45443cb3,0x60c2df454656561e,0x8e8243b6243b60e4,0x1e451e4880b0e80b,0x40b8840e80b4540b,0xf33ebf0b80b5450b,0xf0e84464d4d6213d,0x41b40e74313df421,0xb747756b6b4113df,0x7e02df0b0b445440,0x90e80e70e40e70e4,0xb80b0e83b629233b,0x9337973f02df9880,0x65c93390b459550b,0x5593393212df93e8,0x2b565c65c61e8459,0xb10e845545e842b6,0xe83b3b112122113,0xdf17170e1880b80b,0x1e10b0e1510b1413,0x155e1312df13e810,0x547e80e01b3e01e8,0x2dfcb1e865c3645,0x43cb3cb13cbcb13f,0xc3b625c3b61e8455,0xf690f565c65c625,0x4ce80b0e80b0e849,0x5e141e540b41e50b,0x3b121213b1149e14,0x513df10b181810b1,0xb181810b0e17171,0x9e41e04c2df48e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w450,w1,w2,w69,w89,w124],[w1,w2,w69,w385,w89,w124],[w118,w290,w1,w2,w69,w89],[w351,w1,w2,w69,w89,w124],[w451,w1,w2,w69,w89,w124],[w1,w2,w352,w69,w89,w124],[w1,w386,w2,w69,w89,w124],[w296,w1,w2,w69,w89,w124],[w290,w1,w2,w69,w452,w89,w124],[w290,w1,w2,w303,w69,w89,w124],[w1,w2,w303,w69,w89,w124],[w148,w0,w107,w2,w25,w89,w150],[w0,w107,w1,w25,w89,w150,w98],[w0,w1,w25,w89,w150,w98],[w0,w107,w296,w2,w25,w89,w124],[w371,w0,w107,w1,w2,w25,w124],[w371,w0,w1,w2,w25,w124],[w299,w0,w107,w1,w2,w25,w89,w124],[w148,w0,w107,w2,w25,w89,w101],[w0,w107,w1,w25,w89,w101,w98],[w299,w0,w107,w2,w25,w89,w124,w101],[w299,w0,w107,w2,w25,w89,w124],[w0,w107,w2,w25,w89,w101,w98],[w0,w107,w25,w89,w101,w98],[w424,w107,w1,w2,w25,w89,w124],[w0,w174,w1,w2,w25,w89,w124],[w105,w0,w1,w2,w25,w89,w124],[w0,w107,w160,w2,w25,w89,w124],[w112,w0,w107,w2,w25,w89,w124],[w425,w0,w107,w1,w2,w89,w124],[w0,w107,w1,w2,w25,w109,w89,w124],[w0,w107,w1,w2,w25,w109,w124],[w424,w107,w1,w25,w89,w124,w98],[w0,w174,w1,w25,w89,w124,w98],[w105,w0,w1,w25,w89,w124,w98],[w0,w107,w160,w25,w89,w124,w98],[w112,w0,w107,w25,w89,w124,w98],[w425,w0,w107,w1,w89,w124,w98],[w0,w107,w1,w25,w109,w89,w124,w98],[w0,w107,w1,w25,w109,w124,w98],[w159,w0,w107,w1,w25,w124,w98],[w0,w107,w386,w2,w25,w89,w124],[w0,w1,w25,w89,w124,w387],[w0,w1,w25,w89,w389,w124],[w0,w1,w25,w89,w390,w124],[w0,w1,w25,w89,w391,w98],[w91,w0,w1,w25,w89,w101,w98],[w0,w1,w2,w25,w89,w165,w124],[w91,w0,w1,w2,w25,w109,w124],[w0,w1,w25,w89,w165,w124,w98],[w91,w424,w1,w25,w89,w124,w98],[w91,w425,w0,w1,w89,w124,w98],[w91,w0,w1,w25,w109,w124,w98],[w346,w0,w25,w89,w101,w98],[w424,w1,w25,w89,w101,w98],[w0,w160,w25,w89,w101,w98],[w112,w0,w25,w89,w101,w98],[w425,w0,w1,w89,w101,w98],[w0,w1,w25,w235,w89,w101,w98],[w392,w0,w1,w25,w89,w101,w98],[w0,w1,w25,w109,w89,w101,w98],[w159,w0,w1,w25,w89,w101,w98],[w0,w111,w1,w2,w25,w89,w124],[w0,w174,w1,w2,w25,w109,w89,w124],[w207,w0,w1,w2,w25,w109,w89,w124],[w207,w0,w1,w2,w25,w89,w124],[w424,w160,w1,w25,w89,w124],[w425,w0,w160,w1,w89,w124],[w0,w160,w1,w25,w109,w89,w124],[w0,w111,w1,w25,w89,w124,w98],[w0,w174,w1,w25,w109,w89,w124,w98],[w207,w0,w1,w25,w109,w89,w124,w98],[w207,w0,w1,w25,w89,w124,w98],[w0,w171,w1,w25,w89,w124,w98]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 648) (nx := stop_x_6) (decHints stop_P 3033 [0x3b442922443b9549,0x74490b489840b93b,0x448988440b92b479,0x393944944959390b,0xe45c55c54e494349,0xdf414e455c5c500f,0xb612df512df14613,0x43b6e42b532dfcbc,0xb4e45c55c5243b42,0x40b459e4840b4840,0x75878453e40b4848,0x450e0b4545454584,0x48547e5355447574,0x2b442b1e50e0b558,0xcb2e54452bcbcb2b,0x52925c3b90e74cb4,0x72b2b898cb67f93b,0x59550b9770b70b0e,0xbb4f95595c590b1b,0x1b595593e72b1b9c,0x2b52b551e75c55c5,0x3b14e7cb551b1e75,0x7318180e13b12121,0xe1510b1770b70b0e,0x13e71e132e1010b0,0xe01b001e71e0151e,0x5c5c51e735531e70,0xcb10ecb1cb67fcb5,0x45541e7cbcb4477f,0x445525c3b525c3b5,0x490f590f541e75c5,0x50b4870b70b781e7,0xe74545443e70b41e,0x5e1712df3e104e13,0xb12211213b3b0e15,0x71710b0e18181313,0x7e00b171710b10b1,0x551b33553e30e01b,0x3b52925c3b95591b,0xb92b2b8982b85f9,0x79750b90b2b7971b,0x1b955c95c5c90b1b,0x2b1b91bbc1df91b9,0x5c55c55c51b59559,0x703df52b52b555c5,0xb551b213df21f21f,0x65562b5351b551b1,0x454471f454884545,0x52b41b44713df42b,0xb1e45c46b46b5454,0xb0b40b770b52e4c,0x2b52b544540b7747,0x54454540e58441e5,0x56b56b51b2b1b2b5,0x70b0b21f0b770b3e,0xb541e50e21f0b775,0x2b85f21f55c5c54c,0xdf12b913df813df1,0xcbcb812df2b44021,0xc3b525c3b545542b,0x45c55c55c5445525,0x40b40e5471f571f5,0x75750b40b21f8cb8,0xdf4cb4603dfcb0b4,0xe1c4554454544313,0xf99dbf900f1c8b1,0x9b994b1c4b1c00f0,0x1dff0f40f9bdd40f,0x9bf0f2e9b1e40f3c,0xb9bdbdb9bfb1e4b5,0xb9bcd4c4b4b9b4c4,0xb2e9bf0ff0f9b9b4,0xdf5dd559b4b4b9be,0x9b7edb1edd1e57c1,0xdb4b9b4b9b4b9b4b,0x4bdbdbfb4bdbfb4b,0xb4b9edb1e5db4bdb,0xf0c0edb0c4edb4,0xab00f61f99bc1df9,0x4b1c1c6dab1cbc1c,0xabab1ceb0e1cdb1c,0x7961f61f9babab1c,0xdf6c2e76c6c3eab7,0xb1cfc1cabab772d1,0x70e4b1c4b1c1e6ce,0x6cebfcfceb1eab1e,0xf6c4e71e8b1e4b1e,0xb1e6c9e8b5e73d1d,0xb1e6c4b4beb4b4be,0x1c8b8b4d1df8babf,0x2d8b1e1c4bfbfb9b,0x1c8b8b2d2d1189f1,0xb9b0b820df0b118b,0x6d1df010f9b4b4b9,0x7c4b0e9b10f10f00,0xb5f4b9b4b4b7c9b0,0x4b9b4b9b9b3c3c9b,0x4b9b4b9b2e4b9b0e,0xf8b7d1dfeb2e9b00,0xabebeb8b8b1ca13d,0xd1dfb80dfa80df1e,0xf361fa80dfa80df8,0xb61f61f8b8b93f93,0x1f9b61fb13df61f9,0x10ffc9b9bfc01f6,0xb9b10f10f009d1df,0xc9b4b4bfc9b9bfc9,0xbfc9bfc9bfc9b9bf,0xb4beb4bfceb9bfc9,0xbfc1e9b004b4bfce,0x9b10fbb9beb1cebe,0xfad1dff0f40fbb0,0xfbbbb10f40f040f1,0x10f4b4b10fbbbb10,0x13dfbb9b9b40f10f,0x3df0e4b09bf0f9bc,0x13df9bb5fb13dfa1,0xff0f0e13df0e9bd,0xf004b4b0f0ff0f0f,0xcdf13dff0f9b9bf0,0x23df023df02f4b4b,0xf4c223df02f9b9b1,0x2c82c8eb4b9b4be0,0x9b9b334f1df2e39b,0xb39b28823b5b5b3b,0x9b91f9b9b0bdbdb0,0x334c9b9b39b9b30e,0x9ce1df900f81d81d,0xc1c0efb1c0c1c1c9,0xc1cfb4c1cbc88bc0,0xd4c9b1c4cfb1c0e0,0xb0cab5b5bab1d881,0xbbc88bc0c9b0efb9,0xffb0c0cfb8b5b5b8,0x20f20fde1df41f20,0x4c9b9b4c9b4c9b9b,0x99ee1df900f00f9b,0x1cab0e5bab00f00f,0xdbdb1c4b1c1c5b5b,0x1c1cabab1c8b2e1c,0xb9b4c99b1c1cebeb,0xb1c0e8b9b8b994c9,0xdf12d8bebab8bab8,0xb8b5b5b2d2d11fe1,0xf301f301f111e4b8,0xf01f4c9b28284f1d,0x9b01f01f82c82c01,0xb7c09bac5b5bac9b,0x9be60df9b9b7cdbd,0x4c9b9b4c9b9b4c0e,0xb5b5b1ceb5b5f1df,0xbebeb1c8beb3cdb8,0x6f1df41f20f4c9b4,0x5b9bebeb3320f20f,0xdb9b8b0e5b8b9b5b,0xb9b090dfeb9b9bdb,0xc9b9b4c8b9b4c8be,0x62c9b01f01f4c9b4,0xb302df41f0e20f2c,0xb29b420e9b42fbbb,0xb0b9b0edb9b0b4c9,0xe9b4c9b9b5b5b9b0,0x23df1e9bc13df4c0,0xc1e9b41f41f9b9b3,0x41f20f9b3b63b9b4,0xc1e9b20f20f7f1df,0xc9bfb4c9bac9b4a,0xdf4c0e9bfbfb9b0e,0x69b3b9b4c1e9bd13,0xc49bac9b5b5beb3b,0xcfbfb9b4b5b5b4ba,0x20f9b9bfb0c0c9b0,0x9b20f20f8f1df41f,0x3df3e9be13df4c0e,0xdf41f20f9b4c9b42,0xb20f9b9b1e20f9f1,0x4beb0e5b9b323df9,0x5b5b9b9b0edb9b4b,0xf4c9b9bebeb9b9b,0xb41f41f4b4b9bebe,0x3df523df9b41f9b9,0xb4c9b9b723df9b62,0xe4beb4beb4b9b4b9,0xdf1b20f9b4bebeb0,0xb9b9bbbbb1b1baf1,0xb5b4b4bdb4b9b4b4,0x20ffc4b1e9b1b1b5,0x9b302df20f41f20f,0xf2c9b1b30f30f242,0x9b20f20f9b2c620d,0x7c9b0edb9b7c4c2e,0x9b4c9b9b5b5b9b7c,0x3df1e9bf13df4c0e,0xb402df9b4c1e9b52,0x3df5b3cdb4b5b5b9,0xf023df9b4c9b4b42,0xf41f20fb0f9b623d,0x9bbbbb20f20f502d,0xedb9b4b0e5b4b1e,0x9b4c4b9b5b5b9b9b,0xf1e9b123df4c9b4b,0x9b30f30f9b9b723d,0xcbbbb9b4c9bb0f9b,0xf30f4beb4beb9b4,0x2df41f20f9bb0f3,0xbebeb9b9b20f20f6,0xf4c9b5b5b9b0edb9,0xf12debeb3e9b223d,0xb6d6d8b12f11712d,0xb8bebeb8b4b4b8b8,0xc221e2c4b4b1eab8,0xe29e2c1e2912df22,0x5e3c9e25e3c1eeb1,0x1bc5f1b01e4b0e5b,0x10f1b01b10fb12df,0xf7e4b1e4ca2febeb,0xbebeb0ae4bebebb0,0xceb4c1e4b4c04c07,0xc4b4beb4beb4beb4,0x10f001e4beb0ceb0,0xe3c1eeb1e0c12df0,0xeeb5e3c1eeb1e4b5,0xb3c5b3c5b00fe3c1,0x22df5dd559b4b4b9,0x7edbddebebdd1e54,0xbebb0f9b4b9b4b9b,0xb4bdbfb4bdb4c4be,0xb5ebeb54bdb4bdbf,0xbdbdbebdbeb4b7ed,0xbebdb0cdbdbebdbe,0x9b0b9b820df0b0ce,0xb4b4b7c9b07ccd4b,0x10f9b3c3c9bcd4b9,0x9b10f10f00622df0,0x1e9b004b9b2e4b0e,0x7b822df7ba2febeb,0xebeb9beb81d81d7b,0xfb0cebeb5b1c5b1c,0xbceb9bfbeb0cfb9b,0xcfbab5bab5b8bc8,0x5beb5beb9bebfb0c,0x2df7ba2febdb4ceb,0x8b8b9beb337b7bc2,0x5f01f01feb9beb9b,0xbc5fc5fd22dfd5fc,0x5b9b4c0e9b63b9b3,0xb4ac9bac1e9b5b9b,0xb9b0eeb5beb5b9b9,0xeebfb0c0ceb0cfbf,0x9b429b9b62c2c9b1,0xb9b0edb9b0b4c9b2,0xf1edc9b5b5b9b0b0,0xc1e9ba2fbbbb232d,0xb4c1e9bdcdc1e9b4,0xc9b620df2c4229b9,0xb0edb9b7c4c0e9b2,0xd5f9b5b5b9b7c7c9,0xfd5f232dfdcd5fdc,0x890df890df9b7bd5,0x1e9b4c3e9b4c2e9b,0xeb5beb9b0edb9b4c,0xc5f332dfd5fc5f5b,0xb4b4b9b9bbbbbc5f,0xeeb9b9bd5fd5f1e9,0xb0e4bfb4bcd7e4b1,0x2df010f004c2e4bf,0x4c1e4b1e10f1e0b3,0x4b4c2e01e4b1e03e,0xeb0e4b4c4b1e4c3e,0x5dd1e56b9b4c4c9b,0xb1edb1edd6bb42df,0x13df9b6b9b59b0e0,0xcdb0e0b4c4c9b4cc,0x6b56b0edb3c3cdb4,0xc3c4edb3c3c3edb5,0xbdb3c3c3b3b0edb3,0x5dd509b4c4c9b3bd,0xbdb1edd5055442df,0xbdbdb3c3c0edb4b4,0x9b4cd13df9b09b59,0x50500e4b0e3c4c4c,0xdb3c3c0edb4b4bdb,0xdb3c3cdbdb4b4b0e,0xc823dfbe4b3c3cdb,0xb4b4bfb4b4b3cfb3,0xdd1e0542df0dd00d,0xdb3c3cdbdb1e4b1e,0xc3cdbdb1e4b1e0db,0xb3c3cdb1e4bdbdb3,0xb544b4b3c3c4b4bd,0x9b6bb42dfdd5456,0xe7c1edb6b46b49b0,0xedbdd4dd49b009b0,0xf13df9bdbdb3c3c3,0xdb4cdb0e7c4c09b0,0xedb3c3c5edb3c3c,0xddacdbdb3c3cacac,0xdd0bdd0b00c42df0,0x4bfbcdcd4bdbdb0e,0x4bdb3e4bcdfb4bfb,0x4b4bdbdb0e07c07c,0xe4bdb3c3cdb4b02f,0xdddd0b4b0edb02f0,0xd4b02f0efb4b4b0b,0x4b02f4b4b7c007cc,0xd42df0dddb3c3cdb,0xe4b02fdbdbdddd00,0x4b02fdbdb004bdb3,0x2df5ddebebdbdb0e,0xdbdbdd0bdd0b55e4,0x9b4bd13df923df9b,0x3df023df9b4b4c4b,0xedb4c3c3c4c9b12,0xdb3c3cdbdb47c47c,0xc3c1edb02fdb4b4b,0xbdbd90dfdbdb02f3,0xe4b4c9b0bdddd0be,0xc447ca23df9b02f0,0x2fdb4b4bdb3c3c7,0xdbdb55f42df5dddb,0x3c4c9b223df02f9b,0xb3cdb3c02f3edb3c,0x72df12d81d81debe,0xcab5b5bab2d2d112,0xb8bbc88bc0c5b5b0,0xe4b2e8bfbebebfb8,0x4c8beb5b292df110,0x8b5beb9b1c4c3ceb,0xb9b4c1c392dfeb5b,0xb5b0c1c1c1d881d9,0xbabab5bbc88bc0c5,0x2df900ffb1cdbfb5,0x4c9b4c1c4c1c9949,0x3e2c3b2c2c3b2c2c,0x5e2c2f92df22c2e2,0xc4c9b4c9b1e20e5b,0xc3c3bdb3b3b4cdb3,0xc9b4c323df9b1e24,0xc3c0edb4cdb3c4c4,0xc3e23cdbdb3c5e24,0x2ac22ac0e2f92df2,0x9b4c9b0e5bde2cbe,0xacdbacac4cdb3c4c,0xc9b4c523df9b4c3c,0xc3c0edb4cdb3c4c4,0xa2df22c3cdbdb3c4,0xb4c4b5b5b2c2c220,0xb4c4cebeb4c4beb4,0xdf4c4b4cebd90dfd,0x23df623df9b4bb23,0xb224cdbdb4c4c9b7,0xf9b3b63b1edb5b5,0xbbbb1b1b2a2df1b2,0xb4aceb5b5b4b9b9b,0xbebeb9bfb4b4bac9,0xb9b5b5b9bfbfb4b4,0x1b1b1e4b823df1e4,0xc4b5e2dffc4b1e9b,0xdf9b4c423df3cdb4,0xbeb3cdb9b5b4b923,0x80df9b4c9b6e2df5,0xb9b3b9b63bb23dfe,0x5bebeb5bac9b4ac9,0xebfbfb9b0edb9bfb,0xdfd5ff90df9b5b5b,0xb4c0e9bd5fd5f7e2,0x4c1e9be80df4c0e9,0xf41f20f9b3b63b9b,0xeb9b9b20f20fde2d,0xb5b5b4bac9b4aceb,0xbfbfb9b0edb9bfb4,0xf4c9bebeb9b5b5b9,0xbeb9bb0f3e9ba23d,0xe]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 314 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w1,w2,w7,w69,w89,w124],[w8,w1,w2,w69,w89,w124],[w85,w1,w2,w69,w89,w124],[w1,w2,w69,w427,w89,w124],[w88,w1,w2,w69,w89,w124],[w246,w1,w2,w69,w89,w124],[w107,w1,w2,w69,w89,w124],[w1,w2,w69,w89,w95,w124],[w91,w1,w2,w69,w89,w124],[w346,w1,w2,w69,w89,w124],[w1,w2,w69,w89,w124,w101],[w148,w1,w2,w69,w89,w124],[w1,w2,w69,w429,w89,w124],[w370,w1,w2,w69,w89,w124],[w1,w2,w69,w89,w92,w124],[w289,w1,w2,w69,w89,w124],[w1,w2,w69,w89,w124,w98],[w1,w69,w89,w124,w98],[w144,w1,w69,w89,w124],[w1,w2,w154,w69,w89,w124],[w1,w2,w69,w89,w250,w124],[w191,w1,w2,w69,w89,w124],[w149,w1,w2,w69,w89,w124],[w1,w2,w69,w89,w124,w430],[w118,w1,w2,w69,w89,w124],[w1,w2,w69,w89,w124,w428],[w290,w1,w2,w69,w89,w124],[w0,w107,w1,w2,w7,w25,w89,w124],[w91,w0,w1,w2,w7,w25,w89,w124],[w0,w1,w2,w331,w25,w89,w124],[w332,w0,w1,w2,w25,w89,w124],[w0,w1,w2,w215,w25,w89,w124],[w0,w1,w2,w25,w89,w124,w216],[w8,w0,w107,w1,w2,w25,w89,w124],[w91,w8,w0,w1,w2,w25,w89,w124],[w0,w107,w1,w2,w142,w25,w89,w124],[w254,w0,w107,w1,w2,w25,w89,w124],[w346,w0,w107,w1,w2,w25,w89,w124],[w346,w0,w107,w1,w2,w25,w124],[w0,w107,w1,w2,w25,w89,w124,w150],[w0,w1,w2,w25,w89,w124,w150],[w264,w0,w107,w1,w2,w25,w89,w124],[w264,w0,w1,w2,w25,w89,w124],[w0,w107,w1,w2,w25,w95,w124],[w0,w107,w1,w2,w25,w89,w124,w101],[w0,w107,w2,w25,w89,w124,w101],[w148,w0,w107,w1,w2,w25,w89,w124],[w148,w0,w107,w2,w25,w89,w124],[w289,w0,w107,w1,w2,w25,w89,w124],[w0,w107,w1,w2,w25,w89,w124,w98],[w0,w107,w1,w25,w89,w124,w98],[w144,w0,w107,w1,w25,w89,w124],[w290,w0,w107,w1,w2,w25,w89,w124],[w431,w0,w1,w25,w89,w124],[w0,w1,w25,w89,w95,w124,w98],[w144,w0,w1,w25,w89,w95,w124],[w432,w0,w1,w2,w25,w89,w124],[w0,w1,w2,w25,w89,w124,w391],[w91,w346,w0,w1,w2,w25,w124],[w91,w0,w1,w2,w25,w89,w124,w101],[w148,w91,w0,w1,w2,w25,w89,w124],[w91,w0,w1,w2,w25,w89,w124,w98],[w91,w0,w1,w25,w89,w124,w98],[w144,w91,w0,w1,w25,w89,w124],[w0,w1,w2,w25,w89,w124,w345],[w433,w0,w1,w2,w25,w89,w124],[w346,w0,w2,w25,w89,w124,w101],[w148,w346,w0,w2,w25,w89,w124],[w346,w0,w1,w25,w89,w124,w98],[w144,w346,w0,w1,w25,w89,w124],[w148,w0,w1,w2,w25,w89,w101],[w0,w1,w2,w25,w89,w101,w98],[w0,w1,w25,w89,w101,w98],[w0,w1,w2,w25,w235,w89,w124,w101],[w0,w1,w2,w25,w235,w89,w124],[w392,w0,w1,w2,w25,w89,w124,w101],[w0,w1,w2,w25,w310,w89,w124],[w0,w348,w1,w2,w25,w89,w124],[w0,w348,w2,w25,w89,w124],[w437,w0,w1,w2,w25,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 314) (nx := stop_x_7) (decHints stop_P 5755 [0x131f5f32e3b21e3b,0x5c16b1a1f103fc1f,0x23e3b22e3b23b3b1,0xf0e28282a3f20e3b,0x2f0e20b0e27272c4,0xc36b313f3c2f0b25,0x21e3b6b5c5c6b6b5,0x70e2b3f28280e23b,0xe223f20b2d4f272,0x3f62f0e3b20e3b0b,0x43f0d3f33f0e1f0c,0x5e3b23b3b05c06b0,0xe3f32f0e3b23b3b2,0x6b6b5c5c6be4ff3f,0x233b50f0e86b5c5c,0x540df53f33b32c7f,0x14f3704f7372fd2f,0x334f06f24f30b11f,0x3c3f62ff5f350f0b,0x9ffbf53f30e8b9f8,0xf311f7c0df3d9f3c,0x4f8850f316f63fe2,0x50fe7f50f26f50ff,0xf11f15f50f05f36f,0xf866f811f856f846,0x8101011f76f44f11,0x154f8540df3e8b9f,0xe83b2e811b141cb,0x25f2b05d0cb0283b,0x870e80cf9e84f2f0,0xcb40b864f0e80b0e,0x2883b8d50df8842b,0xe873e83b3b1e886f,0x8a6fe9f880b896f0,0xf2e86e1f360b0b1e,0x41cf343cb308f8f7,0x3f82f618f6cb61e8,0x4b6fcb45e8435f67,0x2128f22cf03b10e8,0x50df53f33b3bc6f0,0x13cf738ff9f74f1d,0xb145f4cfd6f0af7,0xf100b1b58f148f1b,0x7f0e853f3133f0c1,0x84f12af1e6f1af8f,0xd880155f1bf6f11b,0x5f068f2b05d05d05,0x2b81b894f875f1b6,0x3b8d0e71b2b2b1b8,0xf4af3b8d278f23af,0x27f5cf817f807f72,0xf0b9d860df83fa4f,0xd0b9d37f5af98f88,0xfbf8d8dd3f03f8d8,0x7e6f1af08f54fc9f,0x7f9d83fa4f0e76af,0xcf8d9db8f7afa8f4,0xf8d8af778d57f8d6,0x7aaf9d9af8d8cf7c,0xfc8f9dbafacf79cf,0x31010767f79d9dca,0x7860df3e76af7131,0x3b2e75d03011b11b,0xb0b4f7273b0e73b7,0x1df2e71b85f077f2,0xe732b31b80e78702,0x770b7121df0e70b5,0xe73b0e7273b722f,0xbcf70b1e787f7878,0xf7b43fa1f7b0b0e7,0x21df2e72afcbcbd9,0x7bb7f95fd8fb7f74,0xf97f7b1e7daf7bcb,0x1df2e7b7fa7f7bea,0xe7cbc21dfcbb7fb2,0x374f13b021203b14,0x22f83fa4ffaf3818,0xb1bf8f1e8f1b0b1,0xf3460df101460df0,0x83fa4f84f1317c0d,0xb09f11b7421df0e7,0x5d7705d0301ccf1,0x1bf1b0bf0231df2b,0x72b71b32b31b377,0x47ff6f131e2f3101,0xf1e0b09f1d8f1a8f,0xc05c05c0302e0b2b,0xe0b3bf0bdcf0b0b5,0xf34bf203b1213b01,0x1df30becf1e0b319,0xdf1e0b8358f181b3,0xbff8f171d31dfc31,0x3b50e0b2bf0b0b75,0x8581b34f53b52525,0x7571b37f5f31df1b,0xc5c50b2bf0b6bf1b,0xf1b1cf1b16f63f55,0xf1b95f1bb8f7af55,0x5c50e0b2bf0e0bcc,0x1df3e0b5c55c55c5,0xe0b441dffcf7bf14,0x541df2e83b21e3b5,0xb3cb36cf641df2e8,0x83b3b83e3b6b5c36,0x41df6e83e3b23e3b,0x1df0e80b0e870e87,0xe26b5c5c6b0b884,0x83ba41df0e2941df,0xb41df27270e21e3b,0x3b0b0e2c41df20b2,0x7f5d88f4f0e3b23b,0x6b5c5c6b5ddaf5d5,0xb23b3b25e3b80e3b,0x86b8e41df88bf0e3,0xf1e3b6b5c5c6b85c,0xf41df2e75dcbcb26,0xa5f79bf2e7051df7,0xb3b77e3b6b5c5c6b,0xdf2e70e3b23b3b73,0xb5c5c6b80e787351,0x29f0e70b2e70e3b6,0xdf0e2551df0e20b7,0xf28280e23b73b651,0x51df20b20e3b751d,0xe7f3b21e3b0b0e28,0x6b5d778af5d18f5d,0x70e3b22e3b6b5c5c,0x77951df0e3b22e3b,0x5c76b6b5c5c6babf,0x36f3b3b23b20e3b7,0xb97f2b7cf2b82f2b,0x1df20e0bdcf0b0b2,0xe3b20e3b39f2e2b5,0x5e3b20e3b20e3b20,0x1dfd51df0b3b3b0b,0xdf1e0b061df49fe5,0x61df2261df20b161,0xe0b461df280e2823,0xe3b70e272561df21,0x8cf68f73f25f05f0,0xf0b0b231dfeaf77f,0x1df22661df0e0b3b,0xfa61df79f861df76,0xf0bc61df1e0bb61d,0xf61df22e61dfd61d,0x22171df1e0b071df,0x2f15f0bee3b271df,0xa7f85f9af65f35ff,0x71df371df1e0b0bf,0xf5e0b671df571df4,0x771df80f32fc2f80,0x71dfcb871dfcb72f,0x5f8846f74fa71df9,0xf4bf90f1bf77aaf7,0xb2cb3b80f90f141d,0xbf8880f2b71df3bc,0xdf80f951df7780f8,0x371df80f861dfd51,0xcb0b90f0e80e790f,0xbe71dfd71dfc71df,0xdf890f880e7880bc,0x367081df790f8f71,0xf81e79cf71e86e3f,0x1df2e8281df8181d,0xe847bf34481df838,0x83b0e83b83b81e71,0x79fe51df6581df82,0x7879e87884471df6,0x681df1e80b0b881e,0x881df0e70b8781df,0xe7273b7981df0e7,0x70b70e8080df773b,0xf13f7b0b0e7a81df,0xf1e794f8856f7bf3,0xf887b71ffcf19f71,0x61df49f7b1e7e41d,0x1e87771f571df7ba,0xe81e78b81df871f7,0xb8d81df0e8c81df0,0x80df2e83b0e8283,0x360b0e8e81df80b8,0xf77bafacf1e86e4f,0x1e84441df343b21d,0x61df061df6abf776,0x41e873e84671df6b,0xf1e865c367f81df7,0x91df81e0b3cb3c8,0xc65c61e8191df2e8,0x8283b0e83b83e0b5,0x91df86e0b81e0b1e,0xf434f580b0b72e82,0xb5491df458f5391d,0x1df50e0b3b425243,0xb80b591df47574e7,0xaf2b8866f55c5c50,0xcf0b0b2bc21df2bc,0x5c55c55c8850e0be,0xc61df0b161df0b0b,0x8b81df8f71df1e0b,0xb691df4e0b80e0b,0x72bcbcb44f55c5c5,0xf2e7791df71e0b1e,0xe0b1e75c55c5891d,0xb1e7273b0e73b73,0xb80e787991df71e,0xdf2b37f574e0b71e,0xb5b91df2bf8f5a91,0xdfe71df53b525253,0xe91dfd91df858c91,0x76f55c5c50b71e0b,0xb2b7767f2bb6f2b,0xe0b5c7755c55c51e,0xe0bf81df77081df3,0xb0e0b71e0b691df1,0x2d2d8b8b72d3b2d3,0xc8beb2d2d1103f1,0x11aceb8beb0c5b5b,0x8b3c4b4b3c8b8bac,0xb8b8beb1e8be0feb,0xc4b4b8b1c4b8b8be,0xb8bababe0f8b18b6,0xbeb2d3b118b4b8b4,0xbeb0c5b5b0c8beb3,0x3c8b8bac11ace0f8,0x12d2d8b8b73ceb4b,0xe8beb8b2deb11a1f,0xb8b1c8b4b0e8beb1,0xababeb8b18b6ceb4,0x8b2c118b4b8b4b8b,0xc82c1d2c1e5b2c8b,0xe2c4f22c2282c1d2,0xf3e5be0f5b7e2c1,0x20c8babeb0c8babe,0x8beb8b8be0f8b28b,0x5b0c5b8b4b8b3c8b,0xbc25be0fde5b0c0e,0xdfb3c0e5bbc28282,0x3c7e2fb3cdb6ddb6,0x2c1d2c3c3c6deb3c,0xc8bfb3c1d2c82c8,0xc0c3c5bfb3c0c8b,0xbc28282bc20c3e5b,0x3c3cab3cab3cdb3c,0x1e5b2c8b8b2c0e5b,0xb5e2c1e252f22c22,0xb4b8b28b21e5b4b5,0xb8b3c8b8b3c8b4b8,0x3c5e25b5b3cbe5b8,0x2c1d2c1e5b1e2c1e,0xd4f22c2282c1d2c8,0xb0ceb3e5b5e2c1e2,0xfc1e2abfc0cfcabe,0x6d6d3cfcfcebebfc,0xde5b0c0e5b0c5b3c,0x5bbc28282bc25bfc,0x3cdb6ddb6dfb3c0e,0xe2c3c6deb3c5e2fb,0x223f22c222c2e5b1,0xc1d2c82c1d6e2c1e,0xc4bfc1e24b2e5b82,0xc0c3c3cdb1e3c4bf,0x21e5bfb3c0c3cfb3,0xe5b3c7e5bdb5b5b,0x5b5b0c3c0c1e5b0c,0x4e3c82bc282bc6e2,0xc70e5bab3cdb3cab,0xcab0c5b1c5b71cf,0x1c1c0c1c0c5bab5b,0x1c6c1cfc6c8b8beb,0xfc1cfcfc1c0eab1c,0xc9b1c3b00f3b4b1c,0xf00f99d3f900ff,0xc1c0e5b1c0c1c1c,0xb1c8b8bac1c9ac0c,0xb8beb8b8b1c3c1cd,0xbfcfc9b1cfc8b1ce,0xc1c5b5bab99fc9b9,0xb5b5b1c0c0cab0c0,0x1c0c1c1c3b1c00f3,0xc1c9ac0c0c1c0e5b,0xfc73c1cdb1c8b8ba,0xcfc6c8b8b1c1c71c,0xceb1c0eab1c1c6c1,0xfeb9b4b1cfc1cf,0xb8b1c00feb9943f9,0xbfc1ceb8b8b1ceb8,0x1f2c9ebeb9b0eeb9,0xe5f91f379b79b2c9,0xeb1cebeb1e91f3af,0x20c0eeb5b5b1ce0f,0x6d6d3cfcfc29be5f,0xbabeb1ce0feb1c3c,0xbfcebeb8bab8bab9,0xf1c1c9b93ffcebe,0xc01f9b6c93f9b9be,0x4c9b4b8bababe0f6,0xc71c00f7e5fe5f4b,0xc9b1ceb1c1c0c1c1,0x4c1cfcfc1c6c1c96,0xf1c2c00f2c4b1c,0x1e1c00f00f9978f9,0x21c92e0feb1c5b5b,0xeb1c3c1c6d1cfc1c,0xf9b1c93f1c1ceb1c,0x8b0eab78b78b9993,0x8b6c8b6c8beb8bfc,0xe7a4f6c2e74b8b4b,0xfcfceb0eab7abab0,0xab8beb1e4b1e6ceb,0x4bfcababfc4b8b3e,0x4bab4b6cabab6c4b,0xeab0e8b2d8b8bab,0x74e8b13e8b0eabbc,0x72d72d71e8b1c72d,0x74b716c1783f12d1,0x6cfc1cfc1c0eab4b,0xc8b4b1c4b1c6c1c1,0xb6c116c8b4b9e8bf,0xdd40fdd16c16c3e4,0xe40f88ff0f40f40f,0x6d6ddb4c12f37371,0x1c4b4b5f0ff0f5db,0xfb0e4bdbdb1ccd4b,0xc1c4b12f4c4b4c4c,0x4c8babf91df4c1c4,0xdf4c9b8bab4cabcd,0xf9beb9beb9b4c0a1,0xcd01f6c4c6cf0ff0,0x4c1c1cab8babcd4c,0xf5dd551edb4c4b4b,0xbdbdb4b1edd1e598,0xb8db1ddb8db1ddb4,0xb4c4b54b54bdb4bd,0xbdb4b4b4c4b4b4c4,0xb4babdbfb4babdb4,0x1a1df0edb4b5edbf,0x5bdb0cdbdb4bdbdb,0xbdb4b1e55bdb0cdb,0xdbbcdb8dbbcdb4bd,0xbcddb4b0edbcd4b8,0x70edbfb4b8b4bfbd,0x1c1cfb1c1c71c00f,0x96ceb1c9b1c2a1df,0x1c4c1c4b4b1c6c1c,0x95af900f1c00f00f,0xb1c6d0e1c00f00f9,0xb1c1c4b1c91c91cd,0xc1c9b1ccd4b1cdbd,0xc994c9b1c4c1c1c4,0xb1c1ddb81c8db1d1,0xb5b1c5bdb0c1c4cd,0xcdb81c8dbbc1c0cd,0xc4b4b1c0edb0e4bb,0xf37f5dd591edb1,0xb4bdd00fdd00f595,0xb1c4b1c4b1c4bdbd,0xb1c4b1c4b1c4b1c4,0xb1edb4b5edb4b1c4,0xb4b4bdbdb4b59594,0xc4e71e8b1e74bdbd,0xab2e72eab1e76af6,0xab1e6ceb1cfc1c0e,0x4b1c4a1dfab3a1df,0x8bab8bab5e8b4b1c,0x4b4beb3eab1e6c1e,0xab2e6c2eab4b4beb,0x8b8b2d2d0b2d0b1e,0xb72d2d1147f12d2d,0x3c3cdb8b12f2d8b8,0x4bfb8b8b7c117cdb,0xfcb5f8b5a1dffb4b,0x2f0e8b18b18bfc8b,0x8bbbf4b8b4b1e8b1,0xb4b4b7a1df4bfc0e,0x18b8b6c11fc8b8be,0xd32d8b1cab8babcd,0xf40f31fc2d32d32,0x32d40f140f2da8ff,0x8b2d4b2d34b332d3,0xf1fc93f93ffc2d8b,0x4cfb4b0e8b101f01,0x9a1df8a1dffb4b4c,0xffc93ffc1fc01b5f,0x1dfcdaa1df4c4b93,0x8bebfccd4bcdfcba,0x1f101f01f1fceb8b,0x18b8b14b14c101f0,0x8bab8bcd4b4c4c4b,0xc4b7bbfcd4bab12f,0x1cfbabfbdb1c1c71,0x4b0e1cfb1cfbabab,0x1c1c6c1c4b6ceb1c,0xb8b8b4b4b1c0eab,0xf1c4b4b1c1c0b00f,0x1c00f00f997af900,0xb7c1c97cdb1c3c0e,0xb1c1cdb4b1cfb8b8,0xc4b1c4b1c4b1cfbf,0xc4b4b8b1c4b8b4b1,0x990e4b8bbbf4b8b1,0xabfb1c1c4b1c4b1c,0x4beb1cfb1cab1cfb,0x1c4b1c4b1ceb4b1c,0xbf0e4bab1cab4b4b,0xf1c00f00f1ccdb,0xf0f40f40f94c9b9b,0xf40f940f00fb8f,0xb40f40f00f40f40f,0x9b1c9b1c4b00f4c4,0x4cfb1c0e4b91c91c,0x9b9fbcd4b1cf91df,0x9b4b9b4c9b4c9b4c,0x9f0ff0f94bcd4ccd,0xc4b4b94c4bf0ff0f,0xc5b1c5b1e74b4c4,0xc1c0c5b8b5b0ceb,0xeb1ceb8beb8beb1c,0xeb4babeb1e6cabab,0x8af6c773b73beb9b,0xe5b9b0cabab7ab77,0xcac6c6cac0c0ceb0,0xb0eeb3cdbdb3cabf,0xeb9b93ffc0eabeb9,0xb63b6cabeb9b0eab,0x5f91f4c9b9b4c9b3,0x79b79b71e91f7cfe,0xc9bebebca1df9b3,0x9b5b5b9b5b5b9b0c,0xb4b4bac9b4ac0c0c,0xb1cfbfb9b0edb9bf,0x5b1c5b5b9bda1df9,0xfeb9bea1df9b9b5b,0xb4be0feb4b9b4be0,0x9baa1df4cfc4bebe,0xb1c8bfa1df9b1cfc,0x9b4c9b4c0b1df9b8,0x4ceb4beb9b4c9b4c,0xb6ce5fe5f0e4be0f,0xb1df9b01f6c9b6c9,0xbab3b1df9b2b1df1,0xf3b9bebebab9bab9,0xdf9b3b42f820df40,0x40f1b9b4b4b9b820,0xb40f42f8cff0f40f,0x42f40f40f42f40f1,0x2f4b4c4c4b40f40f,0x4b1df40f9b9b40f4,0x4f0fac9bb5fb0f9b,0xf4cfb1e4bac1b49b,0xbdb9b1a1dfdb0a1d,0x9b5b1df9bfbfbcd4,0xb9b6b1df9b5b9b5b,0xbb0f9bb0f0e4b9b4,0xbba1dfcd7a1df1e4,0x4b7b1df9bcd4bcd4,0xbf0ff0f1bcbf4b9b,0xb4b4c4c4bf0ff0f1,0x9b1dff0f9b9bf0f1,0x1dfab1df4b4c4c4b,0x4ccb1dfb0f9b9bbb,0x10feb10febe0fe0f,0xf0ceb3cb20df0ceb,0xebeb4bebeb3cb20d,0xf4c1eeb0eb0ebfc,0xb10f691f3b10fcde,0x10f4b4b10f691f3,0xf10f9afe5f91f91f,0xeb91feb10f91f091,0xeb4b4c4c4b91fa2f,0xac04e5f4e5fac00e,0x4bdb4cdb4cfb1e4b,0xeeb4beb4b04b0fb,0xfeb04bcd4bcd1e4b,0x4b04c4be5f7bebe5,0xb1cdb1e7eb4ceb4b,0xcfb8b8b4bfbcdfbd,0xbdb1df8b61f1cfb1,0xb9beb2a1df1c61f8,0x70b0eab4b1e6ceb9,0xab7ab7767f6c770b,0x6c6c7ceb3c3cebab,0xcd0edb4cfbab4b7c,0x4c4b0eabebebfbfb,0xfe5b0eab4b6cab1e,0x8b8b70e5beb1df00,0xe71eab1e7b4f21e7,0xb8b3c1eab8b28b21,0x4b1eab1e21eab8b4,0xf77f1b490df1b01e,0x2febeb10f1b01b10,0xf4b3beb4beb3b4ba,0x3e4b3e4c1e4b820d,0x7bebeb0de4bebb0f,0xb44baceb4bebac4b,0xfeb4c4c04c4c01e4,0xeb4ceb4beb4b4bb5,0xeb0e4bebfb4beb4c,0xbebfb1df4c4b4bfb,0xeeb4beb5b5b4b4b5,0xceb3ceb0ceb0c04f,0xebeb0c1dfeb3ceb0,0x1e085f010f002e4b,0xb6eb3b0eeb3b2eeb,0xbeb4b3eeb4beb5e4,0xbac0eebac2eeb1e4,0xeebfb5eeb1e4b0e,0x1d787871d7fbeb4b,0x4bebfb4b1e8bfb4b,0x5b5b4b4b5b4b0c0c,0x6c86c86cbc6c0ceb,0xeabfb2eabfbabbc,0x7121df6c5e78b8b7,0xb4b8beb1e71eab1e,0xb4b3eab8b6c8b6c8,0xeab1e6c8b8b4b8b8,0xeab4b4beb4b4beb1,0xcf6c8e73eab1e6c1,0x7871d2e71eab1e7b,0x1e6cebdb4beb871d,0x4bdb4b4b4c4b3eab,0xfb4bdbdbfb4b4cdb,0xdf0edbeb1eab1e6c,0xb0cebdb4bdbeb1c1,0xc1eab5bdb0ceb5bd,0xb86cbc6c86cbc2e6,0xb4eabfb0eabfb4ea,0x9eab8b3eab4a1df8,0xe8b0eab0e8b78b8b,0x21df6c4e78e8b6c3,0x4beb1e6c9e8b5e74,0x2d0b1e6c4b4beb4b,0xc3cdbcd8b12f0b2d,0xbfb8b8b7c117cdb3,0xf12dcd8b12ffb4b4,0xf2d8b8b72d2d11d8,0x4bfc1e8b4b1e8b12,0x1fc8b8beb4b4bdbf,0xb8bab12f18b8b6c1,0xb1cfbabab1c8b1ca,0x4b7fbabfbdb1c1cf,0xb6ceb1c4b0e1c71c,0xb1c0eab1c1c6c1c4,0xb1c00f0b8b8b4b4,0x7cdb1c3c1ccd1c1c,0xb4b1cfb8b8b7c1c9,0x95f900ffbfb1c1cd,0x4b8b8b1c00f00f99,0xb63b990e4b8b8b1c,0xbeb0c0ceb9beb3be,0xc0c0ceb5b5beb5b5,0xdbebfbebebaceb4a,0xabebabfbfbebebdb,0x9beb5b5bab5b5beb,0xa2feb9b9beb3c1df,0xb7a2feb7b7b97f7b,0x9b4bebcb9b379b79,0x8b1cfcfceb4b0eeb,0x6eeb9beb9beb8b1c,0x6c9b6c7beb4beb4b,0xebe20df9b01f6c9b,0xbebabebab4c1df9b,0xb820dfa2f3b0eeba,0xb0f9b3ba2f820dfe,0xac7b4eb47bacebcd,0xb0f61ffbeb4b4beb,0xb5f4bdbeb1c1dfdb,0xbeb5b9bb0febfbfb,0x9b4b4b9b5c1df9b5,0xfeaf790dfc5fdc7b,0xfeba2fc5f7bc5fa2,0x4c4c4bc5fa2febb0,0xdfdc9b9bc5fa2f4b,0xb0f9b4b9b4b9b6c1,0xdbf4b4bb0f0e4beb,0xb4b9b4b9bb5f4b4b,0xb790df7bebb0feb7,0x9b790df7b4b4c4c4,0x1feb4b7c1dfd5f9b,0xb9beb8c1dfb0feb6,0xeb3ceb0c1eebb0fe,0xbb5f02feeb3ceb0c,0xebeb3b0eeb6eb3be,0xac0eeb4ebacebe0f,0xfb0eebdbebfb1eeb,0xa2f7b010f4b4b10f,0xeeb7b07b10fa7f7b,0x4b04b4c4c4ba2f2,0xeb1e4beb4b2eeb4b,0xb1eeb4b04c4b7b2e,0x5dd511edb4b8b8b4,0x4b32d32d5152de8f,0x4b84b1d4b84b1d2e,0x8b4b8b18b18b4b8b,0x8b8b4b8b8b4b8b4b,0xab8bfb4bab8bfb4b,0xc4e4b1edb1dbdb1,0x51515b4b0c4b5b4b,0xbbc184bbc14b14b1,0x4bfb1e4bdb1e4b84,0xb88b1d1e8bfb4bdb,0xb5b8b0c1e8b1d0e8,0x8b88bbc8b0c8b5b8,0x4b8b8bcd8b8bbc0e,0xf8f12d111edb1e8b,0x1de8b1e4b1e2d1e1,0xe4b5e13e4b1edb1e,0xb2e8bfb8bcdbe8b1,0xbab8b8bab8bfb8bf,0x109f12d111e2dfbf,0xe11e8b1e4b1e2d1e,0x1df4bfc4b4b1efc1,0xe11e8beb8b1e4b9c,0xbab0e8b1e4b1e8b5,0xe4b8b4b8b8bab8b8,0xb14b4b1eb0e4beb5,0xb1e8b4bab4bab4b4,0x18b4b8b4b8b4b8b4,0xb4bfb8bcd4b4b18b,0xdf31fc2d32dfb4b8,0xd1b11b2dccf1bb90,0xfc1fc011e4b32d32,0xf101f13e4b4cfc4c,0xdf4b3b3e4b14b101,0xbac1e4b3b0e4b820,0x4bcd4b4bac0e4b44,0x4b5b0e4bfb2e4bfb,0xdf1b01e4b4c4b5b,0xb01b10f231df1bc9,0xc1e4bbb10fbb10f1,0xdf1e4bb0f7e4b3e4,0x1b01e4b4c2e4b9c1,0xc4c04c4c01e4b1b0,0xbfc4b4b1e4c1e4b4,0xb3c4b0ceb3c4b0ce,0xbeb4bebebfcebfce,0xb1eebfcebfceb4be,0xe4b64b3b4b4bfc4,0xe4b04bac4b0eeb3b,0x4bfb4be0f4b4bac0,0xbf010f001e4bfb2e,0x4b10febeb10f1e00,0xb03e4beb4b0eeb7e,0xbeb4beb2e4b0ebe,0xdb1c4b4b1c0efb1e,0xfb4b1c4b1c1e7c4b,0xe0b2bf7c8e0bbc0e,0x8bbbf8b1e7c1e8b9,0x8b1edb1e7c0efb1e,0x7cce0b1e8b5e7c1e,0xc4b3c0edbee0bdcf,0x1dffc1e7c4b4b6d3,0xdb0efbfc4bfc4baa,0x7cdb4bdb3c3cdbfc,0x3cdbdb6d3cdbdb5e,0xc4b4b3cdb0cdb6d,0xae7c0efbdb3c0c4b,0x3c3cdbdb4b4bdbdb,0x4bdb3c3c0c0c0edb,0xfee0b3bf7c4e0b0c,0x1df7a1df1e7cac1d,0xfb9c1df4bdbf4bba,0xf4bdb4bbc1df4c0e,0x1dfdc1dfae7ccc1d,0xd1dffc1df4b4bec,0xbdb4b0cdbebfdbdb,0xd0b11c31df12d0c4,0xd8b2d8b8b1e2d0b2,0xbcdfb8bfb8bfbcdc,0xcdb3cdb1e8b4b2e8,0x4b4bec1df4b0edb3,0x1e17c17cdb8b8bdb,0xb4b4bfb8b8b18b8b,0x3e8b4b4bab8b12ff,0xb2d8b8b2d8b4b12f,0xff0f40f31db2d6dd,0xd2d40f140f2dd31d,0x32d332d831d2d831,0xb6d8bdb4bdbdb4b3,0xffb8babcd8b18b18,0x2f8b8bcdfb8bab12,0x6d18b4b8b4b8b8b1,0xd0cdb5b6d0cdb1db,0xb6ddbdb6ddbdb5b6,0x1fbc14bcddbcddb4,0x1f01f1801fbc180,0xe8b4b1db101f01f1,0xb4bfb4b1edbfb4b0,0xb8b0b2d2d0b4b1ed,0x3cdbcd8b12f0efb8,0xfb8b8b7c117cdb3c,0x12dcd8b12ffb4b4b,0x2d8b8b72d2d115bf,0xedb1e8b4b2e8b12f,0x8beb4b4bfc1df4b0,0xb4b18b8b6c11db8b,0x4b0e8bab8bab12f4,0xb5db6d6ddb1e4b8b,0x51bdd6bf1be90df1,0x84b1d4b84b1d4b1b,0x4be90dfdde90dfdd,0xab4bfb4bab4bfbae,0xc4b6ddb6ddb7e4b,0x6ddb5b4b0c4b5b4b,0xc4b84bbc4e4b6ddb,0xdb3e4b1b51b584bb,0x4bfb4b8b0e4bfb4b,0xb5e7871d7871d73e,0xb1e7f41df20e71e5,0x2e5b0c1e5b1e71ea,0xeabbc28282bc20c,0x6dfb1cabab0cab0c,0xe25e5bfb3cdb1cdb,0xd1c6d6d3c1c5eab5,0xf5e5bab2e5b3c3c6,0x71eab1e21eab5b93,0x7051df20e71e5b1e,0x1e21e5b1e71eab1e,0x2e5b3c6d6d3c1eab,0x21eab5be0f5e5bab,0xe8b88b1d8b1eab1e,0xb0c2e5b0c1e5b1d0,0xeabbc0e8b88bbc8,0x8bfb8babab0cab0c,0x72e8b78bfb0e8b4b,0xab1e79bf20e71e5b,0xe8b28b5e5b1e71e,0xe8b3c8b5eab8b8b2,0xb5b4b9e5b8b8b4b0,0x1eab1e21ea]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w437,w0,w2,w25,w89,w124],[w439,w0,w1,w2,w25,w89,w124],[w0,w1,w440,w2,w25,w89,w124],[w0,w441,w1,w2,w25,w89,w124],[w0,w1,w2,w25,w89,w124,w442],[w424,w1,w2,w25,w89,w124],[w0,w160,w1,w2,w25,w89,w124],[w112,w0,w1,w2,w25,w89,w124],[w425,w0,w1,w2,w89,w124],[w0,w1,w2,w25,w109,w89,w124],[w424,w1,w25,w89,w124,w98],[w0,w160,w1,w25,w89,w124,w98],[w112,w0,w1,w25,w89,w124,w98],[w425,w0,w1,w89,w124,w98],[w0,w1,w25,w109,w89,w124,w98],[w159,w0,w1,w25,w89,w124,w98],[w0,w351,w1,w2,w25,w89,w124],[w451,w0,w1,w2,w25,w89,w124],[w0,w1,w386,w2,w25,w89,w124],[w0,w296,w1,w2,w25,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 314) (nx := stop_x_7) (decHints stop_P 1408 [0x28b28b1e5b78b78b,0x1e5b3c8b4b8b1eab,0xe71eab1e7a5f20e7,0x1eab5ba90df9e5b1,0xd787871d71eab1e2,0xc3c8b3c8b3cdb3c1,0x20c3e5b0c0c3c5b3,0xcabfbabbc28282bc,0x1e70e5bfbab0cab0,0xab1e729f20e71e5b,0x1eab1e21e5b1e71e,0x3c7e5bab2e5b1e3c,0xb3eab1e21eab5b5b,0x5b88b1d0e8b1d2e8,0xc1e2551df22c221e,0xe8b3e5b8b1e5b5e2,0xe5b0c8b5b5e8beb2,0xbc8b80e8bbc8b0c4,0xc8bab8bab8b0c8b,0x5bfb8b4b0e8bfb8b,0xcebeb3c5e25beb9e,0xc82c1d2c82c1d2c3,0x51df22c221e5b1e2,0x5b0c1e5b5e2c1e26,0x1cbc28282bc20c2e,0x1c0cebab1cabeb0c,0x5bfb3ceb1cdbebfb,0xbeb1cebeb1c1e23e,0xbeb9e5b3c1c6d1ce,0x1e2c3cebeb3c5e25,0xe2851df22c221e5b,0x2c1d2c82c1d6e2c1,0x1eeb1e21e5beb5b8,0x5b8b3ceb3c8b4e3c,0xc0e5b3c4e5beb5e,0xe25b5b0c3c0c1e5b,0xeb1e3c82bc282bc6,0x3c0c3cfb3c0c3c3c,0x83b2e5b1e80e5bfb,0x5b1e3b2e8461df4e,0xb3ca1df1e81e5b3b,0xe85b3b9e5b1e0b3c,0x1d2c82c1d2c5e0b1,0xc222c2e5b1e2c82c,0x5b5e2c1e2b51df22,0xfb5bfbfb5b5b0c1e,0xbc28282bc20c4b5b,0xcab1cab4cda1df1c,0xc0c0c4cdbfb1c4c4,0x24b4e5bfbfc3c0c1,0xc4b1c4bfa1df1c1e,0xc3cdb1cdbfc4b1c4,0x5e5b4c5b5b21e5bf,0xb3cdbdb3c5e25b4c,0x1e5b1d0e8b88b1d8,0x5bfb5bfbfb5b5b0c,0xc0e8b88bbc8b0c8b,0x1df8bab8bab0e8bb,0x8b0c8b0c8bfb8b2d,0xf22c221e5b1e8bfb,0xe5b8b5b5e2c1e239,0x4b5e8b0b1df2e8b3,0xb3c5e25b4b9e5b8b,0x2e8461df4e83c4b4,0x1e81eac1e8ac2e5b,0xbac5b1e7c1e81e5b,0xce20df4c1b1df1e5,0xe7c5bac5e5b1e7c4,0xdf22c221e5b1e2c1,0xd2c82c1d2c1e2561,0xbd90df5b5e2c82c1,0xda1df3d1df1e21e5,0x8b4c89f4d1df8b4c,0xdfebeb3b1df2b1df,0xe5b3cdbdb3c4c4c1,0xf0c5bfb5bfb5b0c2,0xe5bb0f2e5bfb5bb0,0xbc282bc25bd90df3,0xcdbfb3c0e5b5e282,0xedbeb3cfb3c0ceb0,0x1df22c2e21e2c3c0,0xb3b3b0b0b1e2c207,0xf4c4b1df1e25b3b5,0xbac1df0b0b4c6c1d,0xe21e5b6d1df5b0e0,0xe5b1e0b3e5b1e0b1,0xc3b0e2c3b2c5b3b2,0x1e2661df22c223e2,0xd1df5b2c3e5b5e2c,0xf9bac2e2ac20e5b6,0xc4cb0f9b4c4c5b1d,0xcdb0c0c4cdbfb3c4,0x25b4b5bfbfb4c3c0,0xc4b9b4b7b1df9b1e,0x4bbc1dfdb4c4b3c4,0xb5e24b3e5b4c3cdb,0xbdb3c7d1df5b23e5,0x4c2e5b8d1df5b3cd,0xe5b3b2e2c3b2c5b,0xbb0f0e4bac2e2ac2,0xfbfb4b3c9d1df0e4,0xfb3c0c0c4b4b0c4b,0xf22c221e2c5b4b5b,0x23e5b5e2c1e2761d,0xe4b3c1e4bcbf4b1e,0x5b4b3c4b4bcc1df0,0xb3c3e5b5e22e5b4b,0x3e25b4b2e5b3c4b4,0xac7c7c6e2071df2c,0x1e7c5e2c5bac5bac,0x7c1df4c9b1df3e5b,0xb0e7cdc1df7c7c4c,0x5b1e7c1e5b7d1df5,0xf22c221e2c5bac2e,0xb0e2c3b2c1e2171d,0xd1df1e23e5b7e2c3,0xfbd1df4b4c5b1dfa,0x1dfab1df4b4ccd1d,0x3c4c8c1dfb0f4cbb,0xa0df3cdb0d1dfdb,0xe2ac21e5b8d1df5b,0xdbfb3c6e5b7e2ac0,0xbb0f5bfb3c0cdb0c,0xb0f3e5b3c1edb3c5,0xe2c3b2c5bd90df5b,0x4beb4b4cb0feb3b2,0xac2e2ac2dd1dfb0f,0xceb0cdbfb3c0e5b,0x21e2c5bb0f5bfb3c,0x5e2c1e2271df22c2,0xbcb1dfb0f1e23e5b,0xbebfdb3c4cb0febe,0xb5e21e5b1a0df3cd,0xf5b3c0edbeb3c3e5,0x7871d75beb3e5bb0,0xe7791df6c8e7871d,0xc1c0eab1e71eab1,0xbc6c0ceb5b1c5b6d,0xfb0eabbc6c86c86c,0xdbdbfb1cababfbab,0x1c4beb1cfb4bdb1c,0x4b1c3eab1e6cebeb,0x1eab1e6c4bdb1cdb,0x1eab4b4ceb4cdbeb,0xb88b1d8b1eab1e6c,0xb8b0c8b0eab1d0e8,0x88bbc8b0c8b5b8b5,0xfbabfb0eabbc0e8b,0xe8b4b8bfb8babab,0x891df6c4e71e8bfb,0x8beb8b1e71eab1e7,0x6c8b4b1e8b3eab5e,0x4beb4b4beb1eab1e,0x8b1eab1e6c1eab4b,0xddb88b1d0e8b1d2e,0x1a91df12d11db2d2,0x6d4e8b1e4b1e2d1e,0xb4b5e8bdb1df3e8b,0xb8b8b5b8b0c0c0e8,0x80e8bbc8b0c8b5b5,0xab8bab8bfb8bbc8b,0xab8bab8bfb8bfb8b,0xb6ddb6ddb1e1fb8b,0xf1d1c1e4b5e13e4,0x4b4b1c81c1d00f80,0x2a0df9db6d6ddb1c,0xfb91df2a0df3a0df,0xf2a0df92a0df00,0xbdb4b3a0df61f61f,0xb6d0c1cdbdb1c4bd,0xc89bc1c0cdb5b1c5,0xb1cab4bfb1cbc981,0x1cabdbfb1cfb61fa,0x6d1c6d4b1cfb4bab,0xa1df1c4b1c4b1c4b,0xcdb4b1c4c4b1c4b2,0xddb6ddb6ddb4bdb1,0xb4cdb4cdb4b6ddb6,0xb4b2a0df61f61f94,0x4bdbdb4b4bdbd]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 100 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w1,w2,w69,w89,w124],[w0,w1,w2,w7,w25,w89,w124],[w8,w0,w1,w2,w25,w89,w124],[w0,w107,w1,w2,w25,w89,w124],[w0,w1,w2,w25,w89,w95,w124],[w91,w0,w1,w2,w25,w89,w124],[w346,w0,w1,w2,w25,w89,w124],[w0,w1,w2,w25,w89,w124,w101],[w148,w0,w1,w2,w25,w89,w124],[w0,w1,w2,w25,w89,w92,w124],[w289,w0,w1,w2,w25,w89,w124],[w0,w1,w2,w25,w89,w124,w98],[w0,w1,w25,w89,w124,w98],[w144,w0,w1,w25,w89,w124],[w0,w1,w2,w25,w89,w124,w428],[w290,w0,w1,w2,w25,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 100) (nx := stop_x_8) (decHints stop_P 1157 [0xa1f03f3bc1ff5f3b,0xf13fc2f52fc4fa3f,0x2f3b0b23fd4f0bb3,0x33f3be1f3bc3f3b6,0xf0b32f3b43fd3f3b,0x53f0bc7fe4ff3fe3,0xb0b04f72f0b0bd2f,0xd0e5b1d5b1e0c1e3,0x9e3bf5fac1e3b5b1,0x4f1eac2e0c5b1e0c,0x8b4b8b3c8b24f8b1,0xe0c5b7e0c5b0c0c,0x5bbc5bac0e5bbc5b,0xbfb0e5bab0e5b06f,0x3c5eacfb5b34f0e5,0x5b3b5b1d5b3c6d6d,0xbc5b0c5b1e0c1d0e,0xab0e5bbc0e5bac5b,0xfbf5bfb5bb9f0e5b,0x5b0c0c1e3bfb0e5b,0xe3bc1fac0e3b0e0c,0xf1eac0e0c5b0e0c9,0xc6d6d3cfcd9ffcc9,0xc0c5b5e0c5b0c0c3,0xd6d3c5eac0e0c5b0,0xa9f1d78a9f1d73c6,0xf7a9f7a9f7a9f78,0xf752f22fa9f22f7e,0x7aba9fab722f6c22,0xf0eaba9f7a9f7a9f,0x5be2f5b7c0df0ce0,0x22f822fbc6c0ce0f,0x860df16f63fbc6c8,0x36fe7f26ff4ffbcd,0xc9f14fe0fe0ffbcd,0x6c22f22f6ce0fe0f,0xd16f63f0eab05fab,0xccd66f56f46f15fc,0xababe0f6c22f22f6,0xfe0f54f76fe0f44f,0xf6cab22fab6ccd25,0xabcd22f6c22f6c22,0xf6c5e78b8b7abf2f,0xd0eab1d2eab1e7c2,0xc8bfc8beb1e78ab1,0x3eab05fab8b6c8b6,0xc8b4b8b4bab860df,0xbab0cab0c2eab1e6,0xeb0cfab5bab0cab5,0x2eab4b86feb64f4c,0xb1e6c8abbc0eabbc,0xfbab96f0eabfb5ea,0xbab1d0eab8ab1dab,0x5bab5bab0cab22fa,0xc0eab8abbcab0cab,0xeabe9fabfb1eabb,0xeab1e713f6c8e7fb,0x6cebd9f24feb2e72,0x7fb5faba6f2eab1e,0xb1eab1e6cb5f08ff,0xbb5f82feb18f1cfe,0xd1d8b1eab2e6c2ea,0xc8b0eab1d788b82,0xbc8b0cfc5b8b5bfc,0xf16f63fbc6c88b81,0x35f8b73f4bfb8b22,0xfc7372d8b8b7fb4b,0x7b3f860df990df37,0xbab7860df6c860df,0x8ba90dffc4b7377a,0x8b18b6ca90df8bfc,0xbaba6f0eab16f63f,0x6c8b2cf4bb6f8b4,0xc4b93fababfc6cfc,0xbab6c4bc6ffc28f4,0xcab4b4b6c4c6c6ca,0x5e0bd4f7c8e0bab4,0xb1d0e0b1d0b1efb,0x5f1e7c8b6d8bdb0b,0xfbb6f8bf7f8b46f1,0xddb1e7c2efb74f1e,0x8ffbf9ffbfb6ddb6,0xc8b5b8b0cdb1efb3,0xc7c1efb1e7c5bdb0,0xf1efb7c7cbc0e7cb,0x6f35f8bab8b0af3c,0xb1d0b74ffbfbabd,0x5b4b0cdb0efb1d2e,0x2e7cbc7c0c4b5bdb,0xbabdbab4b36fdbbc,0xc8e0bfb74ffb4cf4,0x4bdb1efb5e0b23f7,0x4b66f56f1e7c4b6d,0xb74f0efb2cf4b08f,0xb6ddb6ddb1e7c0ef,0xc1e3b5efb1e7c3ef,0x1e3be1fac0e3b1e0,0x5b1d0e5b1d5b1eab,0x1eab1eac1e0c2e3b,0x8f2e5b48f5b45f5b,0xc3c6d6d3c1af5b5,0x5b0c0c5b0c0c5b7e,0xe5bbc5b1eab0e0c,0x1eab0e0c2eac5bbc,0xbfb5be6f0e5bfb5b,0xe5b1d0e5b3b5b1d5,0xc5b0c84f0e5b2af0,0xcbc0e5bac5bbc5b0,0xe5bf6f5bfb5b0e0,0xac0e3b1e0c1e3bfb,0xc2e3babab2e3b33f,0xab44f1eac0c5b1e0,0xe0c3c6d6d3c93fab,0xbac0e0c5b2e0c5b4,0xbab6dab3c2eacaba,0xc0c5b0c5b0e0c1e3,0xfb5e3bd3fac0e3b0,0x1d0e5b1d5b1d5b1e,0xc5b0e0c55f5b3b5b,0x4c76f1eac0c0c5b0,0xefbf9ffbfb4c1cf,0xe0c65f2e5b68f5b,0xc5b0e0c5b0e0c5b,0xfb0c0cfb5e0c5b0e,0xbc5bbc5b1efb1eac,0xb75f5bac5bbc0e5b,0xcab2e5b94f5b1ef,0xb0b3b0b3b0b3b0e,0xb0b3b0e0b3b43f7c,0xb5b5b0b3b1efb0b3,0xf54fac7c7cac3af0,0xb38ffbfb28f18f64,0xcac4af5b5b78f0ef,0xb5b7cac1efb7cac7,0xb5b17f1efb07f7c5,0x4e3bfb03fe0c5cf5,0xeac1efb5e3b32fac,0xefbc6f82f86f25f1,0xf7c8e0b5efb1eac1,0xab1efb1eab1e0b72,0x6deb0bab1d0eab1d,0x1efb1eab1e7ceb6d,0x1e7ca4f2eab27fab,0x5bab0cab3efb1eab,0x1efb1eab5bab0cab,0xfb7cabbc0eabbcab,0xb1d0bab4efbab1e,0xdb83f4c36fdb1d2e,0x5bdb0cdb88f4c35f,0x2e7cbc7c0cdb5bdb,0x7c8e0bfbab1efbbc,0xefb0babab2e0b04f,0xf2f1e7cdb6d6ddb1,0xdb1e7c1efb4cabab,0xabab7c3efb6dabab,0xefbab4efb7c]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 16 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w25,w89,w124]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 16) (nx := stop_x_9) (decHints stop_P 43 [0xcf5fbc1dbcbc5e1d,0xc03fc1f0c5e1d1eb,0x2fc4fa3fa1f1ebc0,0xc1ebcfb13fc2ffb5,0x2f23f0cd4f0cb3f0,0x1ffb5ebcfbc3f0c6,0xfb33fe]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0x3377ffaa0c5cc080
def wit : Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 20) (p1 := 21) (p2 := 53) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130671__k13

theorem PEqualNP.Outside.V_meta_130671__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708713923979821184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708713923979821184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130671__k13.upper, PEqualNP.Outside.V_meta_130671__k13.lower⟩
