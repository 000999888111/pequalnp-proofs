import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128107__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffccccffffccccffffccccffffcccc
def w6:=0xf000f000f000f000f000f000f000f000
def w7:=0x44444444444444444444444444444444
def w8:=0xf000f000f000f000f000f000f000f0
def w9:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w10:=0x30303030303030303030303030303030
def w11:=0x88888888888888888888888888888888
def w12:=0x55005500550055005500550055005500
def w13:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w14:=0x33003300330033003300330033003300
def w15:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w16:=0xffffff00ffffff00ffffff00ffffff00
def w17:=0x50505050505050505050505050505050
def w18:=0xffff4444ffff4444ffff4444ffff4444
def w19:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w20:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w21:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w22:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w23:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w24:=0x22222222222222222222222222222222
def w25:=0xffff5500ffff5500ffff5500ffff5500
def w26:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w27:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w28:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w29:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w30:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w31:=0xecececececececececececececececec
def w32:=0xff000000ff000000ff000000ff00
def w33:=0xf000f000f000f000f000f000f000f00
def w34:=0x3300000033000000330000003300
def w35:=0xf030f000f030f000f030f000f030f0
def w36:=0x55554444555544445555444455554444
def w37:=0xff00cc00ff00cc00ff00cc00ff00cc
def w38:=0xffff3300ffff3300ffff3300ffff3300
def w39:=0xf0f00000f0f00000f0f00000f0f0000
def w40:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w41:=0x3030000030300000303000003030
def w42:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w43:=0xf0f00000f0f00000f0f00000f0f00000
def w44:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w45:=0xffccffccffccffccffccffccffccffcc
def w46:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w47:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w48:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w49:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w50:=0xffffffff00000000ffffffff00000000
def w51:=0xf0f00000f0f00000f0f00000f0f0
def w52:=0xfafafafafafafafafafafafafafafafa
def w53:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w54:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w55:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w56:=0xff004400ff004400ff004400ff004400
def w57:=0xffff3030ffff3030ffff3030ffff3030
def w58:=0xff000000ff000000ff000000ff0000
def w59:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w60:=0xccffccccccffccccccffccccccffcccc
def w61:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w62:=0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
def w63:=0xcccc0000cccc0000cccc0000cccc
def w64:=0x70707070707070707070707070707070
def w65:=0xaaff88ccaaff88ccaaff88ccaaff88cc
def w66:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w67:=0xffffffccffffffccffffffccffffffcc
def w68:=0xfccc0000fccc0000fccc0000fccc
def w69:=0xf00ff000f00ff000f00ff000f00ff00
def w70:=0x10101010101010101010101010101010
def w71:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w72:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w73:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w74:=0xf888f888f888f888f888f888f888f888
def w75:=0xffccccccffccccccffccccccffcccccc
def w76:=0xfffff000fffff000fffff000fffff000
def w77:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w78:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w79:=0x32323232323232323232323232323232
def w80:=0x33333300333333003333330033333300
def w81:=0x54545454545454545454545454545454
def w82:=0xbabababababababababababababababa
def w83:=0xbbbbbb00bbbbbb00bbbbbb00bbbbbb00
def w84:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w85:=0xf0f03000f0f03000f0f03000f0f03000
def w86:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w87:=0xff000000ff000000ff000000ff000000
def w88:=0xffffbb00ffffbb00ffffbb00ffffbb00
def w89:=0xfffffcccfffffcccfffffcccfffffccc
def w90:=0xffcc0000ffcc0000ffcc0000ffcc
def w91:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w92:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w93:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w94:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w95:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w96:=0xf003f000f003f000f003f000f003f00
def w97:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc
def w98:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w99:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w100:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w101:=0xbb000000bb000000bb000000bb00
def w102:=0xff004400ff004400ff004400ff0044
def w103:=0xff00f000ff00f000ff00f000ff00f0
def w104:=0xf0f03000f0f03000f0f03000f0f0300
def w105:=0x30003000300030003000300030003000
def w106:=0x30f030f030f030f030f030f030f030f0
def w107:=0x50f050f050f050f050f050f050f050f0
def w108:=0x55004400550044005500440055004400
def w109:=0x55555500555555005555550055555500
def w110:=0x66666666666666666666666666666666
def w111:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w112:=0xaa00bb00aa00bb00aa00bb00aa00bb00
def w113:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w114:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w115:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w116:=0xfcfcfcccfcfcfcccfcfcfcccfcfcfccc
def w117:=0xff0ff000ff0ff000ff0ff000ff0ff000
def w118:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w119:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w120:=0xfff0fcf0fff0fcf0fff0fcf0fff0fcf0
def w121:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w122:=0xffff4400ffff4400ffff4400ffff4400
def w123:=0xa0f00000a0f00000a0f00000a0f0
def w124:=0xccfc0000ccfc0000ccfc0000ccfc
def w125:=0xa000a000a000a000a000a000a000a
def w126:=0xff33cc00ff33cc00ff33cc00ff33cc
def w127:=0x3000300030003000300030003000300
def w128:=0xeee0eee0eee0eee0eee0eee0eee0eee
def w129:=0xf0f0b000f0f0b000f0f0b000f0f0b00
def w130:=0x33303300333033003330330033303300
def w131:=0x33330000333300003333000033330000
def w132:=0x33333030333330303333303033333030
def w133:=0x44f444f444f444f444f444f444f444f4
def w134:=0x55505550555055505550555055505550
def w135:=0xb8b8b8b8b8b8b8b8b8b8b8b8b8b8b8b8
def w136:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w137:=0xbbb0bb00bbb0bb00bbb0bb00bbb0bb00
def w138:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w139:=0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w140:=0xccff0000ccff0000ccff0000ccff0000
def w141:=0xcececececececececececececececece
def w142:=0xd8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8
def w143:=0xddccddccddccddccddccddccddccddcc
def w144:=0xe0eee0eee0eee0eee0eee0eee0eee0ee
def w145:=0xe2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2
def w146:=0xe4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4
def w147:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w148:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w149:=0xeecceecceecceecceecceecceecceecc
def w150:=0xf0f05000f0f05000f0f05000f0f05000
def w151:=0xf0f0b000f0f0b000f0f0b000f0f0b000
def w152:=0xf0f0f040f0f0f040f0f0f040f0f0f040
def w153:=0xf100f100f100f100f100f100f100f100
def w154:=0xf222f222f222f222f222f222f222f222
def w155:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w156:=0xf444f444f444f444f444f444f444f444
def w157:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w158:=0xff00f000ff00f000ff00f000ff00f000
def w159:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w160:=0xff0fcc0cff0fcc0cff0fcc0cff0fcc0c
def w161:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w162:=0xffff3000ffff3000ffff3000ffff3000
def w163:=0xffffccfcffffccfcffffccfcffffccfc
def w164:=0xffffff44ffffff44ffffff44ffffff44
def w165:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w166:=0xcccccccc00000000cccccccc
def w167:=0xf0000000f0000000f0000000f0
def w168:=0x3000000030000000300000003000
def w169:=0x5500000055000000550000005500
def w170:=0xb0b00000b0b00000b0b00000b0b0
def w171:=0xbafa0000bafa0000bafa0000bafa
def w172:=0xf0000000f0000000f0000000f000
def w173:=0x300030003000300030003000300030
def w174:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w175:=0xf0b0f000f0b0f000f0b0f000f0b0f0
def w176:=0xffff0000ffff0000ffff0000ffff00
def w177:=0x2020202020202020202020202020202
def w178:=0x2aa02aa02aa02aa02aa02aa02aa02aa
def w179:=0x3003300030033000300330003003300
def w180:=0x5005500050055000500550005005500
def w181:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w182:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
def w183:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w184:=0x2f222f222f222f222f222f222f222f22
def w185:=0x30003300300033003000330030003300
def w186:=0x32223222322232223222322232223222
def w187:=0x32fa32fa32fa32fa32fa32fa32fa32fa
def w188:=0x33033300330333003303330033033300
def w189:=0x33303330333033303330333033303330
def w190:=0x33333000333330003333300033333000
def w191:=0x3b0a3b0a3b0a3b0a3b0a3b0a3b0a3b0a
def w192:=0x3f0f30003f0f30003f0f30003f0f3000
def w193:=0x3f0f33003f0f33003f0f33003f0f3300
def w194:=0x40f040f040f040f040f040f040f040f0
def w195:=0x44447744444477444444774444447744
def w196:=0x44554444445544444455444444554444
def w197:=0x44ff000044ff000044ff000044ff0000
def w198:=0x44ff444444ff444444ff444444ff4444
def w199:=0x44ff44f444ff44f444ff44f444ff44f4
def w200:=0x45454444454544444545444445454444
def w201:=0x4f444f444f444f444f444f444f444f44
def w202:=0x4f4f44444f4f44444f4f44444f4f4444
def w203:=0x54445444544454445444544454445444
def w204:=0x54544444545444445454444454544444
def w205:=0x54fc54fc54fc54fc54fc54fc54fc54fc
def w206:=0x55007530550075305500753055007530
def w207:=0x55444444554444445544444455444444
def w208:=0x55505500555055005550550055505500
def w209:=0x55550000555500005555000055550000
def w210:=0x55f544f455f544f455f544f455f544f4
def w211:=0x5d0c5d0c5d0c5d0c5d0c5d0c5d0c5d0c
def w212:=0x5f0f55005f0f55005f0f55005f0f5500
def w213:=0x73507350735073507350735073507350
def w214:=0x75307530753075307530753075307530
def w215:=0x88ff88cc88ff88cc88ff88cc88ff88cc
def w216:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w217:=0x8acf88cc8acf88cc8acf88cc8acf88cc
def w218:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w219:=0x8f888f888f888f888f888f888f888f88
def w220:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w221:=0xa8fc88cca8fc88cca8fc88cca8fc88cc
def w222:=0xa8fca8fca8fca8fca8fca8fca8fca8fc
def w223:=0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w224:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w225:=0xaaaababaaaaababaaaaababaaaaababa
def w226:=0xaaaabbaaaaaabbaaaaaabbaaaaaabbaa
def w227:=0xaaf0b8f0aaf0b8f0aaf0b8f0aaf0b8f0
def w228:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w229:=0xaafabafaaafabafaaafabafaaafabafa
def w230:=0xab00ab00ab00ab00ab00ab00ab00ab00
def w231:=0xab00bb00ab00bb00ab00bb00ab00bb00
def w232:=0xae0cae0cae0cae0cae0cae0cae0cae0c
def w233:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w234:=0xaeeeaeeeaeeeaeeeaeeeaeeeaeeeaeee
def w235:=0xaf00af00af00af00af00af00af00af00
def w236:=0xb0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0
def w237:=0xb3a0b3a0b3a0b3a0b3a0b3a0b3a0b3a0
def w238:=0xba00bb00ba00bb00ba00bb00ba00bb00
def w239:=0xba30ba30ba30ba30ba30ba30ba30ba30
def w240:=0xbb0bbb00bb0bbb00bb0bbb00bb0bbb00
def w241:=0xbbb0bbb0bbb0bbb0bbb0bbb0bbb0bbb0
def w242:=0xbbbbbb88bbbbbb88bbbbbb88bbbbbb88
def w243:=0xbf0fbb00bf0fbb00bf0fbb00bf0fbb00
def w244:=0xc8fac8fac8fac8fac8fac8fac8fac8fa
def w245:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w246:=0xccccccfcccccccfcccccccfcccccccfc
def w247:=0xccccfcccccccfcccccccfcccccccfccc
def w248:=0xccccffccccccffccccccffccccccffcc
def w249:=0xccffc0f0ccffc0f0ccffc0f0ccffc0f0
def w250:=0xccffccfcccffccfcccffccfcccffccfc
def w251:=0xcd00cd00cd00cd00cd00cd00cd00cd00
def w252:=0xce0ace0ace0ace0ace0ace0ace0ace0a
def w253:=0xceeeceeeceeeceeeceeeceeeceeeceee
def w254:=0xcf00cc00cf00cc00cf00cc00cf00cc00
def w255:=0xcfc0cf00cfc0cf00cfc0cf00cfc0cf00
def w256:=0xcfcfcf00cfcfcf00cfcfcf00cfcfcf00
def w257:=0xd0c0d0c0d0c0d0c0d0c0d0c0d0c0d0c0
def w258:=0xd5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0
def w259:=0xdc50dc50dc50dc50dc50dc50dc50dc50
def w260:=0xe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0
def w261:=0xe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0
def w262:=0xea00ea00ea00ea00ea00ea00ea00ea00
def w263:=0xeac0eac0eac0eac0eac0eac0eac0eac0
def w264:=0xec00ec00ec00ec00ec00ec00ec00ec00
def w265:=0xeca0eca0eca0eca0eca0eca0eca0eca0
def w266:=0xf000c000f000c000f000c000f000c000
def w267:=0xf000f030f000f030f000f030f000f030
def w268:=0xf000ff00f000ff00f000ff00f000ff00
def w269:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w270:=0xf0f04040f0f04040f0f04040f0f04040
def w271:=0xf0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0
def w272:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w273:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w274:=0xf300f300f300f300f300f300f300f300
def w275:=0xf3f03300f3f03300f3f03300f3f03300
def w276:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w277:=0xf4f44444f4f44444f4f44444f4f44444
def w278:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w279:=0xf500f500f500f500f500f500f500f500
def w280:=0xf5f05500f5f05500f5f05500f5f05500
def w281:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w282:=0xfbf0bb00fbf0bb00fbf0bb00fbf0bb00
def w283:=0xfbf0fbf0fbf0fbf0fbf0fbf0fbf0fbf0
def w284:=0xfc00cc00fc00cc00fc00cc00fc00cc00
def w285:=0xfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0c
def w286:=0xfcfcccfcfcfcccfcfcfcccfcfcfcccfc
def w287:=0xfeeefeeefeeefeeefeeefeeefeeefeee
def w288:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w289:=0xff00cf00ff00cf00ff00cf00ff00cf00
def w290:=0xff0f3000ff0f3000ff0f3000ff0f3000
def w291:=0xff0f4404ff0f4404ff0f4404ff0f4404
def w292:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w293:=0xff444444ff444444ff444444ff444444
def w294:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w295:=0xffccf0c0ffccf0c0ffccf0c0ffccf0c0
def w296:=0xffccfcccffccfcccffccfcccffccfccc
def w297:=0xfff0cf00fff0cf00fff0cf00fff0cf00
def w298:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w299:=0xffff0030ffff0030ffff0030ffff0030
def w300:=0xffff44f4ffff44f4ffff44f4ffff44f4
def w301:=0xffffc0f0ffffc0f0ffffc0f0ffffc0f0
def w302:=0xffffcf00ffffcf00ffffcf00ffffcf00
def w303:=0xfffff0c0fffff0c0fffff0c0fffff0c0
def w304:=0xffffffffccccccccffffffffcccccccc
def s1_T : Nat := 0x18181818181818181818181818181818
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,9,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (4,5)) (RL (4,2))) (RL (4,0))) (RN (RL (4,6)) (RL (3,0)))) (RN (RN (RL (3,2)) (RL (3,7))) (RN (RL (3,1)) (RL (4,1))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w3,w31,w0],[3,2,6,5,1]),([w98,w2,w0],[1,2,5,6]),([w3,w2,w155],[1,2,4,3,6]),([w3,w2,w84],[3,4,2,1,5])]
noncomputable def s1_G2x1:=[([w42,w10,w3],[1,2,9]),([w3,w72,w2],[2,1,3,4,5]),([w3,w138,w0],[1,4,3,5,6]),([w2,w28,w0],[1,2,4,6,5]),([w71,w3,w0],[1,2,4,3]),([w78,w2,w0],[1,2,4,3]),([w3,w2,w278],[1,4,3,2,6]),([w79,w3,w0],[3,4,1,2]),([w81,w2,w0],[1,2,3,4]),([w11,w9,w0],[6,5,7]),([w30,w17,w2],[3,4,8])]
noncomputable def s1_D2:=(BN (BL s1_G2x0) (BL s1_G2x1))
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x1 : K true s1_T s1_t 1 s1_D1 s1_G2x1 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LN (LL s1_B s1_W s1_I1 s1_C2x0) (LL s1_B s1_W s1_I1 s1_C2x1))
noncomputable def s1_G3x0:=[([w22,w3,w2,w0],[3,4,1,6,2,8,5,0]),([w30,w3,w2,w0],[3,4,2,6,5,1,0]),([w17,w3,w2,w0],[4,3,1,5,2,6,0]),([w3,w2,w0,w52],[4,3,1,8,6,2,5,0]),([w10,w3,w2,w0],[2,1,3,5,4,6,0]),([w3,w2,w0,w13],[1,2,9,3,6,4,5,0]),([w3,w21,w2,w0],[1,2,3,6,9,5,4,0]),([w42,w3,w2,w0],[1,2,4,6,5,3,0]),([w11,w3,w2,w0],[5,6,2,4,3,1,0]),([w3,w2,w9,w0],[6,5,2,4,1,3,0]),([w24,w3,w2,w0],[5,6,1,4,3,2,7,0]),([w7,w3,w2,w0],[5,6,2,3,1,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
noncomputable def s1_G4x0:=[([w3,w2,w0],[1,2,3,4,5,6,0])]
noncomputable def s1_D4:=(BL s1_G4x0)
theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 63 (rfl)
def s2_T : Nat := 0x28282828282828282828282828282828
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (5,4)) (RL (5,2))) (RN (RL (3,1)) (RL (5,1)))) (RN (RN (RL (3,2)) (RL (3,4))) (RN (RL (5,7)) (RL (3,7))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w11,w22],[1,4,2]),([w30,w24],[1,3])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w22,w3,w2],[3,4,1,2,0]),([w30,w3,w2],[4,3,2,1,0]),([w11,w3,w0],[3,4,1,2,5,0]),([w24,w3,w0],[3,4,2,1,6,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w3,w2,w0],[1,2,3,7,4,8,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,9,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w9,w0],[1,3])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w9,w0],[1,3,2,5]),([w2,w9,w0],[2,6,4]),([w3,w9,w0],[2,5,1]),([w24,w2,w0],[6,2,1,3,0]),([w7,w3,w0],[4,7,1,3,0])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w3,w2,w0],[1,4,2,3,7,8,9,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,6,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,2))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,1)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w3,w2,w0],[1,3,2,4,5,6])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,4,s5_C.map (mkCut true s5_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w3,w2,w0],[1,2,4,3])]
noncomputable def s5_D2:=(BL s5_G2x0)
theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 63 (rfl)
def s6_T : Nat := 0x18e818e818e818e818e818e818e818e8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2]),(0x55555555555555555555555555555555,4,[2,1,3]),(0x33333333333333333333333333333333,4,[2,0,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s6_B s1_B s1_L rfl,mkSlice (w:=0) s6_B s2_B s2_L rfl,mkSlice (w:=0) s6_B s2_B s2_L rfl,mkSlice (w:=4) s6_B s3_B s3_L rfl,mkSlice (w:=0) s6_B s4_B s4_L rfl,mkSlice (w:=2) s6_B s5_B s5_L rfl,mkSlice (w:=1) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,0,2)]))) (RL (1,[(0,0,1)]))) (RN (RN (RL (1,[(0,0,2)])) (RL (0,[(3,0,1),(1,3,2)]))) (RL (0,[(0,0,2),(1,3,1)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,1),(3,3,2)]))) (RL (2,[(2,0,1)]))) (RN (RN (RL (1,[(2,0,2)])) (RL (0,[(2,1,2)]))) (RL (0,[(0,1,2),(3,3,0)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (2,[(2,0,1),(2,0,2)]))) (RL (1,[(2,0,1)]))) (RN (RN (RL (3,[(2,0,1)])) (RL (0,[(2,0,1),(1,3,2)]))) (RL (0,[(0,0,1),(1,0,1)])))) (RN (RN (RN (RL (0,[])) (RL (2,[(0,0,1),(0,0,2)]))) (RL (0,[(0,1,2),(1,3,0)]))) (RN (RL (1,[(0,0,2),(0,0,1)])) (RL (0,[(0,0,2),(3,3,1)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,2)]))) (RL (0,[(0,1,2)]))) (RN (RN (RL (3,[(3,0,1)])) (RL (0,[(1,1,2),(2,3,0)]))) (RL (0,[(2,0,1)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(3,0,1),(3,3,2)]))) (RL (0,[(3,1,2)]))) (RN (RL (2,[(2,0,2)])) (RL (2,[(0,0,1)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (1,[(2,0,1),(2,0,2)]))) (RL (0,[(0,0,2)]))) (RN (RN (RL (2,[(0,0,2)])) (RL (0,[(2,0,2)]))) (RL (0,[(3,0,1)])))) (RN (RN (RN (RL (3,[(1,0,1)])) (RL (0,[(1,0,2),(2,3,1)]))) (RL (0,[(3,0,2)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(0,0,1)])))))))
def s6_t : Tabs := (45,31,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RN (RL (3,2)) (RL (6,14))) (RN (RL (5,1)) (RL (3,9)))) (RN (RN (RL (11,15)) (RL (12,9))) (RN (RL (11,9)) (RL (5,9))))) (RN (RN (RN (RL (7,15)) (RL (6,0))) (RN (RL (12,13)) (RL (3,10)))) (RN (RN (RL (5,4)) (RL (6,13))) (RN (RL (5,13)) (RL (11,8)))))) (RN (RN (RN (RN (RL (3,1)) (RL (7,4))) (RN (RL (12,8)) (RL (11,1)))) (RN (RN (RL (6,2)) (RL (5,0))) (RN (RL (12,14)) (RL (6,9))))) (RN (RN (RN (RL (12,4)) (RL (12,10))) (RN (RL (11,10)) (RL (11,2)))) (RN (RN (RL (6,4)) (RL (12,0))) (RL (3,0)))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0:=[([w19,w74,w1],[7,5,1,3,4]),([w19,w6,w74],[7,11,4])]
noncomputable def s6_D2:=(BL s6_G2x0)
theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0:=[([w8,w24,w28,w0],[2,1,8,23,3,9,39]),([w11,w19,w6,w0],[1,7,3,4,39,6,10]),([w31,w0,w49,w1],[8,13,3,1,6,5,33]),([w8,w110,w9,w0],[1,23,4,10,5,6,7,39]),([w3,w19,w31,w6],[1,3,4,39,2]),([w8,w70,w11,w0],[4,3,1,6,18,10,5,39]),([w7,w31,w6,w0],[1,7,3,6,23,4,2,5,39]),([w31,w6,w0,w49],[11,2,1,8,5,40])]
noncomputable def s6_G3x1:=[([w28,w0,w26,w1],[7,12,3,2,9,5,36]),([w10,w17,w11,w6],[4,5,6,7,41,42]),([w3,w21,w31,w6],[1,3,4,6,7,8,39])]
noncomputable def s6_G3x2:=[([w33,w11,w19,w1],[1,12,7,5,3,4,46,39]),([w2,w19,w28,w6],[2,3,4,39,1]),([w11,w19,w6],[7,1,3,4,11,46,39,0]),([w93,w2,w19,w6],[2,9,11,46,23,4,37]),([w94,w3,w19,w6],[1,9,2,15,4,7,46,35]),([w3,w2,w19,w6],[1,2,9,4,46,37,35]),([w11,w9,w0,w153],[3,10,4,6,16,1,39]),([w11,w144,w0,w1],[1,7,6,12,10,3,39,35])]
noncomputable def s6_G3x3:=[([w95,w11,w9,w6],[1,3,4,6,5,18,39,46]),([w24,w28,w6,w0],[2,8,15,9,4,1,5,39]),([w8,w7,w31,w0],[1,2,7,17,3,6,39]),([w22,w2,w28,w6],[2,3,4,9,7,8,39]),([w9,w6,w0,w74],[7,11,6,5,1,40,0])]
noncomputable def s6_G3x4:=[([w9,w0,w74,w1],[7,5,11,6,1,33,0]),([w11,w19,w6,w1],[7,1,11,12,10,3,39,0]),([w70,w11,w6,w0],[4,3,1,18,5,39,46]),([w28,w6,w0,w26],[11,1,2,7,5,39,36]),([w11,w19,w9,w6],[3,4,1,16,7,39]),([w2,w19,w6,w49],[2,6,9,3,15,1,5,4,70]),([w3,w19,w6,w26],[1,9,6,3,23,2,5,4,46]),([w110,w9,w6,w0],[1,16,23,6,4,7,18,5,39]),([w8,w11,w19,w0],[1,3,4,39,5,46])]
noncomputable def s6_D3:=(BN (BL s6_G3x0) (BN (BN (BL s6_G3x1) (BN (BL s6_G3x2) (BL s6_G3x3))) (BL s6_G3x4)))
set_option maxHeartbeats 0 in theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C3x1 : K true s6_T s6_t 2 s6_D2 s6_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C3x2 : K true s6_T s6_t 2 s6_D2 s6_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C3x3 : K true s6_T s6_t 2 s6_D2 s6_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C3x4 : K true s6_T s6_t 2 s6_D2 s6_G3x4 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LN (LL s6_B s6_W s6_I2 s6_C3x0) (LN (LN (LL s6_B s6_W s6_I2 s6_C3x1) (LN (LL s6_B s6_W s6_I2 s6_C3x2) (LL s6_B s6_W s6_I2 s6_C3x3))) (LL s6_B s6_W s6_I2 s6_C3x4)))
noncomputable def s6_G4x0:=[([w106,w22,w3,w2,w1],[2,4,8,5,12,32,3,7,1,13,33,37,34,36]),([w30,w2,w148,w0,w1],[2,3,8,4,6,1,37,12,10,32]),([w8,w2,w28,w0],[2,7,1,3,4,5,10,39,54,9,0]),([w3,w2,w19,w6,w0],[1,2,4,39,37,6,10,35,0]),([w3,w72,w2,w6,w0],[7,2,1,4,3,8,9,6,19,45,40,32])]
noncomputable def s6_G4x1:=[([w11,w19,w9,w0,w1],[3,4,1,10,39,16,7,35,0]),([w7,w22,w2,w6,w0],[17,2,1,7,4,6,8,9,10,39,37,41,0]),([w22,w82,w2,w0,w1],[3,2,1,4,6,21,7,12,39,35,37,33]),([w22,w136,w2,w0,w1],[8,3,13,1,11,6,10,7,35,37,32,33]),([w8,w3,w82,w2,w0],[2,4,5,17,7,6,1,18,21,8,41,37,45]),([w8,w70,w3,w2,w0],[1,4,2,5,37,6,7,8,10,39,35,0]),([w191,w3,w2,w0,w1],[7,2,6,3,8,11,10,22,13,33,32])]
noncomputable def s6_G4x2:=[([w3,w2,w265,w0,w1],[8,1,5,6,3,4,2,33,32,38]),([w22,w2,w6,w0,w49],[8,14,11,2,1,9,7,3,21,34,32,33,0]),([w3,w2,w252,w0,w1],[7,12,2,6,5,8,13,32,33]),([w2,w146,w0,w1],[2,10,6,4,3,39,13,32,38,33]),([w30,w106,w3,w2,w1],[2,4,8,11,9,1,5,3,7,13,32,33,37,34]),([w8,w3,w2,w73,w0],[1,4,5,15,8,6,18,7,42,2,20,35,44]),([w3,w2,w260,w0,w1],[8,1,4,3,6,2,37,10,33,36])]
noncomputable def s6_G4x3:=[([w10,w111,w3,w2,w1],[1,3,7,10,2,32,8,4,12,13,35,36,34]),([w214,w3,w2,w0,w1],[7,3,1,4,5,2,14,6,32,36]),([w64,w3,w2,w6,w0],[1,2,7,8,3,6,33,5,36]),([w10,w3,w6,w0,w26],[1,7,14,2,3,9,11,5,34,32,36]),([w3,w135,w0,w1],[7,5,6,3,17,41,11,35,32,38])]
noncomputable def s6_G4x4:=[([w111,w3,w2,w13,w1],[7,3,12,8,14,10,9,4,2,34,37,32]),([w222,w3,w2,w0,w1],[7,3,10,8,5,14,1,28,6,33,38]),([w24,w10,w3,w6,w0],[8,2,1,15,4,42,7,18,9,5,35]),([w7,w31,w0,w1],[5,3,6,7,13,1,12,17,4,39,35,33,0]),([w94,w10,w3,w6,w0],[7,1,2,14,11,8,9,34,32,35,45]),([w205,w3,w2,w0,w1],[7,4,13,8,6,5,27,38,34,32]),([w3,w264,w31,w0,w1],[12,5,6,1,8,2,4,35,38]),([w3,w47,w31,w0,w1],[12,5,6,1,8,2,13,35,38])]
noncomputable def s6_G4x5:=[([w3,w31,w6,w0,w1],[1,14,2,12,39,5,33,56,0]),([w8,w17,w11,w2,w0],[3,4,8,5,66,9,10,2,42,0]),([w8,w11,w9,w0],[1,7,3,4,5,10,58,6,16,44,40,39,0]),([w22,w2,w0,w49,w1],[8,3,13,1,11,6,21,7,37,32,33,0]),([w8,w3,w2,w28,w0],[2,4,3,10,5,9,45,8,0]),([w3,w239,w2,w0,w1],[7,2,5,6,13,1,11,19,38,32]),([w10,w17,w11,w0,w1],[4,3,5,8,9,6,1,41,35,36,42,0]),([w8,w7,w17,w2,w0],[17,2,1,7,4,5,9,8,18,10,41,37]),([w3,w21,w31,w0,w1],[1,3,4,10,2,39,8,33,35,0])]
noncomputable def s6_G4x6:=[([w2,w19,w28,w0,w1],[2,3,4,10,39,35,37,0]),([w10,w11,w3,w6,w0],[7,3,4,6,8,9,1,2,5,41,0]),([w3,w31,w6,w0],[1,14,2,3,4,6,39,5,40,56,0]),([w3,w2,w31,w6,w0],[1,3,4,6,39,7,5,40,0]),([w3,w237,w2,w0,w1],[8,1,11,3,6,10,15,33,32,38]),([w11,w19,w0,w1],[1,3,4,10,7,48,11,39,12,5,35,0]),([w3,w2,w19,w0,w1],[2,4,10,37,48,35,34,38,32,0]),([w8,w24,w3,w21,w0],[15,1,4,2,8,42,9,7,5,35,39,0])]
noncomputable def s6_G4x7:=[([w8,w3,w2,w84,w0],[2,8,1,3,44,9,7,32,42]),([w22,w2,w28,w0,w1],[2,4,3,10,1,39,7,36,37,0]),([w95,w11,w9,w0,w1],[3,1,4,10,39,35,18,48,58,0]),([w2,w146,w9,w0,w1],[6,10,3,4,33]),([w8,w3,w72,w2],[1,7,4,2,5,6,10,69,67,37,41,45]),([w8,w71,w3,w0],[8,2,1,7,17,3,10,6,41,62,45,44]),([w8,w78,w2,w0],[7,1,2,8,15,3,10,6,42,60,44,45]),([w3,w236,w2,w0,w1],[8,1,3,13,6,33,37,12,32,35,69])]
noncomputable def s6_G4x8:=[([w71,w3,w6,w0,w1],[1,11,14,2,10,3,29,6,62]),([w8,w10,w22,w3,w2],[3,4,5,1,10,2,21,45,34,67]),([w78,w2,w6,w0,w1],[1,11,14,2,10,3,29,6,60]),([w3,w19,w31,w0,w1],[1,3,4,10,39,37,35,0]),([w7,w17,w2,w6,w0],[7,1,2,17,4,41,8,18,6,5,37]),([w93,w17,w2,w6,w0],[8,2,1,11,14,7,6,34,32,37,44]),([w3,w2,w84,w6,w0],[8,1,2,3,4,40,9,44,34]),([w8,w24,w10,w3,w0],[15,1,2,8,4,5,6,7,18,10,42,35]),([w107,w3,w21,w2,w1],[1,4,7,5,13,33,3,12,8,2,34,36,35,32])]
noncomputable def s6_G4x9:=[([w8,w3,w2,w19,w0],[1,2,4,39,37,5,35,0]),([w24,w3,w21,w6,w0],[15,1,2,8,4,9,7,6,10,39,35,46,0]),([w64,w3,w2,w6],[1,11,6,2,14,5,9,33,38,36]),([w33,w64,w3,w2,w1],[1,2,3,4,7,5,8,10,40,36])]
noncomputable def s6_G4x10:=[([w110,w9,w0,w1],[5,3,6,16,1,12,10,4,23,18,31,33,39,0]),([w11,w9,w6,w0,w1],[1,7,11,6,12,16,5,3,30,33,39,58,0]),([w128,w3,w2,w0,w1],[11,1,2,6,10,4,13,33,36,38,34]),([w8,w3,w72,w2,w0],[1,7,2,3,41,6,5,38,32,36]),([w81,w230,w2,w0,w1],[8,13,6,5,37,4,38]),([w3,w2,w19,w6],[1,2,9,4,6,37,35,70,46,39,38,0]),([w33,w3,w2,w19,w1],[1,2,12,13,9,6,5,38,0]),([w79,w3,w251,w0,w1],[7,12,6,5,8,2,4,35,38])]
noncomputable def s6_G4x11:=[([w11,w147,w9,w0,w1],[5,6,12,1,10,16,11,35,4]),([w17,w2,w142,w0,w1],[8,4,9,5,3,1,37,12,33]),([w17,w3,w66,w2,w1],[2,3,8,10,1,7,32,12,4,13,37,33,34]),([w17,w11,w2,w6,w0],[8,3,4,9,7,6,2,1,5,42,0]),([w3,w2,w9,w0,w153],[9,4,10,2,1,7,6,37,8,35,0]),([w3,w2,w144,w0,w1],[1,2,9,3,4,10,6,33,36,0])]
noncomputable def s6_G4x12:=[([w8,w7,w22,w2,w0],[17,2,4,1,7,41,6,8,5,37,39,0]),([w8,w3,w31,w0],[1,8,2,3,4,5,10,39,56,6,0]),([w2,w28,w6,w0],[1,11,2,3,4,9,39,5,43,54,0]),([w3,w2,w28,w6,w0],[2,4,9,3,39,8,5,43,0]),([w3,w21,w0,w26,w1],[7,3,12,2,14,9,20,8,35,32,36,0]),([w184,w3,w2,w0,w1],[8,13,1,9,3,6,4,24,33,32]),([w79,w3,w47,w0,w1],[7,12,6,5,8,13,35,36,38])]
noncomputable def s6_G4x13:=[([w8,w64,w3,w2,w0],[7,1,8,2,40,10,38]),([w70,w11,w0,w1],[4,3,5,6,1,11,7,12,18,10,50,35,48,39,0]),([w11,w3,w99,w0,w1],[6,3,4,5,8,2,7,35,36]),([w201,w3,w2,w0,w1],[7,12,2,6,3,9,4,24,36,32]),([w81,w55,w2,w0,w1],[8,13,6,5,7,12,37,38])]
noncomputable def s6_G4x14:=[([w33,w11,w9,w0,w1],[12,7,1,6,3,5,16,4,24,35,40,39,0]),([w10,w3,w135,w0,w1],[7,4,6,5,3,2,35,13,36]),([w3,w2,w6,w0,w74],[7,8,11,6,14,9,5,33,34,38,0]),([w219,w3,w2,w0,w1],[7,12,13,8,6,5,33,32]),([w11,w113,w2,w0,w1],[9,3,4,5,7,1,8,37,33]),([w2,w9,w6,w0,w49],[2,11,6,9,3,1,8,15,5,43,32,33,0]),([w3,w9,w6,w0,w26],[1,14,9,6,3,2,7,23,5,40,32,36,0]),([w3,w2,w6,w0,w287],[11,1,2,14,7,8,5,4,38,34]),([w3,w2,w6,w0,w154],[8,1,11,14,9,6,74,33]),([w24,w2,w6,w0,w49],[6,9,8,14,11,2,7,3,5,32,33]),([w3,w2,w6,w0,w156],[7,2,14,11,6,9,72,36]),([w7,w3,w6,w0,w26],[9,6,7,11,14,1,8,3,5,32,36])]
noncomputable def s6_G4x15:=[([w3,w145,w9,w0,w1],[9,10,3,4,36]),([w55,w2,w28,w0,w1],[13,9,5,2,7,1,12,37,38]),([w8,w3,w2,w31,w0],[1,3,4,5,10,6,44,7,0]),([w2,w262,w28,w0,w1],[13,5,9,2,7,1,4,37,38])]
noncomputable def s6_G4x16:=[([w64,w3,w2,w6,w1],[1,2,5,7,8,12,13,32,38,3,33,36]),([w71,w3,w6,w0],[7,2,14,1,17,3,9,6,11,10,62]),([w213,w3,w2,w0,w1],[8,1,11,5,3,2,4,9,33,34]),([w78,w2,w6,w0],[8,1,11,2,15,3,6,9,14,10,60]),([w8,w10,w11,w3,w0],[3,4,7,5,67,6,10,1,41,0]),([w24,w28,w0,w1],[5,3,9,8,12,2,13,15,4,39,37,36,0]),([w22,w3,w21,w2,w6],[3,4,6,2,9,1,34,46,0]),([w17,w2,w6,w0,w49],[2,8,11,1,3,6,14,5,34,32,33]),([w3,w232,w2,w0,w1],[7,12,13,8,9,5,38,32])]
noncomputable def s6_G4x17:=[([w8,w3,w2,w84],[1,3,8,2,5,4,9,44,66,68,42]),([w187,w3,w2,w0,w1],[7,12,2,4,9,5,25,37,38,32]),([w3,w21,w73,w0,w1],[1,3,9,20,4,2,8,13,37,36,39,35]),([w3,w21,w143,w0,w1],[7,3,12,2,14,9,10,8,37,35,32,36]),([w3,w2,w259,w0,w1],[8,1,5,9,12,2,14,22,32,38]),([w2,w142,w0,w1],[9,5,8,4,42,15,3,14,37,32,38]),([w8,w17,w3,w21,w2],[3,4,5,2,10,1,20,34,44,66]),([w10,w17,w3,w2,w6],[4,5,6,1,9,2,19,40,34,0]),([w3,w21,w6,w0,w26],[7,11,14,1,2,3,6,8,20,34,32,36,0])]
noncomputable def s6_G4x18:=[([w3,w2,w258,w0,w1],[7,3,2,14,9,10,17,38,33]),([w3,w2,w19,w6,w1],[1,2,9,10,12,6,13,38,3,37,35,0]),([w211,w3,w2,w0,w1],[7,12,3,9,8,14,10,19,33,38]),([w95,w3,w2,w9,w6],[4,6,9,1,2,5,7,37,8,35,0]),([w3,w244,w2,w0,w1],[7,2,10,3,5,11,8,26,9,37,38,32]),([w42,w107,w3,w2,w1],[1,4,7,14,6,2,5,3,12,8,32,36,35,34]),([w3,w82,w2,w6,w0],[2,7,4,6,9,17,1,18,8,5,37,34]),([w70,w3,w2,w6,w0],[1,2,4,9,6,7,8,37,5,35,0]),([w3,w2,w73,w6,w0],[1,8,4,9,6,15,18,7,2,5,34,35])]
noncomputable def s6_G4x19:=[([w3,w2,w0,w74,w1],[7,8,6,5,3,11,14,9,32,33,0]),([w3,w2,w0,w154,w1],[8,1,11,9,14,6,15,74,32]),([w24,w2,w0,w49,w1],[5,3,9,1,8,14,7,11,33,37,32]),([w3,w2,w0,w156,w1],[7,2,14,6,11,9,17,72,32]),([w7,w3,w0,w26,w1],[5,3,6,2,7,11,8,14,36,35,32]),([w3,w2,w19,w9,w6],[4,9,6,1,2,37,70,46,35,34,0]),([w3,w66,w2,w52,w1],[2,3,7,8,11,10,1,6,4,13,34,35,32]),([w3,w2,w263,w0,w1],[7,3,2,5,4,9,1,36,33])]
noncomputable def s6_G4x20:=[([w3,w145,w0,w1],[1,10,9,4,3,39,12,32,38,36]),([w3,w2,w261,w0,w1],[7,3,2,4,1,9,35,10,36,33]),([w3,w2,w257,w0,w1],[7,3,2,12,9,35,13,68,37,33,34,32]),([w2,w28,w6,w0,w1],[1,11,2,13,39,5,36,54,0])]
noncomputable def s6_G4x21:=[([w11,w9,w6,w0],[3,4,6,1,7,11,40,16,5,39,58,0]),([w93,w2,w9,w6,w0],[2,9,4,6,11,40,7,23,10,37,32,0]),([w94,w3,w9,w6,w0],[1,6,9,15,4,2,8,7,14,10,40,35,0]),([w128,w3,w2,w6,w0],[1,11,2,14,10,38,34,35]),([w3,w2,w9,w6,w0],[9,4,6,2,37,40,7,5,35,34,0]),([w42,w3,w149,w0,w1],[1,3,7,4,9,2,35,13,10,32]),([w186,w3,w2,w6,w0],[1,11,15,6,9,35,2,5]),([w3,w2,w253,w6,w0],[11,1,2,4,6,8,35,9,5,49,34]),([w203,w3,w2,w6,w0],[2,14,17,9,6,37,1,5]),([w3,w234,w2,w6,w0],[14,2,1,4,9,7,37,6,5,51,34])]
noncomputable def s6_D4:=(BN (BN (BN (BN (BL s6_G4x0) (BN (BL s6_G4x1) (BL s6_G4x2))) (BN (BL s6_G4x3) (BL s6_G4x4))) (BN (BL s6_G4x5) (BN (BL s6_G4x6) (BL s6_G4x7)))) (BN (BN (BN (BL s6_G4x8) (BL s6_G4x9)) (BN (BN (BL s6_G4x10) (BL s6_G4x11)) (BN (BL s6_G4x12) (BN (BL s6_G4x13) (BL s6_G4x14))))) (BN (BN (BN (BL s6_G4x15) (BL s6_G4x16)) (BL s6_G4x17)) (BN (BL s6_G4x18) (BN (BL s6_G4x19) (BN (BL s6_G4x20) (BL s6_G4x21)))))))
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x1 : K true s6_T s6_t 3 s6_D3 s6_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x2 : K true s6_T s6_t 3 s6_D3 s6_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x3 : K true s6_T s6_t 3 s6_D3 s6_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x4 : K true s6_T s6_t 3 s6_D3 s6_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x5 : K true s6_T s6_t 3 s6_D3 s6_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x6 : K true s6_T s6_t 3 s6_D3 s6_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x7 : K true s6_T s6_t 3 s6_D3 s6_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x8 : K true s6_T s6_t 3 s6_D3 s6_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x9 : K true s6_T s6_t 3 s6_D3 s6_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x10 : K true s6_T s6_t 3 s6_D3 s6_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x11 : K true s6_T s6_t 3 s6_D3 s6_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x12 : K true s6_T s6_t 3 s6_D3 s6_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x13 : K true s6_T s6_t 3 s6_D3 s6_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x14 : K true s6_T s6_t 3 s6_D3 s6_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x15 : K true s6_T s6_t 3 s6_D3 s6_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x16 : K true s6_T s6_t 3 s6_D3 s6_G4x16 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x17 : K true s6_T s6_t 3 s6_D3 s6_G4x17 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x18 : K true s6_T s6_t 3 s6_D3 s6_G4x18 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x19 : K true s6_T s6_t 3 s6_D3 s6_G4x19 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x20 : K true s6_T s6_t 3 s6_D3 s6_G4x20 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x21 : K true s6_T s6_t 3 s6_D3 s6_G4x21 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LN (LN (LN (LN (LL s6_B s6_W s6_I3 s6_C4x0) (LN (LL s6_B s6_W s6_I3 s6_C4x1) (LL s6_B s6_W s6_I3 s6_C4x2))) (LN (LL s6_B s6_W s6_I3 s6_C4x3) (LL s6_B s6_W s6_I3 s6_C4x4))) (LN (LL s6_B s6_W s6_I3 s6_C4x5) (LN (LL s6_B s6_W s6_I3 s6_C4x6) (LL s6_B s6_W s6_I3 s6_C4x7)))) (LN (LN (LN (LL s6_B s6_W s6_I3 s6_C4x8) (LL s6_B s6_W s6_I3 s6_C4x9)) (LN (LN (LL s6_B s6_W s6_I3 s6_C4x10) (LL s6_B s6_W s6_I3 s6_C4x11)) (LN (LL s6_B s6_W s6_I3 s6_C4x12) (LN (LL s6_B s6_W s6_I3 s6_C4x13) (LL s6_B s6_W s6_I3 s6_C4x14))))) (LN (LN (LN (LL s6_B s6_W s6_I3 s6_C4x15) (LL s6_B s6_W s6_I3 s6_C4x16)) (LL s6_B s6_W s6_I3 s6_C4x17)) (LN (LL s6_B s6_W s6_I3 s6_C4x18) (LN (LL s6_B s6_W s6_I3 s6_C4x19) (LN (LL s6_B s6_W s6_I3 s6_C4x20) (LL s6_B s6_W s6_I3 s6_C4x21)))))))
noncomputable def s6_G5x0:=[([w3,w2,w19,w9,w0,w1],[4,3,10,1,35,37,36,33,61,48,34,0]),([w8,w11,w3,w2,w0],[44,3,5,8,45,63,6,1,2,7,40,34,0]),([w8,w3,w2,w9,w0],[4,5,10,1,2,47,39,45,44,37,6,35,0]),([w8,w24,w3,w2,w0],[44,15,5,1,10,57,42,6,7,2,16,35,40,47,34,45,0]),([w8,w7,w3,w2,w0],[45,17,7,2,5,10,59,6,1,8,16,34,37,43,47,44,41,0]),([w30,w2,w9,w0,w1],[4,39,3,2,10,6,12,1,13,7,11,33,36,37,0]),([w3,w66,w2,w0,w1],[1,8,3,7,2,49,10,32,33,37,35,34,0]),([w14,w22,w3,w2,w0,w1],[1,6,10,8,3,33,13,4,7,5,2,21,12,26,32,36,35,38,0]),([w95,w3,w2,w9,w0,w1],[3,1,10,4,35,36,7,8,37,33,47,0])]
noncomputable def s6_G5x1:=[([w3,w9,w0,w13,w1],[39,4,3,6,2,5,1,12,8,14,13,36,33,20,35]),([w7,w3,w0,w13,w1],[4,41,6,5,3,2,14,8,7,11,13,36,35,33,0]),([w3,w31,w0,w1],[33,5,3,2,1,10,4,6,39,56,35,0]),([w3,w2,w31,w0,w1],[35,10,4,1,33,6,12,5,39,56,36,32,0]),([w22,w3,w21,w2,w0,w1],[4,3,2,1,10,34,48,9,6,36,0]),([w3,w2,w141,w0,w1],[35,7,4,12,6,5,2,34,3,33,13,36,32,38]),([w12,w3,w2,w0,w13,w1],[5,8,7,3,14,1,12,34,4,28,20,2,9,6,32,33,37,38,0]),([w55,w3,w2,w0,w13,w1],[6,8,5,7,4,12,35,3,1,27,20,2,14,9,33,36,32,38,0]),([w10,w11,w3,w0,w1],[4,3,6,5,7,8,2,50,14,36,13,11,35,34,0]),([w10,w3,w2,w0,w1],[7,12,4,3,6,5,35,36,34,33,37,38,32]),([w10,w17,w3,w2,w0,w1],[3,4,1,2,5,34,35,36,9,6,33,37,0])]
noncomputable def s6_G5x2:=[([w10,w55,w3,w2,w0,w1],[7,4,1,6,2,5,13,8,9,32,12,3,27,19,35,38,0]),([w98,w2,w0,w1],[33,5,3,34,4,1,10,8,14,6,61,35,36,38]),([w8,w17,w3,w2,w0],[8,2,3,4,1,34,55,9,10,5,45,44,0]),([w10,w12,w3,w2,w0,w1],[5,2,7,3,1,32,8,9,12,4,28,19,13,6,35,38,36,34,0]),([w10,w3,w82,w2,w0,w1],[4,7,17,6,5,2,35,9,3,19,33,41,36]),([w22,w3,w2,w6,w0],[8,3,4,2,40,1,34,14,9,6,10,43,38,32,51,0]),([w24,w10,w3,w0,w1],[4,35,1,2,6,5,14,3,13,12,36,34,18,8,42,37,0]),([w64,w3,w2,w0,w1],[7,12,8,13,3,4,5,33,36,32,38,0]),([w10,w3,w2,w61,w0,w1],[7,12,4,2,6,5,35,8,9,19,38,36]),([w10,w3,w2,w6,w0,w1],[1,11,2,53,34,32,9,36,35])]
noncomputable def s6_G5x3:=[([w3,w72,w2,w0,w1],[1,3,2,7,6,17,36,69,37,41,50,32,0]),([w22,w3,w47,w2,w0,w1],[8,4,12,6,1,2,7,32,5,21,13,3,25,10,33,36,38,34,0]),([w30,w3,w47,w2,w0,w1],[2,4,8,7,6,1,33,5,22,11,13,3,25,10,32,38,34,0]),([w10,w3,w2,w6,w0],[1,11,4,3,2,34,43,6,5,40,38,32,53,0]),([w30,w14,w3,w2,w0,w1],[11,6,10,7,2,8,3,32,1,5,13,4,22,26,33,38,0]),([w8,w3,w21,w2,w0],[1,7,4,3,45,2,34,49,9,10,5,44,0]),([w3,w2,w19,w0,w1],[1,2,3,4,10,39,37,12,13,48,61,21,20,35,32,38,36,33,0]),([w22,w3,w2,w6,w0,w1],[8,1,14,51,2,34,32,9,33,0]),([w107,w3,w2,w0,w1],[7,2,4,1,8,55,32,5,33,36,35,0]),([w111,w3,w2,w0,w1],[1,2,3,7,8,51,32,10,36,35,37,33,0]),([w106,w3,w2,w0,w1],[1,8,4,7,2,53,32,5,36,33,37,0]),([w7,w22,w2,w0,w1],[3,61,6,33,1,10,12,2,11,7,13,37,41,0])]
noncomputable def s6_G5x4:=[([w17,w218,w3,w2,w0,w1],[4,3,9,1,5,8,37,7,10,22,35,33]),([w71,w3,w0,w1],[33,2,3,36,6,1,10,7,62,41,38,0]),([w78,w2,w0,w1],[33,2,36,3,1,6,10,42,13,38,34,60,0]),([w17,w3,w21,w2,w0,w1],[3,4,2,1,9,34,52,10,5,33,37,0])]
noncomputable def s6_G5x5:=[([w11,w9,w0,w1],[5,3,10,4,33,7,6,58,1,16,35,39,0]),([w11,w3,w2,w6,w0,w1],[6,8,7,11,14,9,63,32,1,2,3,33,34,0]),([w3,w2,w9,w6,w0,w1],[1,2,9,47,6,32,7,8,3,37,33,35,36,34,0]),([w3,w2,w9,w0,w1],[10,3,6,37,36,47,33,35,34,32,0]),([w24,w3,w2,w6,w0,w1],[6,9,8,1,14,57,32,7,2,16,3,33,0]),([w7,w3,w2,w6,w0,w1],[9,6,7,2,11,59,32,1,8,16,3,36,0]),([w3,w2,w0,w274],[36,1,6,3,34,32,2,8,9,33,38]),([w3,w2,w148,w0,w1],[37,8,6,47,36,32,12,2,34,0])]
noncomputable def s6_G5x6:=[([w3,w2,w147,w9,w0,w1],[6,1,2,5,4,10,35,7,8,37,33,36,38,0]),([w14,w3,w2,w0,w52,w1],[5,7,2,3,11,8,13,34,4,21,1,26,6,9,32,36,35,38,0]),([w3,w2,w0,w279],[33,2,9,3,34,32,1,7,6,36,38]),([w3,w2,w149,w0,w1],[35,7,9,47,33,32,1,13,34,0]),([w17,w3,w2,w6,w0],[2,14,4,3,1,34,40,9,5,43,38,32,55,0])]
noncomputable def s6_G5x7:=[([w70,w3,w2,w0,w1],[4,1,6,2,37,35,5,7,8,10,12,9,13,39,38,32,0]),([w79,w3,w2,w0,w1],[35,7,9,4,12,34,3,5,50,37,71,32,0]),([w3,w2,w73,w0,w1],[35,9,4,1,8,6,5,3,12,18,37,33,42,14,32,38,34,0]),([w3,w2,w143,w0,w1],[35,7,9,12,3,14,32,6,57,37,33,34,0]),([w81,w3,w2,w0,w1],[37,8,6,4,34,3,5,73,52,2,35,32,0]),([w33,w11,w3,w2,w0,w1],[7,8,6,3,4,9,40,5,1,2,24,34,36,0]),([w33,w3,w2,w9,w0,w1],[1,2,9,3,4,6,37,5,7,8,24,34,33,36,35,0]),([w33,w24,w3,w2,w0,w1],[12,8,6,3,9,1,32,5,7,2,16,4,24,35,36,40,38,0]),([w33,w7,w3,w2,w0,w1],[13,7,9,3,6,2,32,5,1,8,16,4,24,37,33,43,38,0]),([w3,w2,w0,w281],[7,8,3,9,32,1,2,34,5,40,37,36,38])]
noncomputable def s6_G5x8:=[([w79,w3,w0,w1],[7,2,34,4,3,1,9,71,50,5,37,35,0]),([w3,w47,w2,w0,w52,w1],[7,5,9,2,4,37,8,21,1,11,13,3,25,6,32,33,36,38,0]),([w81,w2,w0,w1],[8,1,34,4,3,6,2,73,52,5,35,37,0]),([w3,w2,w0,w86],[7,8,6,3,34,32,1,2,5,43,35,33,38]),([w3,w82,w2,w0,w1],[37,6,4,2,7,9,3,5,13,35,18,11,33,32,38,41,34,36,0]),([w3,w136,w2,w0,w1],[37,8,6,13,3,11,32,9,59,35,33,34,0]),([w3,w2,w99,w0,w1],[35,7,4,6,5,13,34,3,32,33,37,36,0])]
noncomputable def s6_G5x9:=[([w2,w9,w0,w52,w1],[39,4,3,9,1,5,2,13,7,11,12,33,36,21,37]),([w24,w2,w0,w52,w1],[4,42,9,5,3,1,11,7,8,14,12,33,37,36,0]),([w3,w21,w2,w6,w0],[7,4,3,1,43,2,34,11,9,6,10,40,38,32,49,0]),([w3,w2,w6,w0,w49],[8,2,6,9,11,32,3,15,40,5,43,64,38,34,0]),([w3,w2,w6,w0,w26],[7,1,6,9,14,32,3,17,43,5,40,65,38,34,0]),([w3,w113,w2,w0,w1],[37,8,4,9,5,12,34,3,32,36,35,33,0])]
noncomputable def s6_G5x10:=[([w14,w17,w3,w2,w0,w1],[5,1,8,3,2,32,13,4,7,6,22,12,26,9,37,33,34,38,0]),([w42,w55,w3,w2,w0,w1],[1,4,7,8,9,34,2,5,12,3,27,19,14,10,32,38,36,0]),([w17,w11,w2,w0,w1],[4,3,9,5,8,7,1,52,11,33,12,14,37,34,0]),([w17,w3,w2,w0,w1],[8,13,4,3,9,5,37,33,34,36,35,38,32]),([w3,w138,w0,w1],[36,5,3,34,4,2,10,7,11,9,48,37,33,38]),([w55,w3,w21,w2,w0,w1],[13,9,7,4,2,1,12,33,3,27,8,5,20,10,36,34,38,32,0]),([w2,w28,w0,w1],[36,1,5,3,2,10,4,9,39,54,37,0]),([w3,w2,w28,w0,w1],[37,10,4,2,36,9,39,54,5,3,33,32,0]),([w8,w10,w3,w2,w0],[7,1,3,4,2,34,53,6,10,5,44,45,0]),([w12,w3,w21,w2,w0,w1],[2,9,10,7,3,12,32,4,1,28,8,5,20,13,36,33,37,38,0]),([w42,w12,w3,w2,w0,w1],[14,9,10,8,1,7,3,32,2,5,12,4,28,19,34,38,0]),([w10,w216,w3,w2,w0,w1],[4,3,6,5,2,7,35,8,10,19,37,36])]
noncomputable def s6_G5x11:=[([w10,w22,w3,w2,w0,w1],[3,4,1,2,6,34,50,10,5,36,35,0]),([w8,w22,w3,w2,w0],[8,2,3,4,44,1,34,51,6,5,10,45,0]),([w17,w3,w47,w2,w0,w1],[8,4,2,1,5,12,9,7,32,6,22,13,3,25,37,38,0]),([w3,w2,w84,w0,w1],[1,2,3,8,9,15,33,68,42,35,52,32,0]),([w17,w3,w2,w6,w0,w1],[2,14,1,55,34,32,6,33,37]),([w7,w17,w2,w0,w1],[4,37,2,1,9,5,11,3,12,13,33,34,18,7,41,35,0])]
noncomputable def s6_G5x12:=[([w42,w3,w9,w0,w1],[4,39,3,1,10,9,13,2,12,8,14,36,33,35,0]),([w3,w21,w2,w6,w0,w1],[7,2,11,49,1,34,32,6,36,0]),([w3,w2,w0,w49,w1],[37,8,6,13,3,11,32,9,64,36,35,33,0]),([w3,w2,w0,w26,w1],[35,7,9,12,3,14,32,6,65,33,37,34,0])]
noncomputable def s6_G5x13:=[([w24,w3,w21,w0,w1],[3,48,9,36,2,10,13,1,12,14,8,42,35,0]),([w17,w3,w2,w73,w0,w1],[4,8,15,9,1,5,37,6,22,3,42,36,33]),([w3,w233,w2,w0,w1],[37,8,4,13,9,5,1,34,3,36,12,33,32,38]),([w11,w3,w2,w6,w0],[40,3,14,11,43,1,2,7,9,8,6,5,34,63,32,0]),([w3,w2,w9,w6,w0],[9,4,1,2,6,37,39,43,40,35,5,32,47,34,0]),([w24,w3,w2,w6,w0],[40,15,9,8,1,14,6,7,2,16,5,42,35,57,32,43,0]),([w7,w3,w2,w6,w0],[43,17,6,7,2,11,9,1,8,16,5,37,41,59,32,40,0]),([w17,w3,w235,w2,w0,w1],[8,13,4,1,9,5,37,7,6,22,38,33]),([w93,w3,w2,w6,w0],[8,2,9,6,11,32,40,14,17,4,10,43,37,34,38,44,0]),([w94,w3,w2,w6,w0],[7,1,6,9,14,32,43,11,15,4,10,40,35,34,38,45,0]),([w3,w2,w6,w0],[7,8,1,2,3,32,34,9,6,40,43,33,36,38,0])]
noncomputable def s6_D5:=(BN (BN (BN (BL s6_G5x0) (BL s6_G5x1)) (BN (BL s6_G5x2) (BL s6_G5x3))) (BN (BN (BL s6_G5x4) (BN (BN (BL s6_G5x5) (BL s6_G5x6)) (BN (BL s6_G5x7) (BN (BL s6_G5x8) (BL s6_G5x9))))) (BN (BL s6_G5x10) (BN (BL s6_G5x11) (BN (BL s6_G5x12) (BL s6_G5x13))))))
set_option maxHeartbeats 0 in theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x1 : K true s6_T s6_t 4 s6_D4 s6_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x2 : K true s6_T s6_t 4 s6_D4 s6_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x3 : K true s6_T s6_t 4 s6_D4 s6_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x4 : K true s6_T s6_t 4 s6_D4 s6_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x5 : K true s6_T s6_t 4 s6_D4 s6_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x6 : K true s6_T s6_t 4 s6_D4 s6_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x7 : K true s6_T s6_t 4 s6_D4 s6_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x8 : K true s6_T s6_t 4 s6_D4 s6_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x9 : K true s6_T s6_t 4 s6_D4 s6_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x10 : K true s6_T s6_t 4 s6_D4 s6_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x11 : K true s6_T s6_t 4 s6_D4 s6_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x12 : K true s6_T s6_t 4 s6_D4 s6_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x13 : K true s6_T s6_t 4 s6_D4 s6_G5x13 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LN (LN (LN (LL s6_B s6_W s6_I4 s6_C5x0) (LL s6_B s6_W s6_I4 s6_C5x1)) (LN (LL s6_B s6_W s6_I4 s6_C5x2) (LL s6_B s6_W s6_I4 s6_C5x3))) (LN (LN (LL s6_B s6_W s6_I4 s6_C5x4) (LN (LN (LL s6_B s6_W s6_I4 s6_C5x5) (LL s6_B s6_W s6_I4 s6_C5x6)) (LN (LL s6_B s6_W s6_I4 s6_C5x7) (LN (LL s6_B s6_W s6_I4 s6_C5x8) (LL s6_B s6_W s6_I4 s6_C5x9))))) (LN (LL s6_B s6_W s6_I4 s6_C5x10) (LN (LL s6_B s6_W s6_I4 s6_C5x11) (LN (LL s6_B s6_W s6_I4 s6_C5x12) (LL s6_B s6_W s6_I4 s6_C5x13))))))
noncomputable def s6_G6x0:=[([w3,w2,w0,w13,w1],[34,1,8,4,3,6,65,7,5,36,35,20,2,33,32,38,0]),([w8,w3,w2,w0],[7,1,8,2,38,10,5,3,34,6,33,36,0]),([w22,w3,w2,w0,w1],[33,3,2,10,6,1,4,34,51,5,21,36,32,0]),([w30,w3,w2,w0,w1],[33,2,3,34,10,6,4,7,13,75,1,5,22,36,38,32,0]),([w10,w3,w2,w0,w1],[1,3,7,4,6,2,53,34,36,5,35,19,33,32,0])]
noncomputable def s6_G6x1:=[([w11,w3,w2,w0,w1],[33,5,3,36,6,7,8,63,1,2,34,32,0]),([w3,w2,w9,w0,w1],[5,3,10,4,1,2,47,36,33,6,37,35,34,32,0]),([w24,w3,w2,w0,w1],[33,9,15,5,8,1,3,57,36,2,16,35,34,32,0]),([w7,w3,w2,w0,w1],[36,6,17,5,7,2,3,59,33,1,16,37,34,32,0]),([w3,w2,w6,w0,w1],[32,11,14,1,2,6,9,38,34,33,36,0]),([w55,w3,w2,w0,w1],[33,13,5,32,9,38,1,7,8,3,36,34,0]),([w14,w3,w2,w0,w1],[32,11,10,1,5,8,2,38,36,35,33,34,0]),([w3,w47,w2,w0,w1],[32,12,5,36,6,2,8,7,38,3,33,34,0]),([w12,w3,w2,w0,w1],[32,14,10,2,5,7,1,38,33,37,36,34,0]),([w3,w2,w0,w52,w1],[34,2,7,3,4,5,8,9,64,33,37,21,1,36,32,38,0]),([w33,w3,w2,w0,w1],[32,12,13,34,7,38,8,6,9,33,36,0])]
noncomputable def s6_G6x2:=[([w3,w21,w2,w0,w1],[36,3,1,10,9,2,4,34,49,5,20,33,32,0]),([w17,w3,w2,w0,w1],[2,3,8,4,5,1,9,55,34,33,37,22,36,32,0]),([w42,w3,w2,w0,w1],[34,1,36,3,10,9,4,8,12,76,2,5,19,33,38,32,0]),([w3,w2,w6,w0],[7,8,1,2,3,6,9,11,14,32,34,38,33,36,0])]
noncomputable def s6_D6:=(BN (BL s6_G6x0) (BN (BL s6_G6x1) (BL s6_G6x2)))
set_option maxHeartbeats 0 in theorem s6_C6x0 : K true s6_T s6_t 5 s6_D5 s6_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x1 : K true s6_T s6_t 5 s6_D5 s6_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C6x2 : K true s6_T s6_t 5 s6_D5 s6_G6x2 = true := rfl
theorem s6_I6 : LevelNT true s6_T 6 s6_D6 := (LN (LL s6_B s6_W s6_I5 s6_C6x0) (LN (LL s6_B s6_W s6_I5 s6_C6x1) (LL s6_B s6_W s6_I5 s6_C6x2)))
noncomputable def s6_G7x0:=[([w3,w2,w0,w1],[7,8,6,4,1,3,2,5,38,9,0])]
noncomputable def s6_D7:=(BL s6_G7x0)
theorem s6_C7x0 : K true s6_T s6_t 6 s6_D6 s6_G7x0 = true := rfl
theorem s6_I7 : LevelNT true s6_T 7 s6_D7 := (LL s6_B s6_W s6_I6 s6_C7x0)
theorem s6_L : LowN true s6_R s6_T 8 := lowSearchT s6_B s6_I7 5 (rfl)
def s7_T : Nat := 0x6060606060606060606060606060606
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,7,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (1,0)) (RL (1,4))) (RN (RL (2,6)) (RL (1,3)))) (RN (RN (RL (2,3)) (RL (1,5))) (RL (2,0)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D0 : BTree StP := BL []
theorem s7_I0 : LevelNT true s7_T 0 s7_D0 := levelEmpty
noncomputable def s7_G1x0:=[([w30,w42],[1,2]),([w52,w13],[1,2])]
noncomputable def s7_D1:=(BL s7_G1x0)
theorem s7_C1x0 : K true s7_T s7_t 0 s7_D0 s7_G1x0 = true := rfl
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := (LL s7_B s7_W s7_I0 s7_C1x0)
noncomputable def s7_G2x0:=[([w30,w2,w0],[4,1,2,5,3,0]),([w2,w0,w52],[4,5,2,1,3,0]),([w3,w0,w13],[1,2,3,6,0]),([w42,w3,w0],[1,2,3,5,0])]
noncomputable def s7_D2:=(BL s7_G2x0)
set_option maxHeartbeats 0 in theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
noncomputable def s7_G3x0:=[([w3,w2,w0],[1,4,3,6,2,7,0])]
noncomputable def s7_D3:=(BL s7_G3x0)
theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchT s7_B s7_I3 63 (rfl)
def s8_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,8,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0:=[([w73,w0],[1,2]),([w2,w19],[1,6])]
noncomputable def s8_D1:=(BL s8_G1x0)
theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := rfl
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0:=[([w22,w2,w0],[1,4,3]),([w17,w2,w0],[1,4,2,7,0]),([w2,w9,w0],[3,5,1,6,2,0]),([w24,w2,w0],[7,3,1])]
noncomputable def s8_D2:=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0:=[([w3,w2,w0],[2,5,4,8,3,0])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0x25c025c025c025c025c025c025c025c
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,3,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[1,2,0])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s1_B s1_L rfl,mkSlice (w:=1) s9_B s7_B s7_L rfl,mkSlice (w:=0) s9_B s8_B s8_L rfl,mkSlice (w:=0) s9_B s5_B s5_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,2)]))) (RL (1,[(1,0,2)]))) (RN (RL (0,[])) (RL (0,[(2,0,1)])))) (RN (RN (RL (1,[])) (RL (0,[(1,1,2)]))) (RN (RL (2,[(0,0,2)])) (RL (0,[(1,0,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(2,1,2)]))) (RL (0,[(2,1,2)]))) (RN (RL (1,[(1,0,2),(1,1,2)])) (RL (0,[(2,0,1),(1,3,2)])))) (RN (RN (RL (0,[(1,1,2),(0,3,0)])) (RL (0,[(0,0,1)]))) (RN (RL (1,[(1,1,2)])) (RL (2,[(2,0,1)]))))))
def s9_t : Tabs := (18,22,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RL (4,5)) (RL (2,8))) (RL (9,13))) (RN (RN (RL (3,7)) (RL (9,0))) (RL (4,12)))) (RN (RN (RN (RL (9,8)) (RL (6,7))) (RL (2,1))) (RN (RL (4,0)) (RL (4,1))))) (RN (RN (RN (RN (RL (9,11)) (RL (3,11))) (RL (3,1))) (RN (RN (RL (2,0)) (RL (3,0))) (RL (4,8)))) (RN (RN (RN (RL (2,10)) (RL (9,12))) (RL (6,10))) (RN (RL (9,1)) (RL (3,10)))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D1 : BTree StP := BL []
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := levelEmpty
noncomputable def s9_G2x0:=[([w77,w59,w13],[1,3,11]),([w59,w86,w13],[1,3,4,2,28])]
noncomputable def s9_D2:=(BL s9_G2x0)
theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0:=[([w3,w157,w13,w1],[1,10,4,5,2,11,16,26]),([w178,w0,w13,w1],[1,3,4,8,7,5,12]),([w91,w30,w13,w1],[6,5,3,10,2,8]),([w3,w13,w1,w159],[6,2,1,3,4]),([w125,w3,w13,w1],[10,6,4,8,1,3,2,26]),([w59,w3,w13,w1],[6,2,4,28,1]),([w134,w13,w1,w27],[11,2,1,3,8,26]),([w3,w86,w13,w27],[1,10,5,12,11,2,4,7,28,0]),([w77,w127,w3,w0],[1,3,10,17,5,7,9]),([w59,w13,w1],[11,2,3,1,4,29,28,0])]
noncomputable def s9_G3x1:=[([w30,w98,w13,w1],[3,5,18,8,25]),([w77,w3,w13,w27],[3,5,1,8,24,0]),([w59,w13,w1,w27],[11,2,1,3,5,4]),([w223,w0,w13,w1],[1,3,4,11,15,5,12,2])]
noncomputable def s9_D3:=(BN (BL s9_G3x0) (BL s9_G3x1))
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x1 : K true s9_T s9_t 2 s9_D2 s9_G3x1 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LN (LL s9_B s9_W s9_I2 s9_C3x0) (LL s9_B s9_W s9_I2 s9_C3x1))
noncomputable def s9_G4x0:=[([w55,w3,w0,w13,w1],[5,2,1,4,3,24,8,11,16,7,12,29,0]),([w91,w3,w0,w13,w1],[5,6,10,4,3,1,8,21,7,12,2,23,0]),([w125,w3,w2,w0,w1],[10,3,1,2,7,9,6,5,8,26,0]),([w59,w3,w2,w0,w1],[2,7,6,9,4,30,1,0]),([w30,w3,w13,w1],[6,2,4,8,5,1,31,23,27,0]),([w127,w3,w0,w13,w1],[1,3,4,8,7,5,12,33,24,0])]
noncomputable def s9_G4x1:=[([w3,w2,w0,w157,w1],[6,1,4,2,9,20,16,24,26,25,0]),([w59,w2,w0,w1],[11,19,15,4,2,9,29,26,30,0]),([w3,w0,w86,w13,w1],[3,1,5,8,7,2,4,17,31,23,27,24,0]),([w3,w13,w1,w27],[3,6,2,1,5,12,23,28,27,0]),([w30,w3,w2,w1,w27],[6,2,9,1,14,7,30,23,24]),([w91,w30,w2,w0,w1],[10,1,4,6,7,3,2,14,23,25,24,0]),([w3,w2,w0,w1,w159],[1,10,3,7,9,6,2,4,0]),([w134,w2,w0,w1,w27],[11,19,2,9,13,1,14,5,8,23,26,0])]
noncomputable def s9_G4x2:=[([w77,w3,w0,w13,w1],[3,1,5,8,4,9,2,23,27,24,0]),([w220,w3,w2,w0,w1],[10,5,4,7,6,24,3,2,14,25]),([w3,w2,w0,w272,w1],[1,10,3,4,13,6,5,7,36]),([w59,w2,w0,w1,w27],[11,2,9,13,14,15,4,23,24,25,0]),([w98,w3,w0,w13,w1],[4,5,18,3,6,1,11,7,12,8,23,27,25,0]),([w177,w3,w0,w13,w1],[4,8,1,5,3,6,22,7,12,37,38]),([w3,w0,w13,w1,w298],[3,1,4,9,5,12,17,2,8,32,31,0])]
noncomputable def s9_D4:=(BN (BN (BL s9_G4x0) (BL s9_G4x1)) (BL s9_G4x2))
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x1 : K true s9_T s9_t 3 s9_D3 s9_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x2 : K true s9_T s9_t 3 s9_D3 s9_G4x2 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LN (LN (LL s9_B s9_W s9_I3 s9_C4x0) (LL s9_B s9_W s9_I3 s9_C4x1)) (LL s9_B s9_W s9_I3 s9_C4x2))
noncomputable def s9_G5x0:=[([w3,w2,w0,w1,w27],[1,6,2,9,13,3,23,33,30,24,25,0]),([w3,w0,w13,w1],[1,3,4,8,23,6,2,5,31,12,27,0]),([w55,w3,w2,w0,w1],[2,9,6,5,1,4,25,13,24,34,3,15,29,0]),([w91,w3,w2,w0,w1],[6,7,5,10,4,3,13,25,35,9,24,2,23,0]),([w30,w3,w2,w0,w1],[6,4,8,2,7,1,23,39,25,14,24,0]),([w33,w3,w2,w0,w1],[3,2,1,6,5,13,7,24,32,23,9,40,0])]
noncomputable def s9_D5:=(BL s9_G5x0)
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
noncomputable def s9_G6x0:=[([w3,w2,w0,w1],[1,6,7,4,27,3,9,2,25,13,23,5,0])]
noncomputable def s9_D6:=(BL s9_G6x0)
theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LL s9_B s9_W s9_I5 s9_C6x0)
theorem s9_L : LowN true s9_R s9_T 7 := lowSearchT s9_B s9_I6 5 (rfl)
def s10_T : Nat := 0x3ea03ea03ea03ea03ea03ea03ea03ea
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s1_B s1_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D4 : BTree StP := BL []
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := levelEmpty
noncomputable def s10_G5x0:=[([w3,w2,w0,w1],[1])]
noncomputable def s10_D5:=(BL s10_G5x0)
theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 5 (rfl)
def s11_T : Nat := 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,10,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RL (2,1)) (RL (2,0))) (RL (5,6))) (RN (RL (3,6)) (RL (5,1)))) (RN (RN (RN (RL (4,1)) (RL (7,6))) (RL (2,6))) (RN (RL (3,1)) (RL (4,6))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D0 : BTree StP := BL []
theorem s11_I0 : LevelNT true s11_T 0 s11_D0 := levelEmpty
noncomputable def s11_G1x0:=[([w64,w2],[1,3,2]),([w71,w0],[1,3,2])]
noncomputable def s11_D1:=(BL s11_G1x0)
theorem s11_C1x0 : K true s11_T s11_t 0 s11_D0 s11_G1x0 = true := rfl
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := (LL s11_B s11_W s11_I0 s11_C1x0)
noncomputable def s11_G2x0:=[([w22,w2,w0],[1,5,7,3,2,0]),([w17,w2,w0],[1,8,2]),([w11,w2,w0],[2,4,3,5,1,0]),([w7,w2,w0],[2,6,1])]
noncomputable def s11_D2:=(BL s11_G2x0)
set_option maxHeartbeats 0 in theorem s11_C2x0 : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_C2x0)
noncomputable def s11_G3x0:=[([w3,w2,w0],[9,10,6,7,4,8,0])]
noncomputable def s11_D3:=(BL s11_G3x0)
theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 63 (rfl)
def s12_T : Nat := 0xacacacacacacacacacacacacacacacac
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,6,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D1 : BTree StP := BL []
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := levelEmpty
noncomputable def s12_G2x0:=[([w3,w2,w0],[2,4,5,1,3,6])]
noncomputable def s12_D2:=(BL s12_G2x0)
theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
theorem s12_L : LowN true s12_R s12_T 3 := lowSearchT s12_B s12_I2 63 (rfl)
def s13_T : Nat := 0xfb8cc000fb8cc000fb8cc000fb8cc
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,2,10),(4,0,16)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x55555555555555555555555555555555,7,[2,1,4,3]),(0x22222222222222222222222222222222,5,[2,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0xf0f00000f0f00000f0f00000f0f0,4,[0,1,3]),(0x11111111111111111111111111111111,5,[2,3,4]),(0x50505050505050505050505050505050,4,[1,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,3,[1,4,2]),(0x5555000055550000555500005555,4,[2,1,3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3,[1,4,3]),(0x550055005500550055005500550055,3,[1,4,2]),(0xff000000ff000000ff000000ff00,3,[0,2,1])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s9_B s9_L rfl,mkSlice (w:=1) s13_B s1_B s1_L rfl,mkSlice (w:=1) s13_B s10_B s10_L rfl,mkSlice (w:=4) s13_B s11_B s11_L rfl,mkSlice (w:=0) s13_B s1_B s1_L rfl,mkSlice (w:=4) s13_B s7_B s7_L rfl,mkSlice (w:=1) s13_B s5_B s5_L rfl,mkSlice (w:=0) s13_B s8_B s8_L rfl,mkSlice (w:=1) s13_B s5_B s5_L rfl,mkSlice (w:=0) s13_B s5_B s5_L rfl,mkSlice (w:=8) s13_B s12_B s12_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (2,[(1,1,2)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(1,0,1),(2,0,3)])))) (RN (RN (RL (1,[(1,0,2)])) (RL (0,[(0,0,3),(0,0,2)]))) (RL (3,[(0,0,1)])))) (RN (RN (RN (RL (5,[])) (RL (1,[(1,0,2),(2,3,1)]))) (RN (RL (2,[(1,2,3),(2,4,1)])) (RL (0,[(2,0,1),(3,0,2)])))) (RN (RN (RL (1,[(3,0,1)])) (RL (0,[(1,2,3),(1,1,2),(3,0,3)]))) (RL (0,[(1,2,3),(2,4,1)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(1,0,3)]))) (RN (RL (0,[(2,0,3)])) (RL (0,[(3,1,3),(1,1,2),(2,5,3)])))) (RN (RN (RL (1,[(0,0,1)])) (RL (0,[(1,2,3),(3,4,0)]))) (RL (0,[(1,1,3),(0,4,0)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(1,2,3),(3,0,3)]))) (RL (0,[(3,1,3),(1,4,2),(0,0,5)]))) (RN (RN (RL (1,[(2,0,1),(1,3,2)])) (RL (4,[(0,1,2)]))) (RL (0,[(2,0,3),(1,4,1)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(1,1,2),(1,3,4),(0,0,5)]))) (RN (RL (1,[(0,1,2),(3,3,0)])) (RL (1,[(3,0,1),(1,3,2)])))) (RN (RN (RL (1,[(1,1,2),(0,3,0)])) (RL (0,[(3,2,3),(3,4,0)]))) (RL (0,[(3,2,3)])))) (RN (RN (RN (RL (3,[(3,0,1)])) (RL (0,[(2,0,1),(1,4,2)]))) (RN (RL (0,[(1,1,2),(0,3,4),(2,0,5)])) (RL (0,[(3,1,3),(1,4,0)])))) (RN (RN (RL (1,[(0,1,2)])) (RL (0,[(1,1,3),(2,4,0)]))) (RL (0,[(3,1,3),(1,4,2),(3,0,5)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (1,[(1,0,2),(0,3,1)]))) (RN (RL (2,[(3,1,3),(1,4,0)])) (RL (0,[(2,0,1),(2,0,3)])))) (RN (RN (RL (1,[(1,0,1)])) (RL (0,[(0,0,2),(1,4,3),(0,0,5)]))) (RL (0,[(3,1,3),(3,4,0)])))) (RN (RN (RN (RL (1,[(2,0,1)])) (RL (0,[(0,0,3),(1,4,2)]))) (RL (0,[(1,1,2),(1,3,4)]))) (RN (RN (RL (0,[(1,1,2)])) (RL (0,[(1,1,2),(1,2,3),(0,3,4)]))) (RL (0,[(1,1,2),(2,0,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (5,[(1,0,2)]))) (RN (RL (1,[(3,0,2)])) (RL (0,[(2,0,1),(1,4,3)])))) (RN (RN (RL (1,[(3,1,2)])) (RL (0,[(0,0,3),(0,0,2),(1,5,3)]))) (RL (0,[(0,0,3)])))) (RN (RN (RN (RL (1,[(1,1,2)])) (RL (1,[(0,0,1),(1,0,1)]))) (RN (RL (0,[(3,1,3),(1,4,2),(1,1,2)])) (RL (0,[(1,1,2),(1,1,3),(2,5,2)])))) (RN (RN (RL (0,[(1,1,2),(1,2,3),(0,5,0)])) (RL (2,[(1,1,3),(2,4,2)]))) (RL (0,[(3,1,3),(1,4,2),(1,1,2),(0,0,5)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (1,[(0,0,2),(3,3,1)]))) (RN (RL (0,[(1,2,3)])) (RL (0,[(2,0,1),(1,0,3)])))) (RN (RN (RL (1,[(0,0,2)])) (RL (0,[(2,0,3),(2,0,2)]))) (RL (0,[(1,1,2),(3,3,4)])))) (RN (RN (RN (RL (1,[(2,1,2)])) (RL (0,[(0,0,3),(1,4,1)]))) (RL (0,[(2,0,1),(1,4,2),(1,1,2)]))) (RN (RN (RL (0,[(1,1,2),(0,4,3)])) (RL (1,[(0,1,2),(1,3,0)]))) (RL (0,[(1,1,2),(0,0,3)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (1,[(2,1,2),(3,1,2)]))) (RN (RL (1,[(0,0,2),(1,3,1)])) (RL (0,[(2,0,1),(2,4,2)])))) (RN (RN (RL (0,[(1,1,2),(2,3,4)])) (RL (0,[(2,0,3),(1,4,2)]))) (RL (2,[(3,1,3)])))) (RN (RN (RN (RL (0,[])) (RL (2,[(3,2,3)]))) (RL (1,[(2,0,1),(3,3,2)]))) (RN (RN (RL (1,[(1,1,2),(2,3,0)])) (RL (0,[(2,1,2),(0,0,3)]))) (RL (0,[(1,2,3),(2,4,0)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(2,0,1),(0,0,2),(1,5,3)]))) (RN (RL (2,[(1,1,3)])) (RL (0,[(2,0,1),(0,0,2)])))) (RN (RN (RL (0,[(1,2,3),(0,4,0)])) (RL (0,[(2,0,2)]))) (RL (0,[(3,1,3),(1,4,2)])))) (RN (RN (RN (RL (3,[(3,0,2)])) (RL (2,[(2,1,2)]))) (RL (0,[(1,1,2),(0,0,4)]))) (RN (RN (RL (0,[(1,1,2),(1,2,3)])) (RL (0,[(1,1,2),(1,2,3),(0,5,0),(0,3,4)]))) (RL (0,[(1,1,2),(2,0,4)]))))))))
def s13_t : Tabs := (107,64,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RN (RL (11,10)) (RL (7,14))) (RN (RL (3,10)) (RL (2,26)))) (RN (RN (RL (2,1)) (RL (2,8))) (RN (RL (6,14)) (RL (3,27))))) (RN (RN (RN (RL (12,9)) (RL (11,1))) (RN (RL (18,20)) (RL (12,1)))) (RN (RN (RL (13,5)) (RL (17,1))) (RN (RL (13,28)) (RL (12,10)))))) (RN (RN (RN (RN (RL (6,22)) (RL (13,9))) (RN (RL (17,24)) (RL (16,4)))) (RN (RN (RL (15,14)) (RL (16,8))) (RN (RL (19,25)) (RL (15,28))))) (RN (RN (RN (RL (12,28)) (RL (13,1))) (RN (RL (7,22)) (RL (15,20)))) (RN (RN (RL (12,8)) (RL (2,22))) (RN (RL (13,14)) (RL (17,26))))))) (RN (RN (RN (RN (RN (RL (11,27)) (RL (16,20))) (RN (RL (16,1)) (RL (12,4)))) (RN (RN (RL (2,10)) (RL (7,1))) (RN (RL (6,5)) (RL (15,10))))) (RN (RN (RN (RL (3,1)) (RL (16,9))) (RN (RL (16,0)) (RL (15,31)))) (RN (RN (RL (7,5)) (RL (13,29))) (RN (RL (19,22)) (RL (12,24)))))) (RN (RN (RN (RN (RL (11,9)) (RL (19,26))) (RN (RL (17,25)) (RL (3,22)))) (RN (RN (RL (12,5)) (RL (15,29))) (RN (RL (6,10)) (RL (16,28))))) (RN (RN (RN (RL (18,22)) (RL (3,8))) (RN (RL (12,14)) (RL (3,4)))) (RN (RN (RL (17,20)) (RL (16,5))) (RN (RL (19,27)) (RL (11,14)))))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w68,w0,w1,w18],[1,16,19,18,28,11,70,68,67]),([w2,w152,w56,w4],[9,30,1,5,19,3,18,11]),([w2,w20,w56,w18],[6,30,5,36,19,55,9,1,75]),([w68,w39,w7,w1],[1,19,28,2,9,6,30,16]),([w2,w20,w56,w4],[9,30,19,5,18,66,55])]
noncomputable def s13_G3x1:=[([w102,w2,w20,w18],[6,5,30,36,19,18,1,29]),([w35,w1,w25,w5],[16,1,4,23,65,18,67]),([w35,w1,w122,w5],[16,5,12,1,17,4,18,67]),([w1,w120,w122,w5],[16,5,12,23,40,18,66,67]),([w96,w65,w0,w4],[1,16,5,12,2,23,18,67]),([w35,w65,w1,w4],[16,5,1,2,12,18,23,67]),([w96,w0,w25,w5],[16,19,11,4,1,26,18,65]),([w227,w1,w4,w5],[17,16,5,12,2,23,18]),([w171,w35,w1,w5],[1,5,16,12,4,17,9,67])]
noncomputable def s13_D3:=(BN (BL s13_G3x0) (BL s13_G3x1))
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C3x1 : K true s13_T s13_t 2 s13_D2 s13_G3x1 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LN (LL s13_B s13_W s13_I2 s13_C3x0) (LL s13_B s13_W s13_I2 s13_C3x1))
noncomputable def s13_G4x0:=[([w23,w48,w0,w1,w4],[5,2,4,23,1,17,11,12,16,33,67,70]),([w23,w2,w151,w1,w4],[9,5,30,2,18,4,19]),([w23,w2,w20,w1,w4],[9,5,30,2,18,4,19]),([w46,w83,w2,w1,w4],[9,5,33,2,4,23,12,29,66,67,68]),([w90,w3,w0,w15,w5],[2,1,13,15,27,25,21,12,5,18,40,65]),([w68,w3,w0,w1,w5],[2,1,27,45,24,25,11,72]),([w2,w0,w1,w291,w4],[26,23,5,12,19,4,68,108,66]),([w242,w0,w1,w4,w5],[1,16,5,2,3,9,4,29,70,66]),([w3,w2,w255,w29,w4],[1,7,6,4,2,13,34,9,68,69])]
noncomputable def s13_G4x1:=[([w240,w2,w0,w1,w4],[1,9,17,2,5,23,4,26,29,33,66,77]),([w217,w48,w0,w1,w4],[2,5,30,12,27,29,77]),([w3,w2,w62,w15,w4],[1,6,2,3,28,9,17,21,14,22,67,68,65,71]),([w46,w2,w1,w18,w16],[6,1,4,19,9,38,12,23,67,69,66,68,105]),([w243,w2,w0,w1,w4],[1,5,26,17,2,4,23,11,29,33,70]),([w124,w3,w0,w1,w5],[2,1,27,14,25,15,72,5,26,21,65]),([w3,w2,w20,w15,w4],[1,6,2,13,22,9,17,21,71,68,66,65]),([w238,w48,w0,w1,w4],[2,5,4,23,1,17,12,16,33,73,70,67])]
noncomputable def s13_G4x2:=[([w34,w37,w224,w0,w4],[21,5,11,27,2,3,41,4,29,1,71]),([w137,w2,w0,w29,w4],[2,26,4,18,5,1,17,33,29,66,77]),([w65,w44,w0,w1,w4],[9,2,12,23,27,31,66,18,16,0]),([w0,w1,w4,w88,w5],[17,5,16,1,19,4,11,23,29,67]),([w210,w0,w1,w4,w5],[1,5,33,23,2,26,4,28,46,70]),([w133,w0,w1,w4,w5],[1,19,5,33,26,4,23,2,18,70]),([w83,w0,w1,w4,w5],[1,17,5,16,2,23,4,29,70,66,67]),([w104,w3,w1,w38,w5],[1,28,6,27,35,21,3,2,23,9,37,66])]
noncomputable def s13_G4x3:=[([w129,w2,w1,w4,w88],[9,17,19,4,2,29,1,23]),([w3,w2,w26,w29,w4],[1,7,20,28,2,22,31,68,69]),([w92,w2,w1,w25],[26,30,35,18,1,24,68,65,67]),([w2,w20,w1,w18],[30,5,6,19,18,1,4,68,36,90,0]),([w69,w2,w0,w25],[26,30,35,18,1,24,68,67,65]),([w221,w0,w40,w1,w4],[2,30,5,18,12,31,63,68,69,65]),([w0,w1,w75,w25],[16,26,1,35,18,65,30,67,68,66,70]),([w3,w2,w1,w297,w4],[1,22,2,6,4,68,9,12,76]),([w3,w2,w61,w29,w4],[1,7,6,4,2,13,9,68,71,69])]
noncomputable def s13_G4x4:=[([w102,w2,w0,w18,w16],[6,16,12,5,19,1,67,30,29,4,69,0]),([w150,w0,w1,w25,w5],[19,7,13,68,16,58,1,35,69,153,66]),([w37,w23,w0,w4,w5],[5,16,1,2,23,12,19,29,67]),([w215,w60,w0,w1,w4],[2,5,16,12,32,29,77]),([w37,w3,w0,w38,w5],[1,3,21,2,37,7,27,25,5,67]),([w126,w3,w0,w4,w5],[10,1,21,15,3,2,41,5,40,43,70,66,65]),([w68,w7,w0,w1,w4],[1,19,16,10,18,2,11,28,68,71,70,0]),([w68,w39,w3,w2,w1],[1,24,20,28,8,2,18,21,69,68,0]),([w44,w0,w1,w25,w5],[19,1,13,11,16,26,56,15,18,68,65,0]),([w37,w112,w0,w4,w5],[5,16,2,23,12,27,46,65,67])]
noncomputable def s13_G4x5:=[([w123,w0,w1,w25,w5],[26,13,19,16,1,35,68,5,18,66]),([w35,w229,w1,w4,w5],[12,16,5,1,2,4,17,9,23,22,72,67,0]),([w23,w0,w15,w4,w5],[1,5,12,2,23,16,33,17,4,18]),([w23,w2,w0,w29,w4],[5,2,18,26,1,17,11,12,9,29,69,70,67]),([w41,w0,w1,w25,w5],[19,13,1,16,15,81,42,18,68,66])]
noncomputable def s13_G4x6:=[([w7,w62,w1,w4,w5],[19,5,16,11,3,2,1,17,9,6,4,18]),([w36,w0,w1,w4,w89],[27,25,1,3,2,14,4,11,45,71]),([w3,w62,w15,w4,w5],[1,21,27,2,3,6,5,17,9,28,14,22,65]),([w2,w20,w1,w18,w16],[6,1,30,5,4,9,3,38,19,28,18,68]),([w7,w20,w1,w4,w5],[19,16,5,11,28,1,2,9,6,4,18,90]),([w3,w85,w1,w38,w5],[1,27,6,7,28,21,5,2,122,65,66]),([w3,w85,w1,w4,w5],[1,27,21,2,6,28,69,4,7,122,70]),([w97,w36,w0,w1,w4],[14,1,12,3,2,4,11,17,28,5,72]),([w3,w20,w15,w4,w5],[1,21,13,27,2,17,6,22,160,66,65])]
noncomputable def s13_G4x7:=[([w101,w0,w1,w4,w5],[5,16,17,4,19,1,12,2,18,67]),([w2,w0,w1,w18,w76],[30,4,1,3,11,67,16,9,28,68,69,70]),([w2,w0,w56,w18,w16],[6,30,12,5,19,55,9,4,1,10,75,67,0]),([w7,w0,w1,w4,w89],[19,16,1,3,2,4,11,17,9,28,5,18,67]),([w195,w0,w1,w4,w5],[1,16,5,19,3,2,31,18,69,67]),([w6,w0,w1,w25,w5],[1,7,19,80,68,15,67]),([w34,w0,w1,w25,w5],[16,1,15,23,13,65,18,67,70,69]),([w3,w0,w1,w162,w5],[1,27,2,14,25,4,11,69,71]),([w3,w0,w15,w38,w5],[1,3,2,6,27,25,11,14,13,71,65]),([w36,w62,w1,w4,w5],[27,5,21,11,3,2,17,9,6,4,46]),([w3,w0,w15,w4,w89],[1,27,25,2,3,14,11,4,22,65,71]),([w36,w20,w1,w4,w5],[27,21,5,28,11,2,6,4,46,90])]
noncomputable def s13_G4x8:=[([w97,w7,w0,w1,w4],[16,4,11,5,12,3,1,2,17,67,70]),([w3,w44,w1,w57,w5],[1,13,25,3,11,66,5,9,68]),([w112,w0,w15,w4,w5],[1,5,12,2,23,16,33,17,4,18]),([w206,w0,w1,w4,w5],[1,16,15,12,2,4,23,9,18,81,69])]
noncomputable def s13_G4x9:=[([w83,w2,w20,w1,w4],[9,1,2,8,5,4,17,19,18,29]),([w2,w0,w1,w29,w18],[14,5,18,4,1,75,68]),([w2,w0,w56,w4,w164],[6,30,1,5,19,4,3,38,11,12,17,67,0]),([w2,w0,w1,w4,w300],[26,5,16,4,19,23,33,68,93,67,66]),([w2,w152,w1,w4,w18],[30,5,6,10,3,1,83,0]),([w2,w0,w282,w1,w4],[9,1,17,2,5,18,4,26,33,29,67]),([w2,w20,w1,w4,w18],[30,5,6,28,19,1,83,90,0]),([w137,w2,w0,w1,w4],[1,26,17,2,4,23,5,18,33,67]),([w199,w2,w0,w1,w4],[1,6,2,16,5,23,26,4,29,77]),([w34,w37,w11,w0,w4],[16,5,11,32,2,3,41,4,29,1,67])]
noncomputable def s13_G4x10:=[([w23,w60,w0,w1,w4],[4,5,16,2,23,70,12]),([w23,w0,w40,w1,w4],[5,2,18,9,4,1,11,12,17,33,23,70]),([w231,w0,w40,w1,w4],[2,5,18,4,33,68,23,67,66,70]),([w41,w65,w0,w1,w4],[27,12,2,16,26,5,29,18,23,68,66]),([w126,w3,w2,w0,w4],[3,41,2,1,15,40,5,21,43,70,73,65,68])]
noncomputable def s13_G4x11:=[([w34,w65,w0,w1,w4],[16,5,2,23,4,12,29,67,18,65]),([w3,w2,w116,w29,w4],[1,7,28,24,22,2,68,21,69,66,70]),([w2,w0,w29,w18],[14,36,12,18,4,1,75,68,69]),([w0,w40,w1,w25],[30,35,19,9,18,1,36,68,65,70,69]),([w65,w0,w15,w1,w4],[9,2,11,23,5,16,18,31,27,0]),([w3,w0,w40,w1,w38],[1,6,25,3,11,14,65,38,68,28,71]),([w0,w26,w1,w4,w18],[6,19,16,3,11,10,28,68,9,70,67,0]),([w175,w2,w1,w4,w18],[30,5,4,19,12,3,99,1,67])]
noncomputable def s13_G4x12:=[([w8,w3,w1,w57,w5],[1,3,6,21,27,16,65,42,17,5,9,4,66]),([w35,w36,w1,w4,w5],[21,5,12,1,3,2,17,4,45,71,67]),([w2,w151,w1,w4,w88],[9,17,19,30,5,4,2,29,11,18]),([w0,w15,w1,w25,w5],[16,1,23,9,65,26,19,18,80,0]),([w0,w15,w1,w122,w5],[5,16,23,12,19,4,65,40,18,67,0]),([w129,w23,w2,w1,w4],[5,4,2,9,23,67,12,29]),([w46,w23,w2,w1,w4],[5,4,2,9,23,67,12,29]),([w35,w12,w1,w4,w5],[15,16,1,2,4,23,17,18,67,0]),([w108,w1,w120,w4,w5],[2,16,5,12,33,31,23,40,18,66,67,0]),([w35,w108,w1,w4,w5],[16,5,2,12,17,1,23,4,18,130,67,0]),([w35,w1,w4,w53,w5],[16,19,1,4,23,2,17,3,18,65,71,69])]
noncomputable def s13_G4x13:=[([w39,w7,w26,w1,w4],[19,28,1,8,16,3,9,68,69,0]),([w7,w2,w1,w117,w4],[3,29,8,1,6,4,9,17,11,69,68,70]),([w192,w3,w2,w1,w4],[8,1,3,6,7,4,69,9,68,17]),([w3,w2,w1,w290,w4],[1,3,6,8,7,4,9,68,17,69]),([w8,w2,w0,w56,w4],[9,23,18,26,19,66,33,67]),([w96,w12,w0,w4,w5],[16,15,1,2,4,23,18,67,70,69,0]),([w2,w0,w56,w4,w16],[9,16,19,38,4,26,55,66,5,12,17,67,0]),([w35,w7,w1,w4,w5],[16,12,5,1,3,2,21,17,9,4,18,67]),([w35,w3,w1,w4,w5],[21,1,13,2,3,4,17,22,65,71,70])]
noncomputable def s13_D4:=(BN (BN (BN (BN (BL s13_G4x0) (BL s13_G4x1)) (BL s13_G4x2)) (BN (BL s13_G4x3) (BL s13_G4x4))) (BN (BN (BN (BN (BL s13_G4x5) (BL s13_G4x6)) (BN (BL s13_G4x7) (BL s13_G4x8))) (BL s13_G4x9)) (BN (BN (BL s13_G4x10) (BL s13_G4x11)) (BN (BL s13_G4x12) (BL s13_G4x13)))))
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x1 : K true s13_T s13_t 3 s13_D3 s13_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x2 : K true s13_T s13_t 3 s13_D3 s13_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x3 : K true s13_T s13_t 3 s13_D3 s13_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x4 : K true s13_T s13_t 3 s13_D3 s13_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x5 : K true s13_T s13_t 3 s13_D3 s13_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x6 : K true s13_T s13_t 3 s13_D3 s13_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x7 : K true s13_T s13_t 3 s13_D3 s13_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x8 : K true s13_T s13_t 3 s13_D3 s13_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x9 : K true s13_T s13_t 3 s13_D3 s13_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x10 : K true s13_T s13_t 3 s13_D3 s13_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x11 : K true s13_T s13_t 3 s13_D3 s13_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x12 : K true s13_T s13_t 3 s13_D3 s13_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x13 : K true s13_T s13_t 3 s13_D3 s13_G4x13 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LN (LN (LN (LN (LL s13_B s13_W s13_I3 s13_C4x0) (LL s13_B s13_W s13_I3 s13_C4x1)) (LL s13_B s13_W s13_I3 s13_C4x2)) (LN (LL s13_B s13_W s13_I3 s13_C4x3) (LL s13_B s13_W s13_I3 s13_C4x4))) (LN (LN (LN (LN (LL s13_B s13_W s13_I3 s13_C4x5) (LL s13_B s13_W s13_I3 s13_C4x6)) (LN (LL s13_B s13_W s13_I3 s13_C4x7) (LL s13_B s13_W s13_I3 s13_C4x8))) (LL s13_B s13_W s13_I3 s13_C4x9)) (LN (LN (LL s13_B s13_W s13_I3 s13_C4x10) (LL s13_B s13_W s13_I3 s13_C4x11)) (LN (LL s13_B s13_W s13_I3 s13_C4x12) (LL s13_B s13_W s13_I3 s13_C4x13)))))
noncomputable def s13_G5x0:=[([w51,w23,w2,w0,w1,w4],[26,4,11,33,1,17,2,18,5,23,12,16,52]),([w39,w23,w2,w0,w1,w4],[9,36,1,33,5,29,23,4,16,2,11,12,26,52,67,70,0]),([w8,w2,w0,w1,w4,w18],[14,3,1,4,5,19,68,12,53,10,79,67,66,0]),([w14,w3,w2,w85,w1,w4],[1,2,7,32,6,28,65,67,109,4,20,21,37,68]),([w14,w3,w2,w20,w1,w4],[1,7,2,32,6,28,67,65,20,9,21,68,72,90,66]),([w37,w3,w6,w0,w4,w5],[1,2,3,4,24,11,27,44,17,25,7,65,66,67]),([w12,w2,w20,w1,w4],[83,65,30,1,7,9,18,68,31,17,2,69]),([w3,w2,w61,w43,w1,w4],[1,6,22,34,2,4,68,9,12,21,3,69,67,0]),([w3,w114,w0,w1,w4,w5],[1,20,15,21,2,14,3,65,5,17,26,7,72,70,0]),([w3,w254,w48,w0,w1,w4],[1,2,8,3,6,13,5,12,65,10,14,7,73,98,71])]
noncomputable def s13_G5x1:=[([w12,w48,w0,w1,w4],[65,30,26,7,15,1,2,13,27,103,31,70,66,69,0]),([w90,w3,w0,w1,w5],[65,21,22,78,35,10,1,24,2,11,25,170,66,0]),([w101,w2,w0,w1,w4],[5,30,9,17,18,4,19,23,1,67,26,11,12,2,33,74,78,0]),([w32,w2,w0,w1,w25],[67,1,24,35,9,30,65,18,66,69]),([w92,w12,w2,w1,w4],[99,65,30,1,2,26,68,31,67,66,69,0]),([w14,w3,w48,w0,w1,w4],[8,7,1,15,3,32,65,13,2,5,17,67,69,103,72]),([w3,w2,w247,w0,w1,w4],[1,8,2,22,24,67,68,17,70,28,3,71]),([w183,w3,w2,w1,w4],[67,7,4,8,65,6,2,73,39,70]),([w200,w48,w0,w1,w4],[5,8,12,3,29,10,1,4,69,73,67,103,0])]
noncomputable def s13_G5x2:=[([w83,w2,w0,w1,w4,w16],[9,5,1,4,2,19,29,36,67,26,16,38,17,66,0]),([w12,w2,w0,w158,w4],[80,67,7,1,24,135,18,9,23,65]),([w51,w3,w2,w0,w1,w38],[6,25,1,14,10,11,66,68,9,38,37,49,65,69]),([w193,w3,w2,w0,w1,w4],[1,6,20,25,3,7,11,14,65,67,9,23,47,66,76])]
noncomputable def s13_G5x3:=[([w7,w48,w0,w1,w4],[5,8,12,3,29,19,1,14,4,69,103,17,2,66,0]),([w92,w7,w2,w1,w4],[67,8,5,3,4,10,18,12,69,14,1,2,66]),([w3,w2,w0,w1,w299],[93,25,65,1,2,6,11,68,9,21,69]),([w32,w3,w2,w0,w1,w57],[4,1,22,7,20,66,6,68,9,19,67,65]),([w37,w14,w3,w0,w4,w5],[1,21,15,50,2,3,37,27,25,12,5,7,70,65,67,165,0]),([w35,w3,w2,w1,w4],[99,8,3,10,2,1,4,71,13,20,68,66,107]),([w3,w2,w246,w0,w1,w4],[1,3,25,14,68,7,11,26,70,65,76]),([w185,w3,w48,w0,w1,w4],[8,7,1,15,3,27,13,2,5,17,65,71,69,103,67]),([w188,w3,w2,w0,w1,w4],[1,20,25,2,7,6,11,14,67,73,9,65])]
noncomputable def s13_G5x4:=[([w2,w0,w1,w4,w18,w16],[6,30,5,1,4,19,74,75,67,96,0]),([w202,w2,w0,w1,w4],[5,30,12,36,1,3,14,29,4,69,66,67,68]),([w3,w2,w62,w1,w4],[83,3,65,6,1,2,68,9,17,21,76,66]),([w7,w2,w20,w1,w4],[83,8,28,18,11,6,68,2,69,9,19,4,0]),([w51,w2,w0,w1,w25],[80,4,97,68,26,24,69]),([w2,w150,w0,w1,w4,w25],[24,13,9,7,19,68,16,58,35,69,141,66,0]),([w65,w0,w1,w4,w5],[5,16,12,27,1,2,23,31,70,66,69,0]),([w212,w2,w0,w1,w4],[65,98,19,13,9,24,23,15,52,66,68]),([w8,w10,w3,w1,w4,w5],[1,15,3,6,2,8,10,42,5,39,27,9,4,7,70,66,0]),([w3,w2,w85,w1,w4],[83,28,22,4,1,68,2,109,69,67,21,20,0])]
noncomputable def s13_G5x5:=[([w8,w7,w0,w1,w4,w5],[1,3,2,14,4,19,5,16,12,17,9,53,18,70,66,0]),([w10,w3,w2,w1,w118,w4],[1,7,3,20,6,4,5,65,60,2,9,19,66,92,69,67,72]),([w8,w3,w0,w15,w4,w5],[1,3,2,14,6,27,11,13,12,21,25,17,22,66,65,71]),([w35,w3,w0,w1,w4,w5],[10,1,13,3,2,14,11,68,21,22,72,70,71]),([w0,w1,w4,w25,w5],[80,19,16,35,70,13,65]),([w3,w0,w1,w4,w38,w5],[1,27,21,25,6,74,106,65,14,2,66,0]),([w7,w0,w1,w4,w5,w16],[5,1,16,19,4,2,75,36,67,29,3,96,69,70,0]),([w3,w0,w15,w4,w5,w16],[1,21,27,13,2,6,159,65,5,14,10,43,3,66,0])]
noncomputable def s13_G5x6:=[([w3,w2,w0,w1,w295,w4],[1,6,32,3,8,24,11,7,65,17,18,66,68]),([w36,w0,w1,w4,w5,w16],[5,21,1,27,4,2,19,75,67,46,3,96,70,84,0]),([w8,w3,w2,w285,w1,w4],[1,14,3,24,7,10,66,16,34,68,71]),([w3,w2,w0,w1,w160,w4],[1,14,13,2,3,10,15,108,26,42,73,65,67]),([w8,w36,w0,w1,w4,w5],[3,2,14,1,4,27,5,21,12,17,53,46,70,66,71,0])]
noncomputable def s13_G5x7:=[([w102,w2,w0,w1,w4,w18],[5,30,6,3,12,82,1,19,4,17,69,67,0]),([w7,w0,w1,w4,w5,w67],[5,19,16,1,3,2,11,17,31,40,4,12,29,78,75,0]),([w12,w2,w6,w27,w4],[138,7,24,18,9,65,1,17,2,39,67,66]),([w69,w12,w2,w0,w4],[134,65,2,26,1,16,68,31,69,67,66,0]),([w2,w20,w1,w4,w53],[83,65,30,6,2,1,19,68,18,9,17,7,69]),([w3,w0,w1,w4,w5,w89],[1,27,21,25,24,2,3,11,61,7,65,66,72,70,67,0]),([w3,w0,w15,w4,w5,w67],[1,21,27,25,15,13,5,2,3,41,40,12,43,65,67,0]),([w3,w2,w6,w29,w4],[68,24,7,28,20,1,65,15,2,5,146,66,0]),([w180,w69,w2,w0,w4],[134,65,2,26,1,16,68,31,69,67,66,0]),([w207,w0,w1,w75,w4],[67,3,5,8,12,18,10,14,69,1,2,68,66]),([w12,w0,w1,w75,w4],[67,2,65,16,1,30,26,157,23,66,68,0])]
noncomputable def s13_G5x8:=[([w7,w0,w26,w1,w4],[67,3,8,10,18,19,16,68,11,9,28,69,71,0]),([w46,w7,w2,w1,w4,w16],[1,6,4,2,19,29,9,36,38,12,3,66,67,69,68,105,0]),([w104,w3,w2,w1,w4,w38],[1,6,20,28,8,7,92,9,24,3,65,68,123,0]),([w97,w3,w0,w1,w4,w5],[1,13,15,21,10,2,11,3,31,7,72,65,67,0]),([w80,w3,w0,w1,w4,w5],[8,1,2,6,74,3,65,21,17,9,14,72,66]),([w68,w3,w2,w0,w1,w4],[1,20,24,8,10,22,70,2,11,18,21,28,76,67,65,0]),([w8,w3,w2,w99,w1,w4],[1,2,4,8,39,7,34,67,73,66,65]),([w109,w2,w20,w1,w4],[83,65,9,7,45,1,68,31,17,21,2,69,67]),([w7,w2,w1,w119,w4],[67,3,4,8,12,18,10,69,14,1,29,70,66]),([w37,w36,w0,w1,w4,w5],[5,21,3,2,12,10,65,31,4,37,46,70,72,67,0]),([w3,w2,w26,w1,w27,w4],[1,2,22,28,8,138,71,67,68])]
noncomputable def s13_G5x9:=[([w124,w3,w2,w0,w1,w4],[1,14,20,8,10,7,65,2,26,5,18,21,70,76,68,0]),([w37,w7,w0,w1,w4,w5],[5,16,11,3,2,12,19,1,31,4,37,29,70,69,67,0]),([w90,w3,w2,w0,w1,w54],[10,1,4,20,24,11,65,68,6,66,25,69]),([w36,w0,w1,w4,w5,w67],[5,21,27,25,1,3,2,31,40,4,12,46,84,75,78,0]),([w3,w2,w43,w26,w1,w4],[1,20,28,8,22,2,34,31,68,3,67,69,0])]
noncomputable def s13_G5x10:=[([w51,w2,w0,w1,w18],[75,36,18,12,6,68,4,1,69]),([w2,w0,w56,w1,w4],[67,5,4,30,1,23,18,12,91,26,17,38,66,94,0]),([w7,w2,w0,w1,w118,w4],[3,5,29,1,6,4,19,75,36,2,67,69,0]),([w2,w0,w87,w1,w25],[9,16,24,65,1,7,91,35,67,19,2,66,68,140,0]),([w12,w2,w1,w119,w4],[158,65,7,26,1,18,9,67,31,23,66,69]),([w10,w3,w0,w1,w57,w5],[1,10,13,66,81,110,68]),([w10,w3,w44,w1,w4,w5],[1,15,10,2,13,3,25,66,5,9,22,70,72,68,0]),([w3,w2,w256,w0,w1,w4],[1,6,13,2,7,8,20,4,9,11,12,14,70,76,66]),([w3,w0,w1,w4,w5,w163],[1,27,15,21,25,14,5,2,3,26,65,13,72,70,93,0])]
noncomputable def s13_G5x11:=[([w2,w270,w0,w1,w4,w18],[14,25,19,3,1,5,86,4,16,58,12,69,68,66]),([w2,w0,w1,w4,w18,w164],[6,30,5,4,3,1,10,74,12,67,75,0]),([w69,w7,w2,w0,w4],[67,4,5,8,2,1,10,3,18,69,14,68,70]),([w2,w0,w1,w293,w4],[67,5,8,4,3,10,18,12,69,14,38,66,68]),([w7,w0,w1,w75,w4],[67,3,5,8,12,18,10,14,69,1,2,68,66]),([w8,w3,w2,w26,w1,w4],[3,1,8,10,22,34,67,24,28,7,71,68,65]),([w3,w2,w0,w1,w296,w4],[1,32,34,2,22,8,67,24,17,7,28,71,70])]
noncomputable def s13_G5x12:=[([w46,w80,w3,w2,w1,w4],[15,1,8,25,20,7,2,5,9,6,73,105,65]),([w63,w3,w0,w1,w121],[93,65,3,21,10,66,9,68,72]),([w3,w66,w0,w1,w4,w5],[1,27,25,14,2,3,4,11,21,7,71]),([w36,w44,w0,w1,w4,w5],[12,1,3,2,25,5,66,9,21,14,10,56,45,68]),([w3,w271,w0,w1,w4,w5],[1,27,25,14,2,3,4,11,21,22,71]),([w63,w3,w20,w1,w4],[83,65,21,6,24,22,7,2,1,11,17,66]),([w34,w37,w3,w0,w4,w5],[1,21,15,27,2,3,12,50,17,5,37,65,67,132,0]),([w12,w44,w0,w1,w4,w5],[11,13,2,27,1,23,17,16,26,56,15,18,68,65,0]),([w7,w44,w0,w1,w4,w5],[12,1,3,2,25,5,66,9,16,14,19,56,18,68]),([w3,w62,w0,w1,w4,w5],[1,27,25,24,6,2,3,11,7,65]),([w130,w3,w2,w0,w29,w4],[7,1,2,32,6,25,11,14,68,9,65,66,69,70]),([w176,w3,w2,w0,w1],[67,15,2,65,6,8,69,66,38,70])]
noncomputable def s13_G5x13:=[([w12,w6,w0,w1,w4,w5],[1,2,24,44,16,23,67,66,17,65,13,18,68,0]),([w3,w61,w0,w1,w4,w5],[1,21,13,2,3,14,4,11,12,10,39,7,72,70,71,66]),([w3,w2,w20,w29,w4],[68,24,7,28,20,1,65,15,2,5,151,73,0]),([w46,w109,w2,w1,w4],[92,8,65,9,13,1,20,2,7,4,31,73]),([w23,w0,w1,w4,w5],[16,5,1,17,23,2,4,26,11,70,33,36,69,0]),([w3,w0,w1,w57,w5],[81,10,13,3,6,1,21,66,4,110,65,0]),([w36,w6,w0,w1,w4,w5],[11,3,14,2,1,4,27,44,17,5,12,28,21,46,71,0]),([w3,w267,w0,w1,w4,w5],[1,13,2,24,6,11,3,44,17,65,28,7,66]),([w35,w3,w2,w1,w4,w5],[8,1,13,10,2,3,99,6,65,107,0])]
noncomputable def s13_G5x14:=[([w41,w7,w0,w1,w4,w5],[19,12,1,16,3,2,113,5,17,42,18,81,68]),([w12,w2,w0,w29,w4],[100,65,7,26,68,1,31,2,69,67,66]),([w3,w2,w61,w0,w4,w16],[1,6,8,20,2,7,4,13,71,14,10,67,69,66,68]),([w14,w3,w0,w1,w38,w5],[1,21,7,15,2,3,74,67,106,69]),([w14,w3,w0,w15,w4,w5],[1,50,21,15,10,2,3,12,65,5,28,22,67,70,71,0]),([w32,w36,w0,w1,w4,w5],[21,5,27,4,3,65,69,2,19,23,67,45,70,84]),([w34,w36,w0,w1,w4,w5],[21,5,27,3,2,12,17,37,45,111,74,65,71,67]),([w3,w6,w44,w1,w4,w5],[1,27,15,2,3,11,6,21,17,9,44,61,4,22,65,66]),([w3,w62,w1,w4,w5],[65,21,6,24,10,1,27,11,2,3,83,25,66,131,0]),([w3,w2,w0,w1,w4,w163],[1,20,8,14,2,3,65,93,26,17,7,67,73]),([w3,w2,w62,w1,w4,w5],[1,20,8,10,2,83,65,131,68,73,0]),([w3,w0,w284,w40,w1,w4],[1,2,21,22,13,6,65,5,12,14,10,68,69,71,66])]
noncomputable def s13_G5x15:=[([w34,w12,w0,w1,w4,w5],[16,15,1,2,23,13,74,17,18,65,67,69,0]),([w3,w66,w2,w1,w4,w54],[11,25,6,3,1,7,14,10,9,68,4,0]),([w14,w3,w2,w0,w29,w4],[7,1,2,10,6,11,14,67,68,13,9,65,66,69]),([w96,w3,w0,w1,w4,w5],[21,1,15,2,3,4,71,10,5,33,22,72,70,0]),([w3,w20,w1,w4,w5],[65,21,6,24,28,1,27,11,2,15,90,44,7,66,83,0]),([w3,w2,w20,w1,w4,w5],[1,20,8,15,28,2,83,90,65,0])]
noncomputable def s13_G5x16:=[([w2,w0,w1,w18,w16],[6,5,29,30,3,19,4,1,74,75,38,67,68,96,0]),([w7,w6,w0,w1,w4,w5],[11,3,14,2,1,4,19,59,17,9,5,12,28,16,18,0]),([w32,w7,w0,w1,w4,w5],[16,5,1,4,19,3,69,2,36,23,67,18,70,84,66]),([w34,w7,w0,w1,w4,w5],[16,5,11,19,3,2,12,1,17,9,37,18,74,67,0]),([w0,w1,w25,w5],[16,35,19,13,1,23,70,80,65,68,96,67,0]),([w105,w3,w0,w1,w4,w5],[1,2,14,27,3,25,4,11,15,13,69,24,7,70,71,0]),([w3,w0,w1,w38,w5],[74,21,25,6,1,35,2,106,27,14,66,37,65,0]),([w41,w36,w0,w1,w4,w5],[10,12,3,2,21,113,5,1,42,45,81,68]),([w3,w266,w0,w1,w4,w5],[1,13,2,10,11,3,14,25,24,22,68,72,71,69,0]),([w168,w3,w0,w1,w4,w5],[1,27,25,14,2,3,4,11,15,13,24,22,72,70,71,0]),([w3,w6,w0,w15,w4,w5],[1,27,2,13,3,6,11,14,17,66,44,22,65,71,0]),([w41,w3,w44,w1,w4,w5],[1,10,13,2,3,11,25,5,15,66,9,22,68,0]),([w41,w225,w0,w1,w4,w5],[10,12,1,2,3,21,5,9,42,22,81,68,72,66]),([w32,w3,w0,w15,w4,w5],[21,1,13,27,3,6,65,12,2,5,23,14,22,69,71,66]),([w34,w3,w0,w15,w4,w5],[1,21,15,27,2,3,12,50,65,5,17,28,22,71,67,0]),([w34,w226,w0,w1,w4,w5],[21,5,27,2,3,12,17,65,37,22,74,71,72,67]),([w34,w3,w0,w1,w38,w5],[1,21,15,2,3,27,74,5,17,71,37,22,106,67,0]),([w3,w2,w0,w1,w4,w89],[1,20,8,2,24,3,10,11,21,7,6,28,73,22,65,77,0]),([w3,w2,w0,w15,w4,w67],[1,15,41,20,2,3,13,40,5,17,21,43,6,28,22,71,65,0])]
noncomputable def s13_G5x17:=[([w41,w12,w0,w1,w4,w5],[1,27,13,16,2,15,81,17,23,42,18,68,66,0])]
noncomputable def s13_G5x18:=[([w112,w0,w1,w4,w5],[16,5,1,17,23,2,4,26,70,33,19,66,72,0]),([w41,w3,w0,w1,w57,w5],[1,10,13,2,66,3,9,68,81,110,0]),([w35,w3,w15,w1,w4,w5],[1,21,2,3,13,5,65,107,10,4,41,22,67,66,0]),([w7,w2,w0,w29,w4],[75,10,2,68,18,1,14,4,29,69,70,0]),([w103,w12,w2,w0,w4],[137,65,26,2,32,1,9,12,69,31,7,66])]
noncomputable def s13_G5x19:=[([w23,w2,w43,w0,w1,w4],[9,1,17,5,2,18,4,11,12,26,16,23,33,48,67,70,0]),([w3,w2,w0,w275,w1,w4],[1,6,32,2,7,25,11,14,68,9,65,66,76,70]),([w3,w2,w249,w0,w1,w4],[1,6,32,3,15,8,7,11,14,9,17,23,4,65,70])]
noncomputable def s13_G5x20:=[([w23,w2,w0,w283,w1,w4],[4,2,18,26,5,33,17,9,67,1,12,23]),([w170,w2,w0,w1,w4,w18],[14,12,19,4,3,1,16,5,97,64,104,68]),([w241,w2,w0,w1,w4],[75,17,12,18,9,2,30,5,4,1,77,76]),([w198,w2,w0,w1,w4],[1,5,30,12,36,3,6,29,69,14,4,2,66,77]),([w2,w0,w280,w1,w4],[68,65,86,2,26,1,13,48,18,76]),([w37,w3,w2,w6,w0,w4],[3,1,4,2,24,11,7,73,25,68,67,66,65]),([w194,w23,w2,w0,w1,w4],[26,2,23,4,33,17,11,67,5,19,18]),([w8,w23,w2,w0,w1,w4],[26,2,23,4,5,67,19,18,129]),([w58,w2,w0,w1,w18],[16,6,5,12,10,1,3,69,30,14,4,74,67,66,68]),([w0,w15,w1,w4,w53,w5],[16,1,23,2,6,13,65,11,14,19,12,3,18,66,70,69,71,0]),([w10,w3,w2,w1,w29,w4],[1,7,6,22,4,68,136,5,34,2,65,66,0])]
noncomputable def s13_G5x21:=[([w58,w23,w2,w0,w1,w4],[9,5,16,2,4,67,74,12,26,29,0]),([w2,w6,w0,w1,w4,w18],[4,3,1,30,19,11,10,85,5,12,28,67,68,69,0]),([w32,w2,w0,w1,w4,w18],[4,5,30,1,67,69,3,19,74,78]),([w101,w2,w0,w1,w4,w18],[4,5,30,19,10,84,12,17,67,74,78]),([w103,w7,w2,w0,w1,w4],[3,16,29,1,14,4,5,12,9,17,154,66,0]),([w3,w0,w1,w160,w4,w5],[1,13,15,10,2,3,14,5,26,21,42,72,70,65,108,0]),([w8,w3,w2,w0,w15,w4],[14,2,3,6,71,67,25,73,68,22,65]),([w197,w23,w2,w0,w1,w4],[9,5,16,17,4,2,67,74,12,26,29,0]),([w2,w43,w0,w1,w25],[26,13,68,24,1,7,15,86,35,69,16,23,65,116,0]),([w3,w2,w43,w0,w1,w38],[1,6,25,7,11,14,65,9,38,68,8,3,28,49,67,66,69,0]),([w133,w2,w0,w1,w4],[68,23,26,33,19,1,8,5,18,4,2,79,0]),([w83,w2,w0,w1,w4],[74,8,5,17,23,9,1,2,4,33,19,26,66,67,0])]
noncomputable def s13_G5x22:=[([w80,w3,w2,w20,w1,w4],[1,28,7,2,20,8,15,9,6,5,68,90,65]),([w3,w2,w0,w286,w1,w4],[1,3,25,22,14,68,11,26,2,65,70,76,67]),([w2,w0,w56,w1,w4,w18],[6,30,5,3,12,91,4,75,19,1,94,67,0]),([w14,w3,w60,w0,w1,w4],[21,7,15,2,82,3,65,17,69,72]),([w14,w3,w0,w40,w1,w4],[2,1,6,32,3,25,11,68,72,66,13,65,69,0]),([w179,w3,w0,w40,w1,w4],[2,1,32,6,3,25,11,14,68,66,13,22,65,69,71,0]),([w3,w2,w250,w0,w1,w4],[1,32,2,8,7,14,65,26,5,17,3,21,67,73]),([w14,w3,w140,w0,w1,w5],[1,21,15,32,2,65,59,13,5,17,22,74,71,69,72,67]),([w12,w0,w40,w1,w4],[68,65,30,15,13,32,1,2,18,31,69,0]),([w12,w60,w0,w1,w4],[65,16,26,7,15,1,2,32,13,82,31,68,66,69,0]),([w34,w37,w3,w2,w0,w4],[1,8,15,10,3,37,132,50,7,65,0]),([w3,w2,w20,w116,w1,w4],[1,7,20,28,2,11,24,22,68,25,90,70,0])]
noncomputable def s13_G5x23:=[([w7,w0,w40,w1,w4],[68,3,12,8,5,4,10,69,18,2,1,67,0]),([w7,w60,w0,w1,w4],[5,8,12,3,10,2,14,1,4,69,82,66,0]),([w204,w0,w40,w1,w4],[68,3,12,21,5,4,10,69,18,2,1,67,0]),([w3,w2,w0,w116,w1,w4],[1,3,20,25,22,24,68,11,70,76]),([w196,w60,w0,w1,w4],[5,21,12,3,10,2,14,1,4,69,82,66,0]),([w10,w3,w2,w29,w4],[100,7,1,13,4,22,68,66,6,136,2,65,0]),([w97,w3,w2,w0,w1,w4],[1,13,2,15,8,10,7,11,31,3,70,69,0]),([w190,w3,w2,w0,w1,w4],[1,20,25,2,7,6,11,14,24,68,69,9]),([w8,w132,w3,w2,w1,w4],[1,2,34,20,7,8,6,73,16,4,66,67,65]),([w130,w3,w2,w0,w1,w4],[1,32,2,7,6,25,11,14,68,73,9,65,70])]
noncomputable def s13_G5x24:=[([w104,w14,w3,w2,w1,w4],[8,1,3,92,28,65,24,6,123,66]),([w46,w14,w3,w2,w1,w4],[15,1,8,7,3,6,32,13,2,9,33,65,67,105,124]),([w12,w2,w0,w1,w4,w76],[26,1,7,24,68,67,65,17,44,66]),([w39,w3,w2,w61,w1,w4],[6,1,8,3,54,4,13,21,60,9,5,12,7,69,68,67,92])]
noncomputable def s13_G5x25:=[([w7,w0,w15,w1,w4,w5],[5,1,3,2,16,12,11,9,19,4,40,18,70,69,75,67,0]),([w7,w2,w0,w1,w4,w121],[5,19,10,1,14,16,4,3,9,68,66,93,0]),([w7,w2,w20,w1,w4,w16],[11,6,8,5,4,2,19,9,36,29,38,18,75,68,0]),([w123,w2,w0,w1,w4,w25],[26,13,19,4,7,1,16,35,24,5,68,104,0]),([w46,w12,w2,w1,w4],[92,65,30,1,23,9,13,4,20,2,31,12,7,66]),([w3,w2,w0,w1,w4,w301],[1,14,25,20,11,3,4,68,9,66,93,67]),([w3,w2,w85,w1,w4,w38],[1,6,20,28,7,83,9,71,21,4,2,65,109,66,0]),([w3,w0,w289,w1,w4,w5],[1,21,13,2,3,14,4,11,12,39,10,22,72,70,71,66,0]),([w3,w15,w1,w120,w4,w5],[1,35,21,2,3,13,12,28,24,41,22,71,130,67,0]),([w3,w2,w20,w1,w4,w76],[1,24,20,6,7,11,66,68,17,44])]
noncomputable def s13_G5x26:=[([w23,w2,w0,w1,w4,w88],[4,5,26,2,36,17,67,29,19,1,0]),([w23,w2,w0,w1,w4,w16],[5,26,4,2,67,29,19,140,0]),([w34,w0,w1,w4,w53,w5],[16,15,19,74,13,23,2,17,67,3,18,72,65,71]),([w3,w0,w15,w45,w4,w5],[1,15,13,2,3,10,8,5,12,28,21,20,22,71,65,70,67,0]),([w41,w8,w3,w1,w4,w5],[1,21,10,15,27,6,2,3,5,39,16,42,9,4,22,66,0])]
noncomputable def s13_G5x27:=[([w23,w2,w0,w1,w4,w54],[9,1,17,11,29,26,33,23,4,12,48,16,5,2]),([w2,w43,w0,w1,w18],[75,36,12,18,3,4,68,14,1,16,23,70,69,116,0]),([w2,w0,w277,w1,w4],[68,14,12,1,2,18,8,5,10,69,4,67,77]),([w46,w7,w2,w1,w4],[75,19,25,8,29,3,1,4,6,2,9,105,70,69,113,0]),([w3,w2,w0,w1,w4,w303],[1,24,25,6,3,11,68,7,65,66]),([w3,w2,w1,w117,w4],[65,8,6,24,3,1,20,28,11,7,73,23,70,0]),([w3,w2,w6,w1,w117,w4],[11,24,3,6,7,1,73,68])]
noncomputable def s13_G5x28:=[([w2,w0,w1,w4,w88],[9,5,19,33,30,1,29,4,2,11,67,26,74,0]),([w7,w2,w0,w1,w4,w76],[1,14,29,11,4,68,67,69,17,59,28,71,70,0]),([w7,w2,w0,w1,w29,w4],[2,5,1,14,4,18,68,75,29,69,0]),([w2,w6,w0,w1,w4,w25],[24,9,7,67,65,66,68,13,0]),([w3,w2,w0,w1,w4,w162],[1,14,7,68,71,4,69,17,24,28,67,0]),([w3,w2,w0,w1,w4,w302],[1,13,6,8,20,4,2,71,163,12,54,68,66]),([w35,w3,w1,w4,w5],[1,21,10,13,2,3,14,4,107,65,27,22,99,70,0]),([w3,w0,w26,w1,w4,w5],[1,20,8,25,24,2,3,67,11,7,72,65,70,68,0]),([w3,w2,w0,w15,w4,w16],[1,6,8,20,2,43,13,71,14,65,10,67,69,66,0]),([w208,w2,w0,w29,w4],[100,65,7,26,68,1,31,2,69,67,66])]
noncomputable def s13_G5x29:=[([w23,w2,w0,w1,w27,w4],[4,2,18,26,5,9,67,12,23,144]),([w12,w0,w15,w1,w4,w5],[16,1,2,23,9,65,11,12,26,27,18,70,69,80,0]),([w8,w3,w2,w1,w4,w57],[1,6,8,20,7,66,68,16,42,9,17,4,71,65,0]),([w108,w0,w15,w1,w4,w5],[5,2,16,23,1,11,27,4,40,12,18,72,67,0]),([w39,w7,w2,w6,w1,w4],[6,1,19,28,3,29,8,16,11,9,5,12,68,0]),([w8,w7,w2,w1,w4,w54],[1,6,3,29,14,5,4,8,16,12,9,17,68,67,66,0]),([w39,w105,w3,w2,w1,w4],[1,6,20,28,7,3,8,21,68,5,24,13,9,69,0]),([w3,w115,w0,w1,w4,w5],[1,27,25,24,6,2,3,11,7,65]),([w36,w0,w15,w1,w4,w5],[5,21,1,3,2,12,10,4,40,45,70,72,71,75,67,0]),([w39,w3,w2,w26,w1,w4],[20,28,1,24,35,8,3,34,23,7,68,67,69,0])]
noncomputable def s13_D5:=(BN (BN (BN (BN (BN (BL s13_G5x0) (BL s13_G5x1)) (BN (BN (BL s13_G5x2) (BL s13_G5x3)) (BL s13_G5x4))) (BN (BL s13_G5x5) (BL s13_G5x6))) (BN (BN (BN (BL s13_G5x7) (BL s13_G5x8)) (BN (BL s13_G5x9) (BN (BL s13_G5x10) (BL s13_G5x11)))) (BL s13_G5x12))) (BN (BN (BN (BN (BL s13_G5x13) (BN (BL s13_G5x14) (BL s13_G5x15))) (BN (BN (BL s13_G5x16) (BL s13_G5x17)) (BL s13_G5x18))) (BN (BN (BL s13_G5x19) (BL s13_G5x20)) (BL s13_G5x21))) (BN (BN (BL s13_G5x22) (BL s13_G5x23)) (BN (BN (BL s13_G5x24) (BN (BL s13_G5x25) (BL s13_G5x26))) (BN (BN (BL s13_G5x27) (BL s13_G5x28)) (BL s13_G5x29))))))
set_option maxHeartbeats 0 in theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x1 : K true s13_T s13_t 4 s13_D4 s13_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x2 : K true s13_T s13_t 4 s13_D4 s13_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x3 : K true s13_T s13_t 4 s13_D4 s13_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x4 : K true s13_T s13_t 4 s13_D4 s13_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x5 : K true s13_T s13_t 4 s13_D4 s13_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x6 : K true s13_T s13_t 4 s13_D4 s13_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x7 : K true s13_T s13_t 4 s13_D4 s13_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x8 : K true s13_T s13_t 4 s13_D4 s13_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x9 : K true s13_T s13_t 4 s13_D4 s13_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x10 : K true s13_T s13_t 4 s13_D4 s13_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x11 : K true s13_T s13_t 4 s13_D4 s13_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x12 : K true s13_T s13_t 4 s13_D4 s13_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x13 : K true s13_T s13_t 4 s13_D4 s13_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x14 : K true s13_T s13_t 4 s13_D4 s13_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x15 : K true s13_T s13_t 4 s13_D4 s13_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x16 : K true s13_T s13_t 4 s13_D4 s13_G5x16 = true := rfl
theorem s13_C5x17 : K true s13_T s13_t 4 s13_D4 s13_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x18 : K true s13_T s13_t 4 s13_D4 s13_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x19 : K true s13_T s13_t 4 s13_D4 s13_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x20 : K true s13_T s13_t 4 s13_D4 s13_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x21 : K true s13_T s13_t 4 s13_D4 s13_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x22 : K true s13_T s13_t 4 s13_D4 s13_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x23 : K true s13_T s13_t 4 s13_D4 s13_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x24 : K true s13_T s13_t 4 s13_D4 s13_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x25 : K true s13_T s13_t 4 s13_D4 s13_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x26 : K true s13_T s13_t 4 s13_D4 s13_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x27 : K true s13_T s13_t 4 s13_D4 s13_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x28 : K true s13_T s13_t 4 s13_D4 s13_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x29 : K true s13_T s13_t 4 s13_D4 s13_G5x29 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x0) (LL s13_B s13_W s13_I4 s13_C5x1)) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x2) (LL s13_B s13_W s13_I4 s13_C5x3)) (LL s13_B s13_W s13_I4 s13_C5x4))) (LN (LL s13_B s13_W s13_I4 s13_C5x5) (LL s13_B s13_W s13_I4 s13_C5x6))) (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x7) (LL s13_B s13_W s13_I4 s13_C5x8)) (LN (LL s13_B s13_W s13_I4 s13_C5x9) (LN (LL s13_B s13_W s13_I4 s13_C5x10) (LL s13_B s13_W s13_I4 s13_C5x11)))) (LL s13_B s13_W s13_I4 s13_C5x12))) (LN (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x13) (LN (LL s13_B s13_W s13_I4 s13_C5x14) (LL s13_B s13_W s13_I4 s13_C5x15))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x16) (LL s13_B s13_W s13_I4 s13_C5x17)) (LL s13_B s13_W s13_I4 s13_C5x18))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x19) (LL s13_B s13_W s13_I4 s13_C5x20)) (LL s13_B s13_W s13_I4 s13_C5x21))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x22) (LL s13_B s13_W s13_I4 s13_C5x23)) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x24) (LN (LL s13_B s13_W s13_I4 s13_C5x25) (LL s13_B s13_W s13_I4 s13_C5x26))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x27) (LL s13_B s13_W s13_I4 s13_C5x28)) (LL s13_B s13_W s13_I4 s13_C5x29))))))
noncomputable def s13_G6x0:=[([w51,w8,w3,w2,w1,w4],[65,68,14,22,1,8,2,66,10,16,34,9,20,73,150]),([w51,w14,w3,w2,w0,w1,w4],[1,14,25,32,2,8,6,11,22,66,68,3,13,9,37,47,65,69,0]),([w39,w14,w3,w2,w0,w1,w4],[1,32,6,25,15,7,3,65,8,2,13,9,5,23,14,47,67,72,69,116,66,0])]
noncomputable def s13_G6x1:=[([w10,w3,w2,w0,w1,w161,w4],[1,7,3,8,4,87,6,68,162,24,13,67]),([w3,w245,w2,w0,w1,w4],[67,65,2,8,15,69,22,6,20,66,77])]
noncomputable def s13_G6x2:=[([w7,w2,w6,w0,w1,w4],[67,29,4,11,16,19,85,1,68,3,10,9,14,5,12,28,69,0]),([w32,w7,w2,w0,w1,w4],[67,4,5,1,3,18,19,78,75,16,2,36,14,49,68,74,69,66,0]),([w33,w12,w2,w0,w1,w4],[80,4,2,67,1,7,89,31,12,39,65,68]),([w51,w12,w2,w0,w1,w4],[80,4,97,2,1,16,68,26,18,69,23,31,52,0]),([w39,w12,w2,w0,w1,w4],[65,98,20,13,26,1,7,9,16,31,23,52,68,66,69,104,0]),([w105,w3,w2,w0,w1,w4],[67,7,1,4,2,8,20,85,10,68,24,15,13,28,69,71,0]),([w3,w2,w115,w0,w1,w45,w4],[1,2,4,32,7,25,24,11,22,27,6,65,34,20,117,68,66]),([w34,w3,w2,w0,w1,w4],[67,15,1,2,8,20,6,25,22,14,84,3,13,7,78,65,66,68,74]),([w37,w3,w2,w0,w1,w4,w5],[8,1,15,13,2,3,82,65,118,10,69,67,0]),([w172,w3,w2,w0,w1,w4],[67,24,66,1,2,10,22,20,3,68,7,70,76,65,71,0]),([w3,w2,w268,w0,w1,w4],[67,65,7,8,73,15,3,20,77]),([w32,w3,w2,w0,w1,w16],[65,6,71,14,22,3,67,15,8,7,2,69,19,20]),([w169,w32,w2,w0,w1,w4],[67,65,16,1,26,9,23,18,69,31,78,2,19,49,66,0]),([w3,w2,w248,w0,w1,w4],[65,78,8,10,3,1,4,24,34,2,11,25,73,67,68])]
noncomputable def s13_G6x3:=[([w33,w7,w2,w0,w1,w4],[75,89,3,2,1,4,67,5,33,53,68,71]),([w51,w7,w2,w0,w1,w4],[75,10,68,1,12,2,18,14,4,69,29,16,47,0]),([w39,w7,w2,w0,w1,w4],[75,19,98,3,1,6,4,5,16,17,47,29,69,67,68,0]),([w32,w12,w2,w0,w1,w4],[65,16,26,78,1,23,9,20,67,69,2,31,18,57,66,0]),([w3,w2,w61,w0,w1,w4],[71,4,2,89,8,13,3,1,12,66,14,39,68,76,0]),([w167,w3,w2,w0,w1,w4],[65,68,14,7,1,10,66,20,2,3,9,70,88,149,0]),([w69,w3,w2,w0,w1,w4],[67,65,2,8,15,69,22,6,66,77,0]),([w41,w3,w2,w0,w1,w4],[68,13,3,1,66,4,6,97,2,164,15,7,65,67]),([w3,w2,w99,w0,w1,w4],[89,3,10,66,1,2,4,7,73,67,0]),([w3,w48,w0,w1,w4],[69,66,4,2,13,10,7,1,15,8,3,67,65,0]),([w3,w2,w48,w0,w1,w4],[98,10,8,2,1,13,69,3,65,73,67,0]),([w92,w3,w2,w1,w4],[69,66,6,2,10,13,22,8,1,65,67,70,0])]
noncomputable def s13_G6x4:=[([w23,w2,w0,w1,w4],[70,2,23,16,5,9,1,17,67,4,11,26,33,36,0]),([w12,w2,w6,w0,w1,w4],[67,7,24,2,1,16,20,85,68,17,65,13,66,80,0]),([w181,w3,w2,w0,w1,w45,w4],[2,1,22,34,4,25,32,24,11,65,89,14,68,155]),([w3,w2,w6,w43,w1,w4],[65,68,8,28,1,20,24,22,15,34,2,5,62,73,145,67,88,0]),([w3,w2,w20,w1,w4],[88,6,20,2,8,65,28,7,1,24,11,83,22,68,66,69,0]),([w3,w2,w20,w0,w1,w4,w16],[1,6,24,2,20,7,11,66,19,22,68,88,65])]
noncomputable def s13_G6x5:=[([w8,w3,w0,w1,w4,w5],[65,14,3,2,1,15,10,66,127,21,27,7,70,68,79,0]),([w3,w0,w1,w4,w5,w16],[65,6,21,69,66,27,1,2,15,7,3,70,96,74,84,0]),([w3,w2,w0,w1,w4,w5,w16],[1,8,15,20,74,69,32,3,65,66,96,67,0]),([w8,w3,w2,w114,w0,w1,w4],[3,79,7,14,125,68,65,8,25,39])]
noncomputable def s13_G6x6:=[([w14,w3,w0,w1,w45,w4],[67,65,7,15,22,72,4,6,14,24,70]),([w3,w0,w1,w4,w5,w67],[65,21,35,10,1,4,24,27,2,3,11,111,25,41,13,7,66,84,70,74,0]),([w3,w2,w0,w1,w4,w5,w67],[1,8,15,20,10,74,111,2,13,65,78,66,0]),([w8,w33,w3,w2,w1,w4],[65,67,2,8,1,15,7,34,73,4,39,66,68,0]),([w3,w2,w115,w0,w1,w4],[68,24,3,25,1,20,85,34,2,65,11,6,117,66,0])]
noncomputable def s13_G6x7:=[([w12,w2,w0,w87,w1,w4],[80,67,91,23,1,31,9,65,16,20,2,38,76,69,0]),([w10,w3,w0,w1,w4,w5],[66,10,13,72,2,6,3,70,8,4,65,0]),([w90,w3,w2,w0,w1,w4],[65,78,8,10,1,4,22,24,2,11,25,20,76,67,68,66,0]),([w63,w3,w6,w0,w1,w4],[85,66,1,7,22,24,10,11,67,2,65,68,156]),([w63,w32,w3,w0,w1,w4],[65,21,78,6,66,69,3,7,22,27]),([w3,w2,w0,w26,w1,w4],[85,3,25,8,1,22,20,24,2,142,68,67,69,0]),([w3,w2,w6,w0,w26,w1,w4],[1,2,24,7,10,20,11,68,22,25,73,28,71,70,0]),([w46,w3,w2,w1,w4,w16],[65,8,6,124,2,66,20,1,15,7,32,3,88,92,0])]
noncomputable def s13_G6x8:=[([w3,w2,w0,w86,w1,w4],[71,66,1,2,85,6,24,3,19,20,76,65]),([w33,w3,w2,w0,w1,w45,w4],[2,22,8,4,89,71,65,10,33,34,72,85]),([w51,w3,w2,w0,w1,w45,w4],[1,24,10,2,8,22,4,25,11,65,68,3,32,27,6,13,66,69]),([w3,w2,w6,w1,w27,w4],[67,65,7,1,34,24,15,8,2,73,5,22,68,0]),([w3,w2,w1,w119,w4],[69,73,6,1,10,13,3,7,8,4,18,65,67,70,0])]
noncomputable def s13_G6x9:=[([w37,w3,w0,w1,w4,w5],[65,21,35,50,1,2,3,4,24,11,13,94,10,37,7,70,66,118,82,0])]
noncomputable def s13_G6x10:=[([w7,w2,w0,w87,w1,w4],[75,91,8,3,5,67,1,17,4,19,2,38,69,0]),([w2,w0,w288,w1,w4],[69,70,2,17,23,12,26,1,9,16,65,66,67]),([w3,w2,w0,w15,w1,w4],[71,2,91,6,15,8,1,13,3,12,14,69,41,10,73,94,68,0]),([w3,w2,w0,w158,w1,w4],[67,66,1,7,24,34,10,8,3,22,73,70,135,65,0]),([w3,w2,w0,w1,w118,w4],[65,73,6,2,20,1,15,7,66,32,70,67,0]),([w3,w2,w0,w87,w1,w16],[65,6,8,67,2,7,22,66,69,38,15,3,20,0])]
noncomputable def s13_G6x11:=[([w2,w6,w0,w1,w4,w53],[67,24,29,66,1,2,85,17,68,65,69,71]),([w32,w2,w0,w1,w4,w53],[65,16,6,67,69,30,23,18,19,2,66,70,71]),([w3,w2,w6,w0,w1,w45,w4],[2,24,7,4,32,22,71,65,89,67,17,20,72,68,66]),([w8,w3,w2,w6,w1,w4],[71,65,7,14,3,15,1,67,8,34,73,5,17,24,68,0]),([w69,w3,w2,w0,w4],[69,66,4,2,10,22,1,8,15,70,67,65,0]),([w3,w0,w1,w75,w4],[69,66,6,2,13,10,22,1,8,15,65,67,0]),([w3,w2,w0,w1,w75,w4],[91,8,66,10,1,3,15,2,69,67,65,0])]
noncomputable def s13_G6x12:=[([w39,w10,w3,w2,w1,w4],[98,66,20,1,3,13,8,7,6,35,4,169,34,81,68,0]),([w10,w3,w2,w0,w1,w4,w16],[1,20,7,2,6,66,4,68,9,19,3,74,65,69,72,0]),([w8,w3,w2,w0,w1,w4,w5],[1,3,2,20,15,10,79,65,66,8,127,68,0]),([w80,w3,w2,w0,w1,w4,w16],[8,1,15,74,2,6,121,65,43,20,10,3,0]),([w10,w3,w2,w0,w1,w4,w57],[1,13,10,7,4,66,68,139,20,81,0]),([w3,w44,w0,w1,w4,w5],[1,13,66,25,2,3,6,112,11,15,4,21,10,22,65,86,0]),([w3,w2,w44,w0,w1,w4,w5],[1,13,2,10,3,66,25,86,112,8,68,0]),([w32,w58,w3,w2,w0,w1],[65,8,67,3,15,69,22,6,2,20,57,66,0])]
noncomputable def s13_G6x13:=[([w2,w0,w1,w4,w53,w16],[65,74,6,66,16,1,19,2,69,7,67,0]),([w14,w3,w0,w1,w4,w5],[21,15,70,10,3,6,2,72,66,25,14,32,65,37,84,0]),([w36,w0,w1,w4,w5],[21,5,10,70,3,12,2,75,4,1,27,95,67,0]),([w41,w3,w0,w1,w4,w5],[1,10,13,66,128,2,3,6,4,15,21,22,65,70,97,0]),([w41,w3,w2,w0,w1,w4,w5],[10,1,13,8,2,3,97,66,15,128,81,68,0]),([w12,w0,w1,w4,w5],[16,15,70,27,13,1,80,2,23,9,65,31,69,0]),([w109,w2,w0,w1,w4,w16],[65,74,8,9,7,1,2,20,80,31,43,69,68,67,0])]
noncomputable def s13_G6x14:=[([w7,w0,w1,w4,w5],[16,19,70,5,12,1,3,75,2,4,17,69,67,66,95,0]),([w3,w2,w0,w1,w4,w67],[65,74,3,10,1,4,24,11,25,2,6,13,22,66,76,68,0]),([w3,w6,w0,w1,w4,w5],[1,66,24,27,2,126,44,67,11,21,65,3,7,68,85,0]),([w32,w3,w0,w1,w4,w5],[65,21,6,69,66,27,1,2,23,3,15,22,70,84,78,0]),([w34,w3,w0,w1,w4,w5],[1,21,15,27,25,84,2,6,3,11,14,65,13,37,22,66,78,70,94,0]),([w3,w2,w6,w0,w1,w4,w5],[1,20,8,2,10,85,54,126,66,67,65,68,0]),([w32,w3,w2,w0,w1,w4,w5],[8,1,15,20,78,69,32,65,2,3,84,67,0]),([w34,w3,w2,w0,w1,w4,w5],[8,1,15,20,10,78,84,65,13,2,74,67,0]),([w10,w3,w2,w61,w0,w1,w4],[7,1,2,13,8,4,6,68,14,34,9,11,12,42,3,71,67,65,72,66]),([w3,w2,w0,w1,w45,w4,w54],[1,4,32,3,8,24,10,11,34,65,23,27,6,7,13,2,69,104,66,0]),([w3,w2,w0,w29,w4],[69,66,6,2,10,22,1,4,15,100,7,77,65,0])]
noncomputable def s13_G6x15:=[([w58,w7,w2,w0,w1,w4],[75,82,16,5,1,6,2,4,19,17,49,67,69,74,0]),([w8,w12,w2,w0,w1,w4],[68,65,23,26,7,1,79,31,17,39,133,67,66]),([w14,w3,w2,w0,w276,w1,w4],[1,7,2,10,14,15,87,6,67,171,24,68]),([w3,w2,w269,w0,w1,w4],[68,65,3,14,1,10,66,20,22,9,147,70,67,0]),([w14,w3,w2,w43,w0,w1,w4],[1,2,6,32,25,65,11,22,14,68,67,13,9,8,3,51,66,72,69,0]),([w12,w2,w43,w0,w1,w4],[68,65,86,2,1,26,13,31,16,23,48,18,66,69,0]),([w3,w2,w0,w1,w161,w4],[65,87,8,3,6,2,24,1,11,12,13,68,76,66]),([w14,w3,w2,w140,w0,w1,w4],[15,8,82,7,14,71,65,17,69,74,0])]
noncomputable def s13_G6x16:=[([w2,w0,w1,w4,w18],[70,30,5,19,12,14,3,1,75,4,95,0]),([w3,w2,w44,w0,w1,w4],[68,25,3,66,1,86,2,9,4,6,8,112,65,67]),([w63,w8,w3,w0,w1,w4],[65,79,7,14,66,1,10,22,2,21,73,68,72,0]),([w8,w7,w2,w0,w1,w4],[68,3,14,10,1,19,5,79,2,12,9,4,53,67,129,69,66,0]),([w58,w12,w2,w0,w1,w4],[80,82,16,9,7,65,1,31,2,57,102,69,67,0]),([w63,w3,w0,w1,w4,w16],[65,74,6,21,66,69,2,7,27,22,0]),([w3,w2,w0,w1,w292,w4],[65,74,8,3,6,66,69]),([w103,w3,w2,w0,w1,w4],[65,73,2,14,8,3,1,15,7,10,70,66,137,0]),([w7,w2,w43,w0,w1,w4],[75,86,2,1,4,5,14,18,17,16,29,48,68,69,67,0]),([w3,w2,w20,w0,w1,w4],[68,24,7,66,1,6,20,10,2,88,22,70,65,0]),([w10,w3,w2,w1,w27,w4],[87,3,28,66,1,7,6,15,13,22,166,34,4,71,68,89])]
noncomputable def s13_G6x17:=[([w10,w3,w2,w43,w1,w4],[68,1,13,22,8,2,4,66,86,6,168,51,3,65,0]),([w189,w3,w2,w0,w1,w4],[87,3,10,8,66,1,7,6,73,2,65]),([w132,w3,w2,w0,w1,w4],[81,10,66,2,1,13,3,6,73,4,8,67,65,0]),([w3,w2,w114,w0,w1,w4],[79,3,8,25,1,7,14,65,2,20,125,68,0]),([w8,w10,w3,w2,w1,w4],[68,3,7,1,79,8,15,4,66,6,20,167,39,67,0]),([w37,w3,w2,w0,w1,w4],[65,82,8,3,1,4,24,2,10,11,12,37,13,69,73,68,0])]
noncomputable def s13_G6x18:=[([w8,w3,w2,w13,w1,w4],[79,3,66,1,14,24,22,20,161,34,2,68,67,0]),([w77,w3,w2,w0,w1,w4],[65,79,8,3,14,2,66,26,1,19,76]),([w3,w0,w40,w1,w4],[69,66,6,2,13,10,22,1,21,15,4,65,0]),([w3,w2,w0,w40,w1,w4],[86,10,3,8,69,13,2,65,1,66,67,0]),([w3,w60,w0,w1,w4],[69,66,6,2,13,10,3,1,15,21,4,82,65,0]),([w3,w2,w60,w0,w1,w4],[82,8,3,15,10,1,66,2,69,65,0]),([w173,w3,w2,w0,w1,w4],[65,68,3,8,79,2,14,34,13,9,1,17,6,69,0]),([w32,w10,w3,w2,w0,w1,w4],[1,4,3,20,66,6,22,68,67,2,15,9,19,18,65,72,69,0]),([w80,w3,w2,w0,w1,w4],[74,8,10,3,15,1,6,2,121,25,65,14,20,68,73,67,0])]
noncomputable def s13_G6x19:=[([w14,w3,w2,w0,w1,w4,w38],[1,15,8,7,14,10,74,67,120,65,0]),([w14,w3,w2,w0,w1,w4,w16],[15,14,2,8,74,71,65,36,69,82,0]),([w8,w228,w2,w0,w1,w4],[68,65,23,26,7,1,79,73,9,39,67,66]),([w7,w2,w0,w1,w27,w4],[75,87,3,6,2,1,5,4,18,9,33,28,67,68,0]),([w12,w2,w0,w1,w4,w16],[65,74,9,7,1,2,20,26,80,31,16,38,69,66,68,67,0])]
noncomputable def s13_G6x20:=[([w7,w2,w0,w1,w4,w54],[75,10,81,3,8,1,6,29,4,48,69,67,68,0]),([w3,w0,w15,w1,w4,w5],[1,21,35,2,3,13,6,94,65,14,91,11,66,10,41,70,84,0]),([w3,w2,w0,w15,w1,w4,w5],[1,15,8,13,2,3,91,94,65,10,66,67,0]),([w3,w2,w0,w1,w4,w121],[65,8,14,20,10,1,3,148,6,66,23,15,93,77,68,0]),([w3,w2,w20,w1,w4,w16],[65,6,8,24,2,1,20,7,88,11,15,66,32,43,22,83,0]),([w0,w1,w4,w53,w5],[69,16,19,6,66,13,65,70,15,2,23,72,0]),([w8,w2,w0,w1,w4,w53],[65,79,23,14,2,66,1,9,17,3,68,67,69]),([w3,w2,w0,w1,w4,w57],[81,10,66,1,20,6,7,8,139,4,51,67,65,68,0]),([w3,w0,w1,w45,w4,w5],[65,8,70,10,3,24,4,2,15,72,66,25,21,41,84,0]),([w14,w3,w66,w2,w0,w1,w4],[1,7,3,15,32,14,25,6,67,119,4,20,37,2,68,66]),([w58,w14,w3,w2,w0,w1,w4],[8,15,7,2,82,71,65,17,74,67,69,0])]
noncomputable def s13_G6x21:=[([w14,w3,w2,w0,w1,w27,w4],[1,7,22,14,15,6,67,87,33,2,65,79,71,133]),([w46,w3,w2,w1,w4],[73,4,2,13,66,8,1,6,25,7,3,92,69,65,0]),([w7,w2,w0,w1,w4,w16],[74,8,5,1,14,4,2,19,75,29,67,36,38,68,69,0]),([w2,w0,w1,w4,w25],[70,16,35,19,13,26,1,80,4,7,102,24,65,0]),([w12,w2,w0,w1,w27,w4],[65,87,7,9,18,1,26,13,31,12,2,66,101,67,68,0]),([w3,w2,w0,w1,w4,w38],[74,8,10,1,6,15,7,120,25,20,67,65,14,66,68,0]),([w8,w14,w3,w2,w0,w1,w4],[2,1,14,3,6,7,32,71,87,65,20,17,68,67,101,66]),([w3,w2,w0,w1,w4,w76],[66,1,6,24,20,34,54,10,11,7,143,8,62,67,70,65,88,0]),([w3,w2,w6,w0,w1,w4,w76],[1,24,6,7,11,66,68,17,44,71,65]),([w3,w2,w6,w0,w1,w4,w16],[11,24,6,2,7,1,20,66,19,68,71,65]),([w3,w2,w0,w1,w29,w4],[65,6,2,69,66,22,1,7,15,100,77,88,0])]
noncomputable def s13_G6x22:=[([w12,w2,w0,w1,w4,w54],[80,9,81,7,1,23,16,4,31,69,20,48,65,67,68,0]),([w3,w66,w2,w0,w1,w4],[68,3,25,14,1,20,79,15,2,119,4,67,66,0]),([w14,w3,w2,w0,w1,w4,w54],[1,8,7,3,6,32,11,14,10,66,13,9,23,37,25,51,2,65,69,104,67,0]),([w39,w3,w2,w6,w1,w4],[65,6,73,20,3,7,24,8,1,34,11,15,23,28,67,68,0]),([w8,w3,w2,w1,w4,w54],[65,73,14,3,7,15,1,20,10,16,8,34,23,6,66,68,0])]
noncomputable def s13_D6:=(BN (BN (BN (BN (BN (BL s13_G6x0) (BN (BL s13_G6x1) (BL s13_G6x2))) (BN (BL s13_G6x3) (BL s13_G6x4))) (BL s13_G6x5)) (BN (BN (BN (BL s13_G6x6) (BN (BL s13_G6x7) (BL s13_G6x8))) (BN (BL s13_G6x9) (BN (BL s13_G6x10) (BL s13_G6x11)))) (BL s13_G6x12))) (BN (BN (BN (BL s13_G6x13) (BL s13_G6x14)) (BN (BL s13_G6x15) (BL s13_G6x16))) (BN (BN (BL s13_G6x17) (BL s13_G6x18)) (BN (BN (BL s13_G6x19) (BL s13_G6x20)) (BN (BL s13_G6x21) (BL s13_G6x22))))))
set_option maxHeartbeats 0 in theorem s13_C6x0 : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
theorem s13_C6x1 : K true s13_T s13_t 5 s13_D5 s13_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x2 : K true s13_T s13_t 5 s13_D5 s13_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x3 : K true s13_T s13_t 5 s13_D5 s13_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x4 : K true s13_T s13_t 5 s13_D5 s13_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x5 : K true s13_T s13_t 5 s13_D5 s13_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x6 : K true s13_T s13_t 5 s13_D5 s13_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x7 : K true s13_T s13_t 5 s13_D5 s13_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x8 : K true s13_T s13_t 5 s13_D5 s13_G6x8 = true := rfl
theorem s13_C6x9 : K true s13_T s13_t 5 s13_D5 s13_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x10 : K true s13_T s13_t 5 s13_D5 s13_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x11 : K true s13_T s13_t 5 s13_D5 s13_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x12 : K true s13_T s13_t 5 s13_D5 s13_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x13 : K true s13_T s13_t 5 s13_D5 s13_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x14 : K true s13_T s13_t 5 s13_D5 s13_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x15 : K true s13_T s13_t 5 s13_D5 s13_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x16 : K true s13_T s13_t 5 s13_D5 s13_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x17 : K true s13_T s13_t 5 s13_D5 s13_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x18 : K true s13_T s13_t 5 s13_D5 s13_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x19 : K true s13_T s13_t 5 s13_D5 s13_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x20 : K true s13_T s13_t 5 s13_D5 s13_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x21 : K true s13_T s13_t 5 s13_D5 s13_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x22 : K true s13_T s13_t 5 s13_D5 s13_G6x22 = true := rfl
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I5 s13_C6x0) (LN (LL s13_B s13_W s13_I5 s13_C6x1) (LL s13_B s13_W s13_I5 s13_C6x2))) (LN (LL s13_B s13_W s13_I5 s13_C6x3) (LL s13_B s13_W s13_I5 s13_C6x4))) (LL s13_B s13_W s13_I5 s13_C6x5)) (LN (LN (LN (LL s13_B s13_W s13_I5 s13_C6x6) (LN (LL s13_B s13_W s13_I5 s13_C6x7) (LL s13_B s13_W s13_I5 s13_C6x8))) (LN (LL s13_B s13_W s13_I5 s13_C6x9) (LN (LL s13_B s13_W s13_I5 s13_C6x10) (LL s13_B s13_W s13_I5 s13_C6x11)))) (LL s13_B s13_W s13_I5 s13_C6x12))) (LN (LN (LN (LL s13_B s13_W s13_I5 s13_C6x13) (LL s13_B s13_W s13_I5 s13_C6x14)) (LN (LL s13_B s13_W s13_I5 s13_C6x15) (LL s13_B s13_W s13_I5 s13_C6x16))) (LN (LN (LL s13_B s13_W s13_I5 s13_C6x17) (LL s13_B s13_W s13_I5 s13_C6x18)) (LN (LN (LL s13_B s13_W s13_I5 s13_C6x19) (LL s13_B s13_W s13_I5 s13_C6x20)) (LN (LL s13_B s13_W s13_I5 s13_C6x21) (LL s13_B s13_W s13_I5 s13_C6x22))))))
noncomputable def s13_G7x0:=[([w12,w2,w0,w1,w4],[70,7,15,26,16,18,4,20,13,1,31,11,2,76,0]),([w33,w3,w2,w0,w1,w4],[73,4,2,66,1,13,34,25,7,3,67,15,10,8,39,89,114,0]),([w51,w3,w2,w0,w1,w4],[66,6,10,1,152,2,13,22,34,4,8,97,47,69,73,0]),([w39,w3,w2,w0,w1,w4],[66,20,69,6,3,1,4,7,15,10,70,8,2,23,47,98,76,65,0]),([w3,w2,w0,w87,w1,w4],[69,66,6,3,13,10,1,8,15,4,22,18,70,20,2,43,67,65,115,0]),([w14,w3,w2,w0,w1,w4],[72,2,8,15,1,32,7,25,67,6,70,66,4,9,14,0]),([w7,w2,w0,w1,w4],[70,3,2,5,16,1,14,4,19,12,11,17,76,0]),([w3,w2,w6,w0,w1,w4],[114,6,2,24,7,20,66,1,8,85,11,10,67,68,15,28,101,0]),([w32,w3,w2,w0,w1,w4],[115,4,8,15,66,20,6,1,3,22,65,67,32,78,2,5,18,49,77,102,0]),([w63,w3,w0,w1,w4],[70,10,21,22,15,14,7,66,4,27,95,72,0]),([w2,w0,w1,w4,w53],[70,30,15,2,6,23,66,1,19,4,9,17,76,0]),([w3,w2,w0,w1,w45,w4],[70,8,3,10,65,22,1,34,2,25,4,24,32,72,66,6,0])]
noncomputable def s13_G7x1:=[([w3,w2,w0,w13,w1,w4],[66,70,3,10,1,2,14,8,24,20,22,6,72,0]),([w58,w3,w2,w0,w1,w4],[69,8,66,6,13,2,10,1,7,15,4,70,20,3,49,102,82,65,0]),([w3,w0,w1,w4,w5],[1,13,21,95,15,27,2,6,66,3,4,72,5,0]),([w3,w2,w0,w1,w4,w5],[70,8,10,15,1,3,66,2,13,20,95,0]),([w3,w2,w0,w1,w4,w54],[66,1,6,10,73,13,3,7,34,4,23,8,81,51,2,69,0]),([w8,w3,w2,w0,w1,w4],[101,14,2,3,4,66,20,1,15,79,65,10,68,8,5,7,39,77,114,0]),([w3,w2,w0,w1,w27,w4],[73,6,2,66,22,1,13,15,4,25,87,28,8,10,101,77,65,0]),([w3,w2,w43,w0,w1,w4],[66,69,6,2,13,22,10,1,15,4,70,8,51,86,76,65,73,0]),([w3,w2,w0,w1,w4,w16],[102,6,15,8,66,20,2,4,1,7,74,32,65,5,43,3,77,115,0]),([w10,w3,w2,w0,w1,w4],[72,2,10,13,7,1,66,8,3,6,20,70,68,9,4,0]),([w131,w3,w2,w0,w1,w4],[69,70,34,20,6,66,3,4,2,95,65,0])]
noncomputable def s13_D7:=(BN (BL s13_G7x0) (BL s13_G7x1))
set_option maxHeartbeats 0 in theorem s13_C7x0 : K true s13_T s13_t 6 s13_D6 s13_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C7x1 : K true s13_T s13_t 6 s13_D6 s13_G7x1 = true := rfl
theorem s13_I7 : LevelNT true s13_T 7 s13_D7 := (LN (LL s13_B s13_W s13_I6 s13_C7x0) (LL s13_B s13_W s13_I6 s13_C7x1))
noncomputable def s13_G8x0:=[([w3,w2,w0,w1,w4],[76,6,13,2,8,15,1,10,7,3,11,70,14,4,20,0])]
noncomputable def s13_D8:=(BL s13_G8x0)
theorem s13_C8x0 : K true s13_T s13_t 7 s13_D7 s13_G8x0 = true := rfl
theorem s13_I8 : LevelNT true s13_T 8 s13_D8 := (LL s13_B s13_W s13_I7 s13_C8x0)
theorem s13_L : LowN true s13_R s13_T 9 := lowSearchT s13_B s13_I8 48 (rfl)
def s14_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  intro s hs; cases hs
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,8,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D0 : BTree StP := BL []
theorem s14_I0 : LevelNT true s14_T 0 s14_D0 := levelEmpty
noncomputable def s14_G1x0:=[([w3,w21],[1,3,2])]
noncomputable def s14_D1:=(BL s14_G1x0)
theorem s14_C1x0 : K true s14_T s14_t 0 s14_D0 s14_G1x0 = true := rfl
theorem s14_I1 : LevelNT true s14_T 1 s14_D1 := (LL s14_B s14_W s14_I0 s14_C1x0)
noncomputable def s14_G2x0:=[([w3,w21,w0],[1,6,3,2,5]),([w42,w3,w2],[1,4,0]),([w10,w3,w0],[1,6,0]),([w3,w21],[1,8,2,3]),([w3,w21,w2],[1,4,7,5,2])]
noncomputable def s14_D2:=(BL s14_G2x0)
set_option maxHeartbeats 0 in theorem s14_C2x0 : K true s14_T s14_t 1 s14_D1 s14_G2x0 = true := rfl
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := (LL s14_B s14_W s14_I1 s14_C2x0)
noncomputable def s14_G3x0:=[([w3,w2,w0],[1,2,5,4,6,3,7,0])]
noncomputable def s14_D3:=(BL s14_G3x0)
theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchT s14_B s14_I3 63 (rfl)
def s15_T : Nat := 0x7e807e807e807e807e807e807e807e8
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,3,2]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s8_B s8_L rfl,mkSlice (w:=2) s15_B s3_B s3_L rfl,mkSlice (w:=0) s15_B s8_B s8_L rfl,mkSlice (w:=1) s15_B s3_B s3_L rfl,mkSlice (w:=0) s15_B s14_B s14_L rfl,mkSlice (w:=0) s15_B s4_B s4_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RN (RL (1,[])) (RL (5,[]))) (RL (3,[]))))
def s15_t : Tabs := (6,13,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (5,4)) (RL (8,0))) (RN (RL (3,1)) (RL (10,14)))) (RN (RN (RL (5,13)) (RL (9,13))) (RL (10,11)))) (RN (RN (RN (RL (6,4)) (RL (8,12))) (RL (5,1))) (RN (RN (RL (3,2)) (RL (6,14))) (RL (9,11))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D4 : BTree StP := BL []
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := levelEmpty
noncomputable def s15_G5x0:=[([w3,w2,w0,w1,w27],[1,2,4,5,12,11,3,13,19,18,14,17,16,15])]
noncomputable def s15_D5:=(BL s15_G5x0)
theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_C5x0)
noncomputable def s15_G6x0:=[([w3,w2,w0,w1],[1,7,2,8,6,9,10,3,15,16,14,17,18,19,0])]
noncomputable def s15_D6:=(BL s15_G6x0)
theorem s15_C6x0 : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := rfl
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LL s15_B s15_W s15_I5 s15_C6x0)
theorem s15_L : LowN true s15_R s15_T 7 := lowSearchT s15_B s15_I6 5 (rfl)
def s16_T : Nat := 0xaabffcc0aabffcc0aabffcc0aabffcc0
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,22,23),(1,4,6),(2,2,6),(3,2,10),(4,0,16)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x55555555555555555555555555555555,7,[1,2,3,4])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s15_B s15_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,0,s16_C.map (mkCut true s16_Z),RE,RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D6 : BTree StP := BL []
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := levelEmpty
noncomputable def s16_G7x0:=[([w3,w2,w0,w1,w4],[1])]
noncomputable def s16_D7:=(BL s16_G7x0)
theorem s16_C7x0 : K true s16_T s16_t 6 s16_D6 s16_G7x0 = true := rfl
theorem s16_I7 : LevelNT true s16_T 7 s16_D7 := (LL s16_B s16_W s16_I6 s16_C7x0)
theorem s16_L : LowN true s16_R s16_T 8 := lowSearchT s16_B s16_I7 48 (rfl)
def s17_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := []
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  intro s hs; cases hs
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s17_t : Tabs := (0,8,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D0 : BTree StP := BL []
theorem s17_I0 : LevelNT true s17_T 0 s17_D0 := levelEmpty
noncomputable def s17_G1x0:=[([w28,w0],[1,2]),([w3,w72],[1,3,2])]
noncomputable def s17_D1:=(BL s17_G1x0)
theorem s17_C1x0 : K true s17_T s17_t 0 s17_D0 s17_G1x0 = true := rfl
theorem s17_I1 : LevelNT true s17_T 1 s17_D1 := (LL s17_B s17_W s17_I0 s17_C1x0)
noncomputable def s17_G2x0:=[([w3,w21,w0],[1,2,3,4,6,0]),([w10,w3,w0],[1,5,3]),([w3,w9,w0],[3,4,1]),([w7,w3,w0],[3,4,7,2,0])]
noncomputable def s17_D2:=(BL s17_G2x0)
set_option maxHeartbeats 0 in theorem s17_C2x0 : K true s17_T s17_t 1 s17_D1 s17_G2x0 = true := rfl
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := (LL s17_B s17_W s17_I1 s17_C2x0)
noncomputable def s17_G3x0:=[([w3,w2,w0],[1,2,4,6,8,5,0])]
noncomputable def s17_D3:=(BL s17_G3x0)
theorem s17_C3x0 : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := rfl
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LL s17_B s17_W s17_I2 s17_C3x0)
theorem s17_L : LowN true s17_R s17_T 4 := lowSearchT s17_B s17_I3 63 (rfl)
def s18_T : Nat := 0x35a035a035a035a035a035a035a035a
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0x55555555555555555555555555555555,4,[2,1,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s18_B s7_B s7_L rfl,mkSlice (w:=0) s18_B s3_B s3_L rfl,mkSlice (w:=0) s18_B s17_B s17_L rfl,mkSlice (w:=0) s18_B s5_B s5_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (3,[]))) (RN (RL (0,[])) (RL (0,[(1,0,2),(1,1,2)])))) (RN (RN (RL (1,[(1,0,1)])) (RL (0,[(1,0,2)]))) (RN (RL (1,[])) (RL (0,[(1,1,2)])))))
def s18_t : Tabs := (8,14,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RL (8,10)) (RL (8,5))) (RN (RL (3,10)) (RL (9,12)))) (RN (RN (RL (4,0)) (RL (1,2))) (RL (4,2)))) (RN (RN (RN (RL (4,5)) (RL (8,0))) (RN (RL (4,12)) (RL (6,14)))) (RN (RN (RL (1,0)) (RL (3,2))) (RL (8,12))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0:=[([w2,w0,w100,w27],[1,4,2,21,9,3,16]),([w33,w2,w0,w100],[1,3,4,5,9,10,7,12,2,16]),([w113,w2,w0,w1],[2,1,3,6,5,7,17,15])]
noncomputable def s18_D3:=(BL s18_G3x0)
set_option maxHeartbeats 0 in theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
noncomputable def s18_G4x0:=[([w3,w2,w0,w1,w27],[4,1,2,6,8,22,3,19,18,0]),([w2,w0,w1,w100],[1,3,13,20,4,5,2,16,15,0]),([w33,w3,w2,w0,w1],[4,1,6,3,8,11,2,7,14,19,15,18,17,0])]
noncomputable def s18_D4:=(BL s18_G4x0)
set_option maxHeartbeats 0 in theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_C4x0)
noncomputable def s18_G5x0:=[([w3,w2,w0,w1],[4,17,3,10,15,8,1,2,6,5,18,19,0])]
noncomputable def s18_D5:=(BL s18_G5x0)
theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LL s18_B s18_W s18_I4 s18_C5x0)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearchT s18_B s18_I5 5 (rfl)
def s19_T : Nat := 0xafbcbc00afbcbc00afbcbc00afbcbc
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x55555555555555555555555555555555,6,[1,3,2,4])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s19_B s18_B s18_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D5 : BTree StP := BL []
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := levelEmpty
noncomputable def s19_G6x0:=[([w3,w2,w0,w1,w4],[1])]
noncomputable def s19_D6:=(BL s19_G6x0)
theorem s19_C6x0 : K true s19_T s19_t 5 s19_D5 s19_G6x0 = true := rfl
theorem s19_I6 : LevelNT true s19_T 6 s19_D6 := (LL s19_B s19_W s19_I5 s19_C6x0)
theorem s19_L : LowN true s19_R s19_T 7 := lowSearchT s19_B s19_I6 48 (rfl)
def s20_T : Nat := 0x3eafeea03eafeea03eafeea03eafeea
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,8,24)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x55555555555555555555555555555555,8,[1,2,3,4])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s6_B s6_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D7 : BTree StP := BL []
theorem s20_I7 : LevelNT true s20_T 7 s20_D7 := levelEmpty
noncomputable def s20_G8x0:=[([w3,w2,w0,w1,w4],[1])]
noncomputable def s20_D8:=(BL s20_G8x0)
theorem s20_C8x0 : K true s20_T s20_t 7 s20_D7 s20_G8x0 = true := rfl
theorem s20_I8 : LevelNT true s20_T 8 s20_D8 := (LL s20_B s20_W s20_I7 s20_C8x0)
theorem s20_L : LowN true s20_R s20_T 9 := lowSearchT s20_B s20_I8 48 (rfl)
def s21_T : Nat := 0x2ec02ec02ec02ec02ec02ec02ec02ec
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s2_B s2_L rfl,mkSlice (w:=1) s21_B s3_B s3_L rfl,mkSlice (w:=0) s21_B s8_B s8_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s21_t : Tabs := (3,6,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RL (5,4)) (RL (5,1))) (RL (6,4))) (RN (RN (RL (9,8)) (RL (9,13))) (RL (9,11)))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D4 : BTree StP := BL []
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := levelEmpty
noncomputable def s21_G5x0:=[([w3,w2,w0,w1],[1,9,3,4,8,7,2,5,6])]
noncomputable def s21_D5:=(BL s21_G5x0)
theorem s21_C5x0 : K true s21_T s21_t 4 s21_D4 s21_G5x0 = true := rfl
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := (LL s21_B s21_W s21_I4 s21_C5x0)
theorem s21_L : LowN true s21_R s21_T 6 := lowSearchT s21_B s21_I5 5 (rfl)
def s22_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := []
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  intro s hs; cases hs
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s22_t : Tabs := (0,7,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D0 : BTree StP := BL []
theorem s22_I0 : LevelNT true s22_T 0 s22_D0 := levelEmpty
noncomputable def s22_G1x0:=[([w141,w0],[1,3]),([w2,w155],[1,3,2])]
noncomputable def s22_D1:=(BL s22_G1x0)
theorem s22_C1x0 : K true s22_T s22_t 0 s22_D0 s22_G1x0 = true := rfl
theorem s22_I1 : LevelNT true s22_T 1 s22_D1 := (LL s22_B s22_W s22_I0 s22_C1x0)
noncomputable def s22_G2x0:=[([w30,w2,w0],[2,3,1,5,0]),([w2,w0,w52],[2,3,4]),([w2,w9,w0],[4,5,2]),([w24,w2,w0],[4,5,3,1,0])]
noncomputable def s22_D2:=(BL s22_G2x0)
set_option maxHeartbeats 0 in theorem s22_C2x0 : K true s22_T s22_t 1 s22_D1 s22_G2x0 = true := rfl
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := (LL s22_B s22_W s22_I1 s22_C2x0)
noncomputable def s22_G3x0:=[([w3,w2,w0],[1,2,6,4,7,0])]
noncomputable def s22_D3:=(BL s22_G3x0)
theorem s22_C3x0 : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := rfl
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (LL s22_B s22_W s22_I2 s22_C3x0)
theorem s22_L : LowN true s22_R s22_T 4 := lowSearchT s22_B s22_I3 63 (rfl)
def s23_T : Nat := 0x2eea2eea2eea2eea2eea2eea2eea2eea
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s23_B s2_B s2_L rfl,mkSlice (w:=2) s23_B s22_B s22_L rfl,mkSlice (w:=4) s23_B s5_B s5_L rfl,mkSlice (w:=8) s23_B s5_B s5_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (1,[]))) (RN (RL (0,[])) (RL (3,[]))))
def s23_t : Tabs := (4,11,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RL (1,0)) (RL (13,12))) (RL (10,14))) (RN (RN (RL (10,8)) (RL (6,14))) (RL (9,8)))) (RN (RN (RN (RL (6,4)) (RL (13,15))) (RL (5,4))) (RN (RL (10,2)) (RL (6,2))))),RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D3 : BTree StP := BL []
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := levelEmpty
noncomputable def s23_G4x0:=[([w3,w2,w6,w0,w1],[1,2,9,10,3,5,11,4,12])]
noncomputable def s23_D4:=(BL s23_G4x0)
theorem s23_C4x0 : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := rfl
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_C4x0)
noncomputable def s23_G5x0:=[([w3,w2,w0,w1],[1,14,13,2,3,8,5,6,7,4,12,15,0])]
noncomputable def s23_D5:=(BL s23_G5x0)
theorem s23_C5x0 : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_C5x0)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchT s23_B s23_I5 5 (rfl)
def s24_T : Nat := 0xbfc0bfc0bfc0bfc0bfc0bfc0bfc0bfc
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s24_B s22_B s22_L rfl,mkSlice (w:=0) s24_B s3_B s3_L rfl,mkSlice (w:=0) s24_B s11_B s11_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2),(1,3,1)]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,2)]))) (RL (0,[(1,0,2)]))))
def s24_t : Tabs := (6,13,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RL (11,10)) (RL (2,1))) (RN (RL (8,10)) (RL (7,15)))) (RN (RN (RL (11,15)) (RL (9,1))) (RL (4,0)))) (RN (RN (RN (RL (3,1)) (RL (6,12))) (RL (2,10))) (RN (RN (RL (8,0)) (RL (8,12))) (RL (11,1))))),RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D2 : BTree StP := BL []
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := levelEmpty
noncomputable def s24_G3x0:=[([w3,w2,w273,w1],[5,1,4,3,2,8,18,14,16])]
noncomputable def s24_D3:=(BL s24_G3x0)
theorem s24_C3x0 : K true s24_T s24_t 2 s24_D2 s24_G3x0 = true := rfl
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := (LL s24_B s24_W s24_I2 s24_C3x0)
noncomputable def s24_G4x0:=[([w3,w2,w0,w1,w45],[1,7,3,5,6,17,10,2,4,14]),([w14,w3,w2,w0,w1],[12,1,3,6,2,13,5,4,9,8,14,15]),([w3,w47,w2,w0,w1],[1,3,7,2,4,9,11,5,6,10,14,15]),([w174,w3,w2,w0,w1],[7,1,3,5,4,2,6,19,8,14,16,0])]
noncomputable def s24_D4:=(BL s24_G4x0)
set_option maxHeartbeats 0 in theorem s24_C4x0 : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_C4x0)
noncomputable def s24_G5x0:=[([w3,w2,w0,w1],[14,2,3,7,16,5,1,4,6,15,0])]
noncomputable def s24_D5:=(BL s24_G5x0)
theorem s24_C5x0 : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := rfl
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LL s24_B s24_W s24_I4 s24_C5x0)
theorem s24_L : LowN true s24_R s24_T 6 := lowSearchT s24_B s24_I5 5 (rfl)
def s25_T : Nat := 0xacf0acf0acf0acf0acf0acf0acf0acf0
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s25_B s8_B s8_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s25_t : Tabs := (1,0,s25_C.map (mkCut true s25_Z),RE,RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D3 : BTree StP := BL []
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := levelEmpty
noncomputable def s25_G4x0:=[([w3,w2,w0,w1],[1])]
noncomputable def s25_D4:=(BL s25_G4x0)
theorem s25_C4x0 : K true s25_T s25_t 3 s25_D3 s25_G4x0 = true := rfl
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := (LL s25_B s25_W s25_I3 s25_C4x0)
theorem s25_L : LowN true s25_R s25_T 5 := lowSearchT s25_B s25_I4 5 (rfl)
def s26_T : Nat := 0x8fa08fa08fa08fa08fa08fa08fa08fa
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := []
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  intro s hs; cases hs
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s26_t : Tabs := (0,7,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D2 : BTree StP := BL []
theorem s26_I2 : LevelNT true s26_T 2 s26_D2 := levelEmpty
noncomputable def s26_G3x0:=[([w3,w2,w0,w1],[1,3,4,6,7,5,2])]
noncomputable def s26_D3:=(BL s26_G3x0)
theorem s26_C3x0 : K true s26_T s26_t 2 s26_D2 s26_G3x0 = true := rfl
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := (LL s26_B s26_W s26_I2 s26_C3x0)
theorem s26_L : LowN true s26_R s26_T 4 := lowSearchT s26_B s26_I3 5 (rfl)
def s27_T : Nat := 0x8b808b808b808b808b808b808b808b8
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,2,1])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s27_B s5_B s5_L rfl,mkSlice (w:=0) s27_B s12_B s12_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (1,[])) (RL (0,[])))
def s27_t : Tabs := (2,12,s27_C.map (mkCut true s27_Z),(RN (RN (RN (RN (RL (3,1)) (RL (5,12))) (RL (4,6))) (RN (RN (RL (11,15)) (RL (4,12))) (RL (4,1)))) (RN (RN (RN (RL (3,2)) (RL (4,0))) (RL (7,6))) (RN (RN (RL (7,15)) (RL (11,9))) (RL (11,10))))),RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D2 : BTree StP := BL []
theorem s27_I2 : LevelNT true s27_T 2 s27_D2 := levelEmpty
noncomputable def s27_G3x0:=[([w11,w2,w0,w1],[7,3,4,9,1]),([w8,w3,w2,w0],[2,1,5,6,13])]
noncomputable def s27_D3:=(BL s27_G3x0)
theorem s27_C3x0 : K true s27_T s27_t 2 s27_D2 s27_G3x0 = true := rfl
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := (LL s27_B s27_W s27_I2 s27_C3x0)
noncomputable def s27_G4x0:=[([w3,w2,w0,w1],[5,12,2,10,3,11,4,6,8,14,13,0])]
noncomputable def s27_D4:=(BL s27_G4x0)
theorem s27_C4x0 : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_C4x0)
theorem s27_L : LowN true s27_R s27_T 5 := lowSearchT s27_B s27_I4 5 (rfl)
def s28_T : Nat := 0x8b8fccc08b8fccc08b8fccc08b8fccc
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,8,12),(3,4,12),(4,2,18)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x55555555555555555555555555555555,6,[2,1,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,2,1,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[1,0,2,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0x22222222222222222222222222222222,4,[2,3,4]),(0xff000000ff000000ff000000ff0000,3,[0,2,1])]
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s28_B s21_B s21_L rfl,mkSlice (w:=1) s28_B s23_B s23_L rfl,mkSlice (w:=4) s28_B s24_B s24_L rfl,mkSlice (w:=0) s28_B s25_B s25_L rfl,mkSlice (w:=8) s28_B s26_B s26_L rfl,mkSlice (w:=16) s28_B s27_B s27_L rfl,mkSlice (w:=1) s28_B s2_B s2_L rfl,mkSlice (w:=16) s28_B s12_B s12_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,0,2)]))) (RN (RL (1,[])) (RL (7,[])))) (RN (RN (RL (5,[])) (RL (0,[(3,1,3)]))) (RN (RL (2,[])) (RL (1,[(3,2,3)]))))) (RN (RN (RN (RL (4,[])) (RL (2,[(1,1,2)]))) (RN (RL (6,[])) (RL (0,[(3,2,3)])))) (RN (RN (RL (0,[])) (RL (2,[(3,1,3)]))) (RL (0,[(1,1,2)])))))
def s28_t : Tabs := (15,18,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RN (RN (RL (19,18)) (RL (6,4))) (RL (12,4))) (RN (RL (2,18)) (RL (2,1)))) (RN (RN (RL (27,31)) (RL (27,25))) (RN (RL (20,4)) (RL (20,28))))) (RN (RN (RN (RN (RL (12,8)) (RL (12,28))) (RL (3,1))) (RN (RL (10,26)) (RL (21,5)))) (RN (RN (RL (20,16)) (RL (23,31))) (RN (RL (10,8)) (RL (19,17)))))),RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D4 : BTree StP := BL []
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := levelEmpty
noncomputable def s28_G5x0:=[([w3,w2,w0,w1,w294,w4],[1,10,3,2,11,7,20,4,13,14,19,22,23])]
noncomputable def s28_D5:=(BL s28_G5x0)
theorem s28_C5x0 : K true s28_T s28_t 4 s28_D4 s28_G5x0 = true := rfl
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := (LL s28_B s28_W s28_I4 s28_C5x0)
noncomputable def s28_G6x0:=[([w58,w3,w2,w0,w1,w4],[31,2,17,16,20,3,1,18,6,33,19,32,21]),([w3,w2,w0,w1,w45,w4],[1,2,7,20,3,8,11,19,5,27,28,26,4,9,21,0]),([w131,w3,w2,w0,w1,w4],[24,2,9,4,1,15,5,10,30,8,6,29,21,19,20])]
noncomputable def s28_D6:=(BL s28_G6x0)
set_option maxHeartbeats 0 in theorem s28_C6x0 : K true s28_T s28_t 5 s28_D5 s28_G6x0 = true := rfl
theorem s28_I6 : LevelNT true s28_T 6 s28_D6 := (LL s28_B s28_W s28_I5 s28_C6x0)
noncomputable def s28_G7x0:=[([w3,w2,w0,w1,w4],[22,10,3,12,25,9,5,1,7,4,8,21,6,23,2,19,24,0])]
noncomputable def s28_D7:=(BL s28_G7x0)
theorem s28_C7x0 : K true s28_T s28_t 6 s28_D6 s28_G7x0 = true := rfl
theorem s28_I7 : LevelNT true s28_T 7 s28_D7 := (LL s28_B s28_W s28_I6 s28_C7x0)
theorem s28_L : LowN true s28_R s28_T 8 := lowSearchT s28_B s28_I7 48 (rfl)
def s29_T : Nat := 0x1aea1aea1aea1aea1aea1aea1aea1aea
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,1,3]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s29_B s2_B s2_L rfl,mkSlice (w:=0) s29_B s14_B s14_L rfl,mkSlice (w:=4) s29_B s3_B s3_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s29_t : Tabs := (3,7,s29_C.map (mkCut true s29_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (1,2)) (RL (12,8)))) (RN (RN (RL (6,4)) (RL (12,14))) (RL (9,8)))),RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D4 : BTree StP := BL []
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := levelEmpty
noncomputable def s29_G5x0:=[([w3,w2,w0,w1],[1,10,9,8,5,2,4,6,7,3])]
noncomputable def s29_D5:=(BL s29_G5x0)
theorem s29_C5x0 : K true s29_T s29_t 4 s29_D4 s29_G5x0 = true := rfl
theorem s29_I5 : LevelNT true s29_T 5 s29_D5 := (LL s29_B s29_W s29_I4 s29_C5x0)
theorem s29_L : LowN true s29_R s29_T 6 := lowSearchT s29_B s29_I5 5 (rfl)
def s30_T : Nat := 0xadafaaa0adafaaa0adafaaa0adafaaa
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,8,12),(3,4,12),(4,4,20)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,3,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[1,0,3,4]),(0xcccccccccccccccccccccccccccccccc,6,[0,2,3,4]),(0x44444444444444444444444444444444,4,[2,3,4]),(0xff000000ff000000ff000000ff0000,4,[1,0,2])]
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s30_B s29_B s29_L rfl,mkSlice (w:=4) s30_B s24_B s24_L rfl,mkSlice (w:=2) s30_B s23_B s23_L rfl,mkSlice (w:=2) s30_B s2_B s2_L rfl,mkSlice (w:=16) s30_B s11_B s11_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (1,[(3,1,3)]))) (RL (1,[]))) (RN (RL (0,[])) (RL (1,[(1,1,2)])))) (RN (RN (RL (4,[])) (RL (0,[(1,0,1)]))) (RN (RL (2,[])) (RL (0,[(3,0,3)])))))
def s30_t : Tabs := (9,15,s30_C.map (mkCut true s30_Z),(RN (RN (RN (RN (RL (12,8)) (RL (3,2))) (RN (RL (5,21)) (RL (25,24)))) (RN (RN (RL (17,21)) (RL (23,31))) (RN (RL (12,28)) (RL (20,28))))) (RN (RN (RN (RL (23,21)) (RL (1,8))) (RN (RL (20,16)) (RL (20,4)))) (RN (RN (RL (12,4)) (RL (11,10))) (RL (1,0))))),RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D5 : BTree StP := BL []
theorem s30_I5 : LevelNT true s30_T 5 s30_D5 := levelEmpty
noncomputable def s30_G6x0:=[([w3,w2,w0,w1,w100,w4],[16,3,5,17,2,22,1,6,7,14,21,12]),([w209,w3,w2,w0,w1,w4],[17,1,16,15,2,24,4,6,9,23,10])]
noncomputable def s30_D6:=(BL s30_G6x0)
theorem s30_C6x0 : K true s30_T s30_t 5 s30_D5 s30_G6x0 = true := rfl
theorem s30_I6 : LevelNT true s30_T 6 s30_D6 := (LL s30_B s30_W s30_I5 s30_C6x0)
noncomputable def s30_G7x0:=[([w3,w2,w0,w1,w4],[8,19,1,4,5,3,20,11,13,7,17,18,16,0])]
noncomputable def s30_D7:=(BL s30_G7x0)
theorem s30_C7x0 : K true s30_T s30_t 6 s30_D6 s30_G7x0 = true := rfl
theorem s30_I7 : LevelNT true s30_T 7 s30_D7 := (LL s30_B s30_W s30_I6 s30_C7x0)
theorem s30_L : LowN true s30_R s30_T 8 := lowSearchT s30_B s30_I7 48 (rfl)
def stop_T : Nat := 0x32fe10542eea2e6a32fe10542eea2e6a
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,7,23),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x5555000055550000555500005555,8,[2,5,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[4,0,2,5,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[4,1,2,5,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[4,5,0,3,1]),(0xffff0000ffff0000ffff0000ffff0000,9,[0,2,5,1,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[4,0,1,3,5]),(0xffffffff00000000ffffffff,8,[0,4,1,3,2]),(0xcccccccc00000000cccccccc,6,[4,0,3,2]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,6,[4,0,3,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s6_B s6_L rfl,mkSlice (w:=8) stop_B s13_B s13_L rfl,mkSlice (w:=0) stop_B s16_B s16_L rfl,mkSlice (w:=4) stop_B s19_B s19_L rfl,mkSlice (w:=16) stop_B s20_B s20_L rfl,mkSlice (w:=0) stop_B s28_B s28_L rfl,mkSlice (w:=0) stop_B s30_B s30_L rfl,mkSlice (w:=2) stop_B s24_B s24_L rfl,mkSlice (w:=2) stop_B s24_B s24_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (8,[])) (RL (1,[(1,3,4),(2,5,2)]))) (RN (RL (0,[])) (RL (2,[(1,2,3)])))) (RN (RN (RL (2,[])) (RL (3,[(0,3,4)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(1,0,2)]))))) (RN (RN (RN (RL (5,[])) (RL (1,[(1,3,4)]))) (RN (RL (1,[(1,2,3),(0,5,4)])) (RL (1,[(3,2,4)])))) (RN (RN (RL (1,[])) (RL (2,[(1,2,3),(0,5,1)]))) (RL (0,[(3,1,2)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(1,1,2)]))) (RN (RL (0,[(1,0,1),(0,4,2)])) (RL (0,[(0,2,3)])))) (RN (RN (RL (6,[])) (RL (0,[(0,2,3),(1,0,1),(0,5,2)]))) (RL (1,[(3,3,4)])))) (RN (RN (RN (RL (3,[])) (RL (4,[(0,3,4)]))) (RN (RL (1,[(1,2,3)])) (RL (0,[(3,0,2)])))) (RN (RN (RL (4,[])) (RL (0,[(0,2,3),(1,0,1)]))) (RL (0,[(1,1,2),(2,4,0)]))))))
def stop_t : Tabs := (29,29,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (10,2))) (RN (RL (1,33)) (RL (34,2)))) (RN (RN (RL (34,42)) (RL (57,59))) (RN (RL (10,8)) (RL (13,15))))) (RN (RN (RN (RL (34,35)) (RL (1,32))) (RN (RL (6,4)) (RL (57,41)))) (RN (RN (RL (36,32)) (RL (1,4))) (RL (22,20))))) (RN (RN (RN (RN (RL (17,16)) (RL (51,35))) (RN (RL (23,7)) (RL (9,41)))) (RN (RN (RL (23,31)) (RL (36,12))) (RL (36,4)))) (RN (RN (RN (RL (49,33)) (RL (3,7))) (RN (RL (34,32)) (RL (6,2)))) (RN (RN (RL (44,46)) (RL (9,8))) (RL (5,4)))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D6 : BTree StP := BL []
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := levelEmpty
noncomputable def stop_G7x0:=[([w3,w47,w139,w0,w4,w50],[51,30,6,52,10,1,3,4,31,13,23,2,5])]
noncomputable def stop_D7:=(BL stop_G7x0)
theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LL stop_B stop_W stop_I6 stop_C7x0)
noncomputable def stop_G8x0:=[([w182,w3,w2,w1,w4,w50],[45,31,33,4,29,3,5,46,11,2,8,30,32]),([w3,w139,w2,w0,w1,w4,w50],[31,39,40,4,9,1,33,17,3,5,18,13,2,30,0]),([w3,w47,w2,w0,w4,w50,w165],[53,31,50,1,4,5,54,12,6,11,2,3,13,17,7,30,49,0])]
noncomputable def stop_D8:=(BL stop_G8x0)
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LL stop_B stop_W stop_I7 stop_C8x0)
noncomputable def stop_G9x0:=[([w42,w3,w2,w0,w1,w4,w50],[30,57,9,56,10,1,15,33,18,32,2,3,8,5,31]),([w166,w3,w2,w0,w1,w4,w50],[31,44,7,4,43,1,12,14,16,10,30,2,19,8,6,35,33,34]),([w3,w2,w0,w1,w4,w50,w304],[30,47,6,21,20,48,1,10,7,35,5,2,3,12,4,9,32,34,37,0]),([w3,w47,w2,w0,w4,w50],[55,9,6,7,4,1,15,34,12,31,5,10,22,16,3,30,2,36,0]),([w3,w2,w0,w1,w4,w50,w165],[42,33,41,1,15,35,4,13,3,14,32,30,2,8,34,37,0]),([w3,w2,w0,w13,w1,w4,w50],[31,58,33,9,4,1,11,8,24,32,27,26,2,7,34,36])]
noncomputable def stop_D9:=(BL stop_G9x0)
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
noncomputable def stop_G10x0:=[([w3,w2,w0,w1,w4,w50],[38,6,9,36,11,1,7,28,37,3,8,32,16,25,14,5,35,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (3674392299731299946 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 67780574379552367769227412600196312682
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨6, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨7, by omega⟩ ⟨23, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨23, by omega⟩ ⟨31, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨6, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨7, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨23, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨31, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_128107__k13

theorem PEqualNP.Outside.V_meta_128107__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674392299731299946 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674392299731299946 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128107__k13.Main.upper, PEqualNP.Outside.V_meta_128107__k13.LB.lower⟩
