import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127859__k13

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
def w0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xffff0000ffff0000ffff0000ffff0000
def w4:=0xffffffff00000000ffffffff00000000
def w5:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w6:=0x88888888888888888888888888888888
def w7:=0xffff8888ffff8888ffff8888ffff8888
def w8:=0xf000f000f000f000f000f000f000f000
def w9:=0xff000000ff000000ff000000ff000000
def w10:=0xcccccccc00000000cccccccc00000000
def w11:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w12:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w13:=0x55005500550055005500550055005500
def w14:=0x77007700770077007700770077007700
def w15:=0xcccc0000cccc0000cccc0000cccc
def w16:=0x44444444444444444444444444444444
def w17:=0xff00ff0000000000ff00ff00000000
def w18:=0xfafafafafafafafafafafafafafafafa
def w19:=0xffff888800000000ffff8888
def w20:=0xcccccccc88888888cccccccc88888888
def w21:=0xff000000ff000000ff000000ff00
def w22:=0xffffccccffff8888ffffccccffff8888
def w23:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w24:=0xfcccfcccf000f000fcccfcccf000f000
def w25:=0xfefefefefefefefefefefefefefefefe
def w26:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w27:=0xffffffff88888888ffffffff88888888
def w28:=0xffffffffffff0000ffffffffffff0000
def w29:=0xffffffffff00ff00ffffffffff00ff00
def w30:=0xff000000ff000000ff000000ff0000
def w31:=0xffffffffffff8888ffffffffffff8888
def w32:=0xcccccccc00000000cccccccc
def w33:=0xffff000000000000ffff0000
def w34:=0xffff000000000000ffff00000000
def w35:=0xcc00cccccc00cccccc00cccccc00cccc
def w36:=0xff00f000ff00f000ff00f000ff00f000
def w37:=0xffff000000000000ffff000000000000
def w38:=0x4444000044440000444400004444
def w39:=0x22222222222222222222222222222222
def w40:=0x30303030303030303030303030303030
def w41:=0x33003300330033003300330033003300
def w42:=0x77770000777700007777000077770000
def w43:=0x88ff88ff8888888888ff88ff88888888
def w44:=0xffff000088880000ffff00008888
def w45:=0x11001100110011001100110011001100
def w46:=0x50505050505050505050505050505050
def w47:=0x88ff888888ff888888ff888888ff8888
def w48:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w49:=0xffff888800000000ffff888800000000
def w50:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w51:=0x8888ffff888888888888ffff88888888
def w52:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w53:=0xcccccccccc00cc00cccccccccc00cc00
def w54:=0xff008800ffff8888ff008800ffff8888
def w55:=0xff00ff0000000000ff00ff0000000000
def w56:=0xff00ff0000000000ff00ff00
def w57:=0xf000f000f000f000f000f000f000f00
def w58:=0x30303030f0f0f0f030303030f0f0f0f0
def w59:=0x54545454545454545454545454545454
def w60:=0xfe00fe00fe00fe00fe00fe00fe00fe00
def w61:=0xffffff00ffffff00ffffff00ffffff00
def w62:=0xcccc000088880000cccc00008888
def w63:=0xff008800ff008800ff008800ff0088
def w64:=0xf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a
def w65:=0x77777777770077007777777777007700
def w66:=0x8888cccc8888cccc8888cccc8888cccc
def w67:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w68:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w69:=0xcccc8888cccc8888cccc8888cccc8888
def w70:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w71:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w72:=0x7777000000000000777700000000
def w73:=0xcccc000000000000cccc00000000
def w74:=0xcccccccccccc0000cccccccccccc
def w75:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w76:=0x54005400540054005400540054005400
def w77:=0x55550000555500005555000055550000
def w78:=0x55555555000000005555555500000000
def w79:=0x74447444700070007444744470007000
def w80:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w81:=0xaaaaaaaa00000000aaaaaaaa00000000
def w82:=0xcccccccc0000cccccccccccc0000cccc
def w83:=0xcccccccccccc8888cccccccccccc8888
def w84:=0xfeaafeaafeaafeaafeaafeaafeaafeaa
def w85:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w86:=0xfffafafafffafafafffafafafffafafa
def w87:=0xffff8888ff008800ffff8888ff008800
def w88:=0xffffccccffff0000ffffccccffff0000
def w89:=0xaaaaaaaa00000000aaaaaaaa
def w90:=0xaaaa0000aaaa0000aaaa0000aaaa
def w91:=0xf0f00000f0f00000f0f00000f0f0
def w92:=0x33330000333300003333000033330000
def w93:=0x33333030333330303333303033333030
def w94:=0x77777777000000007777777700000000
def w95:=0x88008888880088888800888888008888
def w96:=0x88888888ffff888888888888ffff8888
def w97:=0xcc00cc44cc00cc44cc00cc44cc00cc44
def w98:=0xcccccccccccc0000cccccccccccc0000
def w99:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w100:=0xff222222ff222222ff222222ff222222
def w101:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w102:=0xffff333300000000ffff333300000000
def w103:=0xffff888888888888ffff888888888888
def w104:=0xffffffff77007700ffffffff77007700
def w105:=0xffffaaaa00000000ffffaaaa
def w106:=0x7777000077000000777700007700
def w107:=0x7777ffff888800007777ffff8888
def w108:=0xffff0000aaaa0000ffff0000aaaa
def w109:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w110:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w111:=0xcccccc00cccccc00cccccc00cccccc
def w112:=0xf000f000f000f000f000f000f000f0
def w113:=0xffffff0000000000ffffff00000000
def w114:=0x3000300030003000300030003000300
def w115:=0x5000500050005000500050005000500
def w116:=0x33003000330030003300300033003000
def w117:=0x33003300770077003300330077007700
def w118:=0x33332222333322223333222233332222
def w119:=0x77777700777777007777770077777700
def w120:=0x8888cccc888888888888cccc88888888
def w121:=0x88cc888888cc888888cc888888cc8888
def w122:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w123:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w124:=0xcc00cc00cccccccccc00cc00cccccccc
def w125:=0xcccccccc00cc00cccccccccc00cc00cc
def w126:=0xcdcccdcccdcccdcccdcccdcccdcccdcc
def w127:=0xf777f000f777f000f777f000f777f000
def w128:=0xfcccfcccf888f888fcccfcccf888f888
def w129:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w130:=0xfeeefeeefeeefeeefeeefeeefeeefeee
def w131:=0xff00fc00ff00fc00ff00fc00ff00fc00
def w132:=0xff00ffff00000000ff00ffff00000000
def w133:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w134:=0xffccfcccffccfcccffccfcccffccfccc
def w135:=0xffccffccffccffccffccffccffccffcc
def w136:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w137:=0xffff0000ffffccccffff0000ffffcccc
def w138:=0xffff5500ffff5500ffff5500ffff5500
def w139:=0xffff88ffffff8888ffff88ffffff8888
def w140:=0xffffbbbb00000000ffffbbbb00000000
def w141:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w142:=0xffffff88ffffff88ffffff88ffffff88
def w143:=0xffffffff55005500ffffffff55005500
def w144:=0xcccc000000000000cccc
def w145:=0xffaaffaa00000000ffaaffaa
def w146:=0xffffff0000000000ffffff00
def w147:=0x4444cccccccc00004444cccccccc
def w148:=0x5500000055000000550000005500
def w149:=0x88cc000088cc000088cc000088cc
def w150:=0xfcfc0000fcfc0000fcfc0000fcfc
def w151:=0xffff000077000000ffff00007700
def w152:=0xffffffff00000000ffffffff0000
def w153:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w154:=0xcc00cccccccccc00cc00cccccccccc
def w155:=0xff00aa00ff00aa00ff00aa00ff00aa
def w156:=0xff00ffff00ff0000ff00ffff00ff00
def w157:=0x1000100010001000100010001000100
def w158:=0x8880ccc08880ccc08880ccc08880ccc
def w159:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w160:=0xf0202020f0202020f0202020f020202
def w161:=0xf0f00000f0f00000f0f00000f0f0000
def w162:=0x10101010101010101010101010101010
def w163:=0x11111010111110101111101011111010
def w164:=0x33002200330022003300220033002200
def w165:=0x33007700330077003300770033007700
def w166:=0x33330000ffff888833330000ffff8888
def w167:=0x3333ffff000000003333ffff00000000
def w168:=0x33ff33ff0000000033ff33ff00000000
def w169:=0x44004444440044444400444444004444
def w170:=0x44444444888888884444444488888888
def w171:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w172:=0x50f050f050f050f050f050f050f050f0
def w173:=0x55505050555050505550505055505050
def w174:=0x55555555aaaaaaaa55555555aaaaaaaa
def w175:=0x5555ffff000000005555ffff00000000
def w176:=0x55ff55ff0000000055ff55ff00000000
def w177:=0x5f005f005f005f005f005f005f005f00
def w178:=0x70707070707070707070707070707070
def w179:=0x8080f0f08080f0f08080f0f08080f0f0
def w180:=0x88888888cccccccc88888888cccccccc
def w181:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w182:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w183:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w184:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w185:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w186:=0xaaaaffff00000000aaaaffff00000000
def w187:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w188:=0xaaff8888aaff8888aaff8888aaff8888
def w189:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w190:=0xaaffaaff00000000aaffaaff00000000
def w191:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w192:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w193:=0xcc00cc0088008800cc00cc0088008800
def w194:=0xcc00cf00cc00cf00cc00cf00cc00cf00
def w195:=0xcc00dd00cc00dd00cc00dd00cc00dd00
def w196:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w197:=0xcccc0000cccc0000cccc0000cccc0000
def w198:=0xcccc0000cccccccccccc0000cccccccc
def w199:=0xcccccc00cccccc00cccccc00cccccc00
def w200:=0xcccccccc00004444cccccccc00004444
def w201:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w202:=0xcececececececececececececececece
def w203:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w204:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w205:=0xeeeefefeeeeefefeeeeefefeeeeefefe
def w206:=0xf0f00000f0f00000f0f00000f0f00000
def w207:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w208:=0xf1f0f1f0f1f0f1f0f1f0f1f0f1f0f1f0
def w209:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w210:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w211:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w212:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w213:=0xfcfca8a8fcfca8a8fcfca8a8fcfca8a8
def w214:=0xff000300ff000300ff000300ff000300
def w215:=0xff00ee00ff00ee00ff00ee00ff00ee00
def w216:=0xff00fa00ff00fa00ff00fa00ff00fa00
def w217:=0xff33ff3300000000ff33ff3300000000
def w218:=0xff55ff5500000000ff55ff5500000000
def w219:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w220:=0xffaafaaaffaafaaaffaafaaaffaafaaa
def w221:=0xffaaffaa00000000ffaaffaa00000000
def w222:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w223:=0xffcceeccffcceeccffcceeccffcceecc
def w224:=0xfff2f2f2fff2f2f2fff2f2f2fff2f2f2
def w225:=0xffff0000ffffaaaaffff0000ffffaaaa
def w226:=0xffff0000ffffff00ffff0000ffffff00
def w227:=0xffff555500000000ffff555500000000
def w228:=0xffff5555ffff0000ffff5555ffff0000
def w229:=0xffff7700ffff7700ffff7700ffff7700
def w230:=0xffffaa00ffffaa00ffffaa00ffffaa00
def w231:=0xffffaaaa00000000ffffaaaa00000000
def w232:=0xffffaaaaffff0000ffffaaaaffff0000
def w233:=0xffffbbbb88888888ffffbbbb88888888
def w234:=0xffffcc00ffff8800ffffcc00ffff8800
def w235:=0xffffccccffffccccffffccccffffcccc
def w236:=0xffffeeeeffffeeeeffffeeeeffffeeee
def w237:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w238:=0xffffff0000000000ffffff0000000000
def w239:=0xffffff00ffff0000ffffff00ffff0000
def w240:=0xffffffff0000aaaaffffffff0000aaaa
def w241:=0xffffffff0000ccccffffffff0000cccc
def w242:=0xffffffff00aa00aaffffffff00aa00aa
def w243:=0xffffffff00cc00ccffffffff00cc00cc
def w244:=0xffffffff00ff0000ffffffff00ff0000
def w245:=0xffffffff55550000ffffffff55550000
def w246:=0xffffffffaa00aa00ffffffffaa00aa00
def w247:=0xffffffffaaaa0000ffffffffaaaa0000
def w248:=0xffffffffcc00cc00ffffffffcc00cc00
def w249:=0xffffffffcccc0000ffffffffcccc0000
def w250:=0xffffffffcccc8888ffffffffcccc8888
def w251:=0xffffffffff000000ffffffffff000000
def s1_T : Nat := 0x28282828282828282828282828282828
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,8,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (5,4)) (RL (5,2))) (RN (RL (3,1)) (RL (5,1)))) (RN (RN (RL (3,2)) (RL (3,4))) (RN (RL (5,7)) (RL (3,7))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w6,w67],[1,4,2]),([w75,w39],[1,3])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w67,w5,w2],[3,4,1,2,0]),([w75,w5,w2],[4,3,2,1,0]),([w6,w5,w1],[3,4,1,2,5,0]),([w39,w5,w1],[3,4,2,1,6,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w5,w2,w1],[1,2,3,7,4,8,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,9,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w12,w1],[1,3])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w12,w1],[1,3,2,5]),([w2,w12,w1],[2,6,4]),([w5,w12,w1],[2,5,1]),([w39,w2,w1],[6,2,1,3,0]),([w16,w5,w1],[4,7,1,3,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w5,w2,w1],[1,4,2,3,7,8,9,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,8,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w99,w1],[1,2]),([w2,w203],[1,6])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w67,w2,w1],[1,4,3]),([w46,w2,w1],[1,4,2,7,0]),([w2,w12,w1],[3,5,1,6,2,0]),([w39,w2,w1],[7,3,1])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w5,w2,w1],[2,5,4,8,3,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x2ec02ec02ec02ec02ec02ec02ec02ec
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=1) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s4_t : Tabs := (3,6,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (5,4)) (RL (5,1))) (RL (6,4))) (RN (RN (RL (9,8)) (RL (9,13))) (RL (9,11)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D4 : BTree StP := BL []
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := levelEmpty
noncomputable def s4_G5x0:=[([w5,w2,w1,w0],[1,9,3,4,8,7,2,5,6])]
noncomputable def s4_D5:=(BL s4_G5x0)
theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 5 (rfl)
def s5_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,7,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0:=[([w202,w1],[1,3]),([w2,w209],[1,3,2])]
noncomputable def s5_D1:=(BL s5_G1x0)
theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := rfl
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0:=[([w75,w2,w1],[2,3,1,5,0]),([w2,w1,w18],[2,3,4]),([w2,w12,w1],[4,5,2]),([w39,w2,w1],[4,5,3,1,0])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w5,w2,w1],[1,2,6,4,7,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0xbebebebebebebebebebebebebebebebe
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,7,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (5,6)) (RL (2,6)))) (RN (RN (RL (2,0)) (RL (7,6))) (RL (4,6)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0:=[([w16,w18],[1,3,2]),([w46,w12],[1,3,5])]
noncomputable def s6_D1:=(BL s6_G1x0)
theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := rfl
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0:=[([w5,w2,w18],[2,4,3,1,0]),([w46,w5,w2],[2,4,6,1,0]),([w5,w12,w1],[5,1,3,4,2,0]),([w16,w5,w1],[5,3,2,4,1,0])]
noncomputable def s6_D2:=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0:=[([w5,w2,w1],[1,6,2,5,4,7,0])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0x3de03de03de03de03de03de03de03de
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,0,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s2_B s2_L rfl,mkSlice (w:=0) s7_B s2_B s2_L rfl,mkSlice (w:=0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s7_t : Tabs := (3,8,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (1,0)) (RL (7,5))) (RN (RL (4,5)) (RL (4,12)))) (RN (RN (RL (2,0)) (RL (8,10))) (RN (RL (3,10)) (RL (8,0))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D4 : BTree StP := BL []
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := levelEmpty
noncomputable def s7_G5x0:=[([w5,w2,w1,w0],[1,2,7,9,10,11,5,3,8,4,6])]
noncomputable def s7_D5:=(BL s7_G5x0)
theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,8,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0:=[([w5,w68],[1,3,2])]
noncomputable def s8_D1:=(BL s8_G1x0)
theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := rfl
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0:=[([w5,w68,w1],[1,6,3,2,5]),([w159,w5,w2],[1,4,0]),([w40,w5,w1],[1,6,0]),([w5,w68],[1,8,2,3]),([w5,w68,w2],[1,4,7,5,2])]
noncomputable def s8_D2:=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0:=[([w5,w2,w1],[1,2,5,4,6,3,7,0])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0xaefaaefaaefaaefaaefaaefaaefaaefa
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s3_B s3_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w5,w2,w1,w0],[1])]
noncomputable def s9_D4:=(BL s9_G4x0)
theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 5 (rfl)
def s10_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,8,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D0 : BTree StP := BL []
theorem s10_I0 : LevelNT true s10_T 0 s10_D0 := levelEmpty
noncomputable def s10_G1x0:=[([w204,w1],[1,2]),([w5,w192],[1,3,2])]
noncomputable def s10_D1:=(BL s10_G1x0)
theorem s10_C1x0 : K true s10_T s10_t 0 s10_D0 s10_G1x0 = true := rfl
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := (LL s10_B s10_W s10_I0 s10_C1x0)
noncomputable def s10_G2x0:=[([w5,w68,w1],[1,2,3,4,6,0]),([w40,w5,w1],[1,5,3]),([w5,w12,w1],[3,4,1]),([w16,w5,w1],[3,4,7,2,0])]
noncomputable def s10_D2:=(BL s10_G2x0)
set_option maxHeartbeats 0 in theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := rfl
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
noncomputable def s10_G3x0:=[([w5,w2,w1],[1,2,4,6,8,5,0])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 63 (rfl)
def s11_T : Nat := 0x1aea1aea1aea1aea1aea1aea1aea1aea
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,1,3]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s1_B s1_L rfl,mkSlice (w:=0) s11_B s8_B s8_L rfl,mkSlice (w:=4) s11_B s2_B s2_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s11_t : Tabs := (3,7,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (1,2)) (RL (12,8)))) (RN (RN (RL (6,4)) (RL (12,14))) (RL (9,8)))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D4 : BTree StP := BL []
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := levelEmpty
noncomputable def s11_G5x0:=[([w5,w2,w1,w0],[1,10,9,8,5,2,4,6,7,3])]
noncomputable def s11_D5:=(BL s11_G5x0)
theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 5 (rfl)
def s12_T : Nat := 0xaba0aba0aba0aba0aba0aba0aba0aba
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,8,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (1,0)) (RL (11,15))) (RN (RL (4,0)) (RL (7,13)))) (RN (RN (RL (1,2)) (RL (4,6))) (RN (RL (9,8)) (RL (4,12))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w5,w2,w1,w0],[1,3,5,6,4,2,7,8])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 5 (rfl)
def s13_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  intro s hs; cases hs
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,4,s13_C.map (mkCut true s13_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D1 : BTree StP := BL []
theorem s13_I1 : LevelNT true s13_T 1 s13_D1 := levelEmpty
noncomputable def s13_G2x0:=[([w5,w2,w1],[1,2,4,3])]
noncomputable def s13_D2:=(BL s13_G2x0)
theorem s13_C2x0 : K true s13_T s13_t 1 s13_D1 s13_G2x0 = true := rfl
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := (LL s13_B s13_W s13_I1 s13_C2x0)
theorem s13_L : LowN true s13_R s13_T 3 := lowSearchT s13_B s13_I2 63 (rfl)
def s14_T : Nat := 0x3cedece03cedece03cedece03cedece
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,4,12),(4,8,24)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x11111111111111111111111111111111,4,[3,2,4]),(0x33333333333333333333333333333333,6,[3,0,4,2]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4]),(0x5050505050505050505050505050505,4,[1,3,4]),(0xf000f000f000f000f000f000f000f00,4,[0,1,4]),(0x3333000033330000333300003333,4,[3,0,2]),(0xff000000ff000000ff000000ff00,4,[1,0,2]),(0x55005500550055005500550055005500,4,[1,2,4]),(0xffff0000ffff0000ffff0000ffff,5,[1,3,0,2]),(0x55550000555500005555000055550000,4,[1,2,3]),(0x33003300330033003300330033003300,4,[0,4,2]),(0x55555555555555555555555555555555,6,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[1,0,3,4]),(0x50505050505050505050505050505050,3,[1,3,4])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s1_B s1_L rfl,mkSlice (w:=0) s14_B s4_B s4_L rfl,mkSlice (w:=16) s14_B s5_B s5_L rfl,mkSlice (w:=8) s14_B s7_B s7_L rfl,mkSlice (w:=0) s14_B s8_B s8_L rfl,mkSlice (w:=8) s14_B s5_B s5_L rfl,mkSlice (w:=0) s14_B s3_B s3_L rfl,mkSlice (w:=8) s14_B s6_B s6_L rfl,mkSlice (w:=8) s14_B s2_B s2_L rfl,mkSlice (w:=0) s14_B s9_B s9_L rfl,mkSlice (w:=16) s14_B s10_B s10_L rfl,mkSlice (w:=8) s14_B s2_B s2_L rfl,mkSlice (w:=0) s14_B s11_B s11_L rfl,mkSlice (w:=4) s14_B s12_B s12_L rfl,mkSlice (w:=4) s14_B s13_B s13_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(2,0,1)]))) (RL (9,[]))) (RN (RN (RL (13,[])) (RL (9,[(1,0,2)]))) (RL (0,[(0,0,2)])))) (RN (RN (RN (RL (4,[])) (RL (3,[(1,0,3),(1,1,2)]))) (RL (5,[(1,0,1)]))) (RN (RL (6,[(0,0,2)])) (RL (0,[(2,0,2)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (2,[(2,0,1),(1,3,2)]))) (RL (6,[(2,0,1)]))) (RN (RL (7,[])) (RL (10,[(1,0,1)])))) (RN (RN (RN (RL (0,[])) (RL (1,[(0,0,3)]))) (RL (3,[(1,0,1)]))) (RN (RL (8,[(1,0,1)])) (RL (7,[(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(2,0,3)]))) (RL (2,[(1,0,1)]))) (RN (RL (14,[])) (RL (11,[(1,0,1)])))) (RN (RN (RN (RL (11,[])) (RL (0,[(0,0,1)]))) (RL (5,[(1,0,2)]))) (RN (RL (1,[])) (RL (7,[(1,0,1)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(0,0,1),(0,0,2)]))) (RL (12,[]))) (RN (RL (4,[(0,1,2)])) (RL (2,[(1,0,2)])))) (RN (RN (RN (RL (5,[])) (RL (3,[(1,1,3),(1,4,0)]))) (RL (4,[(2,1,2)]))) (RN (RL (3,[])) (RL (1,[(2,0,2)])))))))
def s14_t : Tabs := (41,47,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RN (RN (RL (12,13)) (RL (25,21))) (RL (19,26))) (RN (RN (RL (24,8)) (RL (18,26))) (RL (17,5)))) (RN (RN (RN (RL (6,4)) (RL (9,5))) (RL (1,4))) (RN (RN (RL (12,28)) (RL (1,21))) (RL (25,28))))) (RN (RN (RN (RN (RL (1,0)) (RL (24,29))) (RL (17,16))) (RN (RN (RL (24,16)) (RL (14,30))) (RL (9,13)))) (RN (RN (RN (RL (19,27)) (RL (25,29))) (RL (11,13))) (RN (RN (RL (25,26)) (RL (22,20))) (RL (23,31)))))) (RN (RN (RN (RN (RN (RL (1,5)) (RL (15,13))) (RL (7,5))) (RN (RN (RL (11,27)) (RL (24,26))) (RL (10,8)))) (RN (RN (RN (RL (6,5)) (RL (14,13))) (RL (24,28))) (RN (RN (RL (25,27)) (RL (15,31))) (RL (9,8))))) (RN (RN (RN (RN (RL (12,4)) (RL (18,20))) (RL (17,21))) (RN (RN (RL (12,8)) (RL (12,0))) (RL (15,30)))) (RN (RN (RN (RL (2,0)) (RL (1,8))) (RL (18,16))) (RN (RL (11,26)) (RL (23,30))))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D3 : BTree StP := BL []
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := levelEmpty
noncomputable def s14_G4x0:=[([w64,w13,w2,w1,w9],[14,1,6,59,21,26,12,17,58,57]),([w126,w12,w1,w0,w3],[6,3,15,16,1,2,17,4,9,25,61]),([w160,w2,w1,w0,w100],[15,5,4,59,2,82,56])]
noncomputable def s14_G4x1:=[([w5,w2,w11,w60,w9],[3,10,9,1,5,23,37,8,53,48]),([w2,w1,w9,w216,w26],[8,2,15,29,1,48,5,49]),([w45,w2,w1,w18,w9],[32,9,1,8,6,49,51]),([w2,w1,w9,w26,w220],[8,2,15,29,59,5,1,12]),([w13,w2,w18,w11,w9],[1,7,9,6,21,59,62]),([w76,w5,w2,w1,w9],[8,7,3,5,9,49,1,53,6,21,35,57]),([w13,w2,w11,w25,w9],[1,7,9,62,6,21,3,14,59]),([w64,w2,w8,w9,w26],[8,15,12,28,17,34,1,59,48]),([w13,w2,w1,w9,w86],[8,1,21,14,22,26,13,17,6,12,48,63,52]),([w5,w2,w11,w84,w9],[7,9,1,5,2,18,29,3,8,53,48])]
noncomputable def s14_G4x2:=[([w2,w12,w1,w130,w9],[17,2,9,59,6,1,12,33]),([w76,w5,w2,w11,w9],[7,9,3,5,1,6,21,35,8,49,50,51]),([w2,w12,w1,w60,w9],[16,9,15,6,3,1,37,12,13,8]),([w13,w2,w1,w25,w9],[1,13,6,9,14,62,21,3,17,8,12]),([w5,w2,w1,w60,w9],[3,8,9,1,14,5,37,12,56,16]),([w5,w2,w1,w84,w9],[8,2,14,9,1,29,3,17,57,5,12,63]),([w2,w1,w0,w100,w224],[8,4,15,2,1,5,29,21,12,32,48,51,52]),([w45,w2,w1,w25,w9],[17,9,21,1,29,3,6,15,8,12,33,62,51])]
noncomputable def s14_D4:=(BN (BL s14_G4x0) (BN (BL s14_G4x1) (BL s14_G4x2)))
set_option maxHeartbeats 0 in theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x1 : K true s14_T s14_t 3 s14_D3 s14_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x2 : K true s14_T s14_t 3 s14_D3 s14_G4x2 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LN (LL s14_B s14_W s14_I3 s14_C4x0) (LN (LL s14_B s14_W s14_I3 s14_C4x1) (LL s14_B s14_W s14_I3 s14_C4x2)))
noncomputable def s14_G5x0:=[([w45,w2,w1,w18,w0,w3],[9,6,21,3,32,1,24,51,25,16,52,54,48,0]),([w123,w2,w1,w18,w0,w3],[4,5,11,26,2,48,64,52,56,54]),([w13,w5,w2,w1,w9,w70],[26,4,3,5,31,39,13,22,58,6,48,51,52,0]),([w13,w2,w18,w11,w0,w3],[10,3,6,21,62,52,7,54,48,0]),([w76,w5,w2,w1,w0,w3],[8,2,9,3,14,11,57,1,35,30,19,52,61,64,48,0]),([w5,w195,w2,w1,w0,w3],[3,8,12,20,26,73,6,19,4,5,24,11,58,48,66]),([w5,w194,w2,w1,w0,w3],[30,8,13,2,3,26,11,4,6,1,16,7,5,24,20,61,56,48]),([w13,w2,w1,w18,w9,w3],[8,1,21,14,7,48,51,6,33,58,49,52]),([w13,w5,w2,w1,w48,w3],[8,10,7,9,62,57,55,6,21,53]),([w64,w5,w2,w1,w9,w0],[14,5,1,12,4,69,2,57,7,49,59,0]),([w163,w2,w12,w1,w0,w3],[17,4,2,22,48,6,3,15,54]),([w2,w12,w1,w36,w3],[60,17,22,1,3,15,6,48,2,54])]
noncomputable def s14_G5x1:=[([w157,w2,w12,w1,w0,w3],[16,2,9,17,4,30,12,11,8,15,6,3,1,25,0]),([w2,w12,w205,w1,w0,w3],[4,2,17,48,6,1,11,52,54]),([w5,w2,w126,w1,w0,w3],[3,9,4,7,26,56,10,55,48,64,0]),([w99,w12,w1,w0,w3],[68,6,11,9,16,2,4,54,15,3,20,49]),([w118,w12,w1,w0,w3],[65,4,5,6,12,28,2,17,11,26,50,16,51]),([w164,w5,w2,w1,w0,w3],[3,12,8,4,7,20,19,24,52,64,14,11,6,5,56]),([w41,w5,w2,w1,w85,w3],[3,12,7,4,5,20,24,51,48,40,6,16,27,61]),([w116,w5,w2,w1,w0,w3],[1,13,2,22,8,3,26,14,4,6,16,5,24,7,60,52]),([w41,w5,w2,w1,w36,w3],[1,7,19,8,58,5,24,49,6,25,56,61,55]),([w116,w5,w2,w1,w36,w3],[1,22,19,2,8,7,24,60,14,6,5,48]),([w115,w2,w12,w1,w0,w3],[28,9,4,6,3,1,52,32,61,55,51,0])]
noncomputable def s14_G5x2:=[([w13,w2,w11,w25,w0,w3],[10,9,7,1,62,6,21,3,52,0]),([w13,w5,w2,w48,w11,w3],[10,9,5,7,62,2,6,53,55]),([w5,w2,w11,w84,w0,w3],[7,10,11,9,1,2,5,38,29,3,8,52,53,0]),([w13,w5,w2,w1,w11,w9],[7,9,4,3,5,55,62,6,57,53,0]),([w5,w2,w11,w85,w0,w3],[3,5,12,4,49,23,27,50,40,2,54]),([w5,w2,w11,w131,w0,w3],[3,23,2,22,5,1,49,60]),([w5,w2,w11,w214,w0,w3],[3,5,2,4,49,30,23,55,44,50,48]),([w5,w2,w11,w36,w0,w3],[3,5,2,1,49,55,6,23,60,53]),([w5,w2,w11,w60,w0,w3],[3,10,9,1,5,23,2,27,8,11,57,0])]
noncomputable def s14_G5x3:=[([w45,w2,w1,w25,w0,w3],[9,21,16,17,1,6,15,3,8,37,25,52,54,62,51,0]),([w2,w12,w1,w130,w0,w3],[11,16,2,17,9,52,6,1,37,25,54,0]),([w5,w2,w1,w48,w11,w9],[1,10,9,3,5,53,6,55,57]),([w2,w12,w1,w60,w0,w3],[16,2,15,6,3,1,27,9,8,25,17,11,0]),([w13,w2,w1,w25,w0,w3],[6,21,3,62,14,52,1,16,25,7,48,54,0]),([w5,w2,w1,w60,w0,w3],[3,8,9,2,14,1,27,56,16,11,48,64,0]),([w2,w1,w18,w0,w26,w3],[8,4,2,48,5,51,64,6,17,52,56,54]),([w5,w2,w1,w9,w36,w70],[3,8,14,1,58,5,28,49,57]),([w5,w2,w1,w84,w0,w3],[2,7,8,9,11,1,57,15,29,3,16,24,52,61,48,64,0])]
noncomputable def s14_G5x4:=[([w2,w12,w1,w215,w0,w3],[12,16,15,6,3,4,27,65,8,40,25,50,54]),([w2,w12,w1,w36,w0,w3],[2,22,15,6,1,3,48,60]),([w2,w12,w1,w85,w0,w3],[12,15,6,3,4,48,27,50,2,54,58]),([w2,w1,w0,w26,w86,w3],[8,17,16,15,4,2,1,5,21,12,25,48,58,52,57]),([w5,w2,w1,w0,w223,w3],[3,12,4,7,42,34,20,19,50,8,54,56,52]),([w5,w2,w1,w36,w134,w3],[3,22,2,42,1,34,7,19,60,8,48]),([w5,w2,w1,w0,w134,w3],[3,13,2,7,42,1,10,60,15,23,8,37,63,48])]
noncomputable def s14_G5x5:=[([w76,w5,w2,w11,w0,w3],[10,3,5,7,11,9,1,6,21,35,8,50,49,51,57,0]),([w5,w2,w11,w131,w3],[60,57,7,22,23,3,1,49,5]),([w5,w2,w11,w36,w3],[60,57,7,22,34,3,1,49,5]),([w64,w2,w1,w9,w0,w26],[15,5,4,12,28,16,1,75,2,69,57,0]),([w2,w11,w25,w0,w3,w23],[17,16,11,5,2,4,52,6,29,21,56,54,50,49])]
noncomputable def s14_G5x6:=[([w40,w13,w5,w2,w9],[66,22,2,7,26,14,55,54,5]),([w59,w5,w2,w11,w9,w0],[9,4,18,10,5,3,2,1,35,30,14,23,27,11,57,53,48,0]),([w173,w5,w2,w1,w9,w0],[5,2,22,3,26,10,13,30,1,18,7,53,48]),([w64,w2,w1,w0,w26,w3],[15,5,4,17,28,69,2,57]),([w93,w12,w1,w0,w3],[65,4,17,13,16,22,3,6,1,20,51,50]),([w21,w5,w2,w11,w25,w0],[10,9,7,11,1,2,4,6,5,21,3,14,71])]
noncomputable def s14_G5x7:=[([w2,w12,w8,w1,w9],[65,13,17,60,1,38,51,4,2,83,0]),([w2,w1,w18,w9,w0,w26],[8,14,2,1,29,59,28,4,5,48]),([w41,w5,w2,w1,w18,w9],[7,13,4,5,8,1,2,9,55,6,59,51,0]),([w2,w1,w9,w0,w26,w86],[8,15,2,4,29,1,59,5,21,12,17,75,0]),([w13,w2,w1,w18,w9],[59,6,1,7,21,14,51,39,54,49,53,58,0])]
noncomputable def s14_G5x8:=[([w2,w12,w1,w25,w9,w0],[16,4,13,2,15,6,1,9,5,21,12,27,17,59,51,0]),([w2,w12,w1,w208,w0,w3],[16,17,4,13,15,6,3,1,8,2]),([w45,w2,w12,w1,w9],[2,17,13,12,66,51,4,6,15,3,65,72,0]),([w5,w2,w1,w25,w9,w0],[5,14,1,2,4,9,21,3,16,8,12,56,27,11,63,0]),([w45,w5,w2,w1,w9],[66,2,12,7,13,5,51,4,8,6,3,53,49,0]),([w21,w5,w2,w18,w11,w0],[1,10,9,11,7,5,2,71,4,6,49]),([w21,w59,w5,w2,w1,w0],[18,2,30,10,11,41,5,3,4,1,35,14,33,48,58,54,56,53]),([w13,w2,w12,w1,w9],[72,2,7,6,51,14,13,66,4,65,55,0]),([w21,w2,w12,w1,w18,w0],[28,11,32,2,6,1,71,4,54,48])]
noncomputable def s14_G5x9:=[([w5,w2,w48,w11,w9],[60,3,1,10,9,18,62,2,23,5,55,0]),([w13,w5,w2,w11,w9],[62,7,9,66,2,5,4,6,3,55,0]),([w5,w2,w11,w25,w9,w0],[4,10,9,1,5,2,23,21,3,14,27,11,59,53,0]),([w5,w2,w8,w11,w9],[59,7,9,1,60,3,6,23,53,56]),([w21,w59,w5,w2,w11,w0],[9,11,10,41,30,18,5,3,4,1,2,35,14,57,48])]
noncomputable def s14_G5x10:=[([w5,w2,w213,w11,w0,w3],[3,7,4,18,12,49,57,21,11,50]),([w21,w2,w12,w1,w25,w0],[16,11,9,17,27,2,4,5,6,15,21,1,12,71]),([w21,w5,w2,w1,w25,w0],[1,10,7,5,2,11,14,4,21,3,8,12,33,54,56,48,58]),([w2,w1,w0,w100],[50,51,2,5,15,12,4,59,56,48,0]),([w5,w2,w1,w9,w0,w86],[8,14,2,22,1,4,16,13,3,5,12,7,52,48,63,0]),([w93,w5,w11,w0,w3],[57,7,4,8,1,5,49,3,26,50,53]),([w2,w8,w1,w9,w26],[59,34,60,1,28,8,15,4,2,58,0]),([w148,w2,w1,w9,w26],[26,12,15,29,66,75,51,5]),([w5,w2,w1,w9,w36],[60,48,14,5,1,3,49,28,56])]
noncomputable def s14_G5x11:=[([w2,w12,w1,w18,w9,w0],[2,6,1,14,59,28,4,48,54,0]),([w5,w2,w1,w129,w9],[59,60,7,1,3,9,34,33]),([w5,w2,w18,w11,w9,w0],[5,2,1,4,10,9,59,6,55,49,0]),([w13,w2,w1,w9,w26],[66,22,8,51,14,12,2,5,31,59,4,0]),([w59,w5,w2,w1,w9,w0],[18,2,9,4,3,5,14,1,57,35,10,30,27,11,53,48,0]),([w5,w2,w1,w48,w9],[60,18,1,3,10,9,8,55,2,62,57,0]),([w5,w2,w8,w9,w70],[60,3,8,1,34,33,39,4,2,49,14,57,51,58])]
noncomputable def s14_D5:=(BN (BN (BN (BN (BL s14_G5x0) (BL s14_G5x1)) (BL s14_G5x2)) (BN (BN (BL s14_G5x3) (BL s14_G5x4)) (BL s14_G5x5))) (BN (BN (BL s14_G5x6) (BN (BL s14_G5x7) (BL s14_G5x8))) (BN (BL s14_G5x9) (BN (BL s14_G5x10) (BL s14_G5x11)))))
set_option maxHeartbeats 0 in theorem s14_C5x0 : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x1 : K true s14_T s14_t 4 s14_D4 s14_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x2 : K true s14_T s14_t 4 s14_D4 s14_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x3 : K true s14_T s14_t 4 s14_D4 s14_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x4 : K true s14_T s14_t 4 s14_D4 s14_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x5 : K true s14_T s14_t 4 s14_D4 s14_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x6 : K true s14_T s14_t 4 s14_D4 s14_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x7 : K true s14_T s14_t 4 s14_D4 s14_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x8 : K true s14_T s14_t 4 s14_D4 s14_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x9 : K true s14_T s14_t 4 s14_D4 s14_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x10 : K true s14_T s14_t 4 s14_D4 s14_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x11 : K true s14_T s14_t 4 s14_D4 s14_G5x11 = true := rfl
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LN (LN (LN (LN (LL s14_B s14_W s14_I4 s14_C5x0) (LL s14_B s14_W s14_I4 s14_C5x1)) (LL s14_B s14_W s14_I4 s14_C5x2)) (LN (LN (LL s14_B s14_W s14_I4 s14_C5x3) (LL s14_B s14_W s14_I4 s14_C5x4)) (LL s14_B s14_W s14_I4 s14_C5x5))) (LN (LN (LL s14_B s14_W s14_I4 s14_C5x6) (LN (LL s14_B s14_W s14_I4 s14_C5x7) (LL s14_B s14_W s14_I4 s14_C5x8))) (LN (LL s14_B s14_W s14_I4 s14_C5x9) (LN (LL s14_B s14_W s14_I4 s14_C5x10) (LL s14_B s14_W s14_I4 s14_C5x11)))))
noncomputable def s14_G6x0:=[([w41,w5,w2,w1,w18,w0,w3],[10,1,2,9,7,5,8,41,51,52,56,6,25,54,55,0]),([w13,w2,w1,w18,w0,w3],[51,8,10,52,21,7,1,6,24,54,25,48,58,0]),([w2,w12,w8,w1,w0,w3],[68,13,16,17,38,1,2,65,86,85,3,51,4,37,0]),([w21,w2,w12,w1,w0,w3],[77,2,48,6,3,15,12,11,32,1,50,51]),([w2,w1,w212,w0,w3],[52,50,5,2,58,49,6,25,3,67]),([w5,w2,w1,w36,w3],[48,2,5,14,49,3,7,13,22,60,1,43,64,0])]
noncomputable def s14_G6x1:=[([w57,w2,w12,w1,w0,w3],[68,13,6,3,16,2,32,4,15,81,65,51,1,44,20,80,50,0]),([w91,w2,w12,w1,w0,w3],[68,50,17,4,6,1,48,13,20,22,54,0]),([w2,w12,w1,w18,w0,w3],[54,32,28,52,6,1,4,2,48,51,50,0]),([w57,w39,w2,w1,w0,w3],[52,53,3,5,13,16,26,20,4,32,6,24,2,55,50,48,49,56]),([w46,w5,w2,w11,w0,w3],[57,18,55,3,49,2,54,4,56]),([w114,w5,w2,w1,w0,w3],[57,53,3,8,2,4,7,30,19,24,55,11,6,48,64,56]),([w5,w123,w2,w1,w0,w3],[48,2,58,18,4,19,12,11,8,54,52,56,0]),([w5,w2,w201,w1,w0,w3],[50,52,55,1,5,4,3,11,49,6,48])]
noncomputable def s14_G6x2:=[([w162,w2,w12,w1,w0,w3],[68,13,4,65,54,6,3,1,2,52,0]),([w45,w2,w12,w1,w0,w3],[2,16,13,12,17,54,6,15,70,3,20,65,51,19,32,66,0]),([w2,w12,w1,w0,w3,w236],[65,4,2,17,54,16,12,6,24,15,19,25,50,87,51,0]),([w45,w5,w2,w1,w0,w3],[54,10,2,7,12,13,5,3,24,53,20,6,19,31,66,51,52,56,48,0]),([w5,w2,w18,w11,w0,w3],[54,7,10,2,56,52,1,4,5,49,6,55,51,48,0]),([w5,w2,w99,w1,w0,w3],[57,55,3,11,5,54,49,2,4,56,64,0]),([w5,w2,w11,w0,w3,w23],[50,7,2,12,4,18,49,19,5,11,84,54,56,0]),([w118,w5,w2,w1,w0,w3],[54,49,4,2,19,5,11,12,26,50,17,73,48,0]),([w59,w5,w2,w1,w0,w3],[57,14,11,9,2,18,30,19,54,4,52,56,63,64,48,0])]
noncomputable def s14_G6x3:=[([w13,w2,w12,w1,w0,w3],[54,51,2,6,3,14,31,13,9,19,16,48,52,50,66,0]),([w57,w5,w2,w12,w1,w0,w3],[10,18,2,31,4,51,68,56,25,53,52,50,48,58,49,0]),([w115,w5,w2,w1,w0,w3],[55,8,9,10,56,3,7,4,26,19,24,51,6,61,52,48,64,0]),([w13,w5,w2,w1,w9,w3],[66,51,8,7,2,48,19,5,4,6,33,55,54,57,0])]
noncomputable def s14_G6x4:=[([w5,w2,w1,w11,w9,w0],[53,3,10,1,4,9,50,18,55,5,62,56,49,0]),([w21,w5,w2,w1,w11,w0],[49,1,31,11,53,10,3,9,18,5,62,56,50,0]),([w40,w13,w5,w2,w0,w3],[52,53,10,2,14,9,26,7,19,66,51,5,8,48,49,0]),([w5,w2,w11,w25,w0,w3],[57,9,11,23,1,36,54,2,4,3,7,16,27,20,52,53,50,49,0]),([w150,w5,w2,w11,w0,w3],[74,4,1,23,3,50,11,5,20,22,49,53,56,0])]
noncomputable def s14_G6x5:=[([w5,w2,w1,w18,w9,w0,w3],[5,14,1,2,4,59,48,56,49,51,64,0]),([w41,w5,w2,w1,w0,w3,w23],[2,19,18,12,7,8,73,50,20,24,48,51,0]),([w5,w2,w1,w129,w0,w3],[53,52,10,7,49,1,11,3,2,9,38,23,25,0]),([w5,w2,w1,w9,w0,w71],[49,50,5,1,3,14,48,58,28,8,25,56,55,0]),([w5,w2,w1,w9,w0,w70],[50,55,18,1,3,4,8,46,13,39,22,48,49,0]),([w5,w2,w1,w48,w0,w3],[53,3,10,18,2,1,9,24,11,20,55,19,57,60,48,62,0])]
noncomputable def s14_G6x6:=[([w2,w12,w1,w25,w0,w3],[17,16,54,2,4,6,15,11,9,20,52,1,27,13,65,51,88,0]),([w5,w2,w1,w25,w0,w3],[52,7,9,4,56,14,5,1,11,54,2,3,16,65,63,64,0]),([w2,w1,w0,w26,w3],[50,17,58,15,2,5,12,28,4,16,69,56,51,0]),([w5,w2,w1,w0,w26,w3],[48,2,18,50,12,7,8,4,69,16,51,56,0]),([w5,w2,w1,w85,w0,w3],[58,49,5,14,4,12,27,3,48,61,0]),([w5,w2,w1,w36,w0,w3],[58,48,5,14,3,2,1,49,60,55,0]),([w2,w12,w1,w0,w3,w23],[65,4,54,2,18,17,12,51,19,50,48,0])]
noncomputable def s14_G6x7:=[([w5,w2,w48,w11,w0,w3],[53,3,10,9,1,18,2,23,36,11,19,20,57,60,62,55,49,0]),([w59,w5,w2,w11,w0,w3],[57,11,9,18,30,54,19,2,4,23,36,27,20,56,52,53,50,49,0]),([w46,w2,w12,w1,w0,w3],[68,54,17,4,13,18,15,2,3,48,1,50,49,0]),([w114,w5,w2,w11,w0,w3],[57,53,3,9,5,7,4,2,30,19,36,11,6,20,55,56,49,50]),([w21,w5,w2,w11,w0,w3],[78,74,3,11,7,1,49,50,23,53]),([w5,w2,w8,w11,w0,w3],[55,1,13,5,2,11,49,3,53,52,6,23,9,56,0]),([w13,w5,w2,w11,w0,w3],[62,10,2,5,9,3,7,53,6,19,52,36,48,66,56,49,0]),([w57,w5,w2,w11,w0,w3],[57,53,3,10,2,4,31,55,49,6,5,9,56]),([w91,w5,w2,w11,w0,w3],[49,1,4,5,3,50,11,52,55,6,56])]
noncomputable def s14_G6x8:=[([w5,w2,w1,w48,w11,w0,w3],[1,10,3,5,9,11,53,57,55,6,0]),([w5,w2,w11,w9,w0],[53,3,2,10,50,9,18,1,5,4,62,23,11,55,0]),([w40,w5,w2,w9,w0],[55,50,13,2,8,14,4,10,51,5,3,49,0]),([w92,w5,w2,w1,w18,w0,w3],[4,1,11,5,2,49,7,8,48,64,6,56,52,54,0])]
noncomputable def s14_G6x9:=[([w21,w2,w12,w1,w0],[12,2,79,1,3,16,17,70,13,65,38,15,76,32,48,50,77,0]),([w21,w5,w2,w12,w1,w0],[76,2,10,7,12,18,48,14,53,13,31,65,50,0]),([w21,w39,w2,w1,w0],[48,53,16,3,5,1,17,13,8,32,6,50,51]),([w5,w2,w8,w1,w9],[59,34,3,13,1,7,60,14,51,0]),([w21,w5,w2,w1,w9],[58,49,48,14,50,21,17,5,33,61]),([w2,w1,w9,w0,w26],[58,5,15,29,50,4,12,1,69,28,2,17,51,49,0]),([w5,w2,w1,w9,w0,w26],[58,2,5,14,12,4,50,51,22,69,46,48,59,0]),([w41,w5,w2,w1,w9],[53,7,3,2,50,18,8,13,1,51,4,55,0]),([w5,w2,w1,w210,w0,w3],[57,50,7,3,8,20,49,58,6,56]),([w13,w5,w2,w1,w9],[51,2,7,14,5,66,22,55,4,53,57,49,0]),([w5,w2,w11,w0,w3,w71],[57,50,3,1,7,5,20,49,55,6,58,53,0]),([w21,w5,w2,w1,w18,w0],[71,5,26,1,2,10,7,51,49,4,6,11,54,56,53,0])]
noncomputable def s14_G6x10:=[([w93,w5,w2,w1,w0,w3],[50,7,48,4,1,3,26,22,20,49,8,63,0]),([w21,w40,w5,w2,w0],[49,53,10,2,14,8,1,3,5,11,7,52,48,58,50]),([w13,w5,w2,w1,w11,w0,w3],[10,5,3,7,62,57,55,6,53,58,48,0]),([w5,w2,w11,w0,w3,w237],[57,50,3,1,23,11,49,5,20,22,9,53,0]),([w21,w5,w2,w11,w0],[53,10,3,2,1,23,9,5,74,7,78,11,49,50,0])]
noncomputable def s14_G6x11:=[([w5,w2,w1,w18,w9,w0],[59,5,14,1,4,2,10,39,51,54,48,55,53,64,0]),([w5,w2,w1,w9,w0,w23],[48,50,5,14,2,22,4,19,49,12,58,16,51]),([w40,w5,w11,w0,w3],[49,1,4,8,55,52,13,3,11,9,61]),([w2,w12,w1,w0,w3,w71],[65,4,17,50,6,1,3,20,22,52,15,70,54,0]),([w153,w2,w1,w9,w0],[51,50,5,1,3,15,29,2,6,16,4,59,57,48]),([w5,w2,w1,w0,w70,w3],[57,50,49,8,3,55,56,6]),([w2,w12,w1,w9,w0],[50,70,2,16,13,3,6,12,15,1,4,17,51,68,72,0]),([w5,w2,w12,w1,w9,w0],[72,2,10,51,18,50,14,13,4,68,53,59,48,0]),([w39,w2,w1,w9,w0],[53,3,16,2,51,5,50,8,13,6,1,4,59,48,0]),([w41,w5,w2,w1,w0,w3,w71],[1,3,8,7,20,24,58,19,48,50,6,5,55,56,53,0])]
noncomputable def s14_D6:=(BN (BN (BN (BN (BL s14_G6x0) (BN (BL s14_G6x1) (BN (BL s14_G6x2) (BL s14_G6x3)))) (BL s14_G6x4)) (BN (BN (BL s14_G6x5) (BL s14_G6x6)) (BL s14_G6x7))) (BN (BN (BL s14_G6x8) (BL s14_G6x9)) (BN (BL s14_G6x10) (BL s14_G6x11))))
set_option maxHeartbeats 0 in theorem s14_C6x0 : K true s14_T s14_t 5 s14_D5 s14_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x1 : K true s14_T s14_t 5 s14_D5 s14_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x2 : K true s14_T s14_t 5 s14_D5 s14_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x3 : K true s14_T s14_t 5 s14_D5 s14_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x4 : K true s14_T s14_t 5 s14_D5 s14_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x5 : K true s14_T s14_t 5 s14_D5 s14_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x6 : K true s14_T s14_t 5 s14_D5 s14_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x7 : K true s14_T s14_t 5 s14_D5 s14_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x8 : K true s14_T s14_t 5 s14_D5 s14_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x9 : K true s14_T s14_t 5 s14_D5 s14_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x10 : K true s14_T s14_t 5 s14_D5 s14_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x11 : K true s14_T s14_t 5 s14_D5 s14_G6x11 = true := rfl
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := (LN (LN (LN (LN (LL s14_B s14_W s14_I5 s14_C6x0) (LN (LL s14_B s14_W s14_I5 s14_C6x1) (LN (LL s14_B s14_W s14_I5 s14_C6x2) (LL s14_B s14_W s14_I5 s14_C6x3)))) (LL s14_B s14_W s14_I5 s14_C6x4)) (LN (LN (LL s14_B s14_W s14_I5 s14_C6x5) (LL s14_B s14_W s14_I5 s14_C6x6)) (LL s14_B s14_W s14_I5 s14_C6x7))) (LN (LN (LL s14_B s14_W s14_I5 s14_C6x8) (LL s14_B s14_W s14_I5 s14_C6x9)) (LN (LL s14_B s14_W s14_I5 s14_C6x10) (LL s14_B s14_W s14_I5 s14_C6x11))))
noncomputable def s14_G7x0:=[([w5,w2,w1,w18,w0,w3],[52,7,5,10,4,1,2,49,51,54,6,24,25,67,48,64,0]),([w57,w5,w2,w1,w0,w3],[55,18,3,13,10,2,31,4,49,8,51,58,1,20,53,63,0]),([w91,w5,w2,w1,w0,w3],[49,1,5,4,55,48,7,13,6,50,9,10,45,0]),([w161,w5,w2,w1,w0,w3],[49,50,18,58,2,8,12,3,7,13,45,48,52]),([w41,w5,w2,w1,w0,w3],[53,3,2,10,18,13,7,24,54,1,19,20,55,50,31,63,48,0]),([w2,w12,w1,w0,w3],[12,17,4,16,13,20,61,3,6,15,1,54,70,50,8,49,67,0]),([w5,w2,w12,w1,w0,w3],[54,7,10,2,4,18,14,13,70,48,50,67,52,0]),([w39,w2,w1,w0,w3],[17,16,2,61,67,4,1,19,5,13,51,8,48,6,50,52,0]),([w5,w2,w8,w1,w0,w3],[52,34,49,1,13,63,7,11,2,10,4,61,0]),([w21,w5,w2,w1,w0,w3],[58,49,5,48,3,2,6,7,63,50,0]),([w13,w5,w2,w1,w0,w3],[51,2,8,10,13,3,7,48,5,58,54,6,19,31,52,63,0])]
noncomputable def s14_G7x1:=[([w5,w2,w1,w9,w0,w3],[50,22,18,63,19,14,2,8,1,4,49,51,67,55,0]),([w46,w5,w2,w1,w0,w3],[52,5,4,13,49,55,3,2,1,15,7,10,67,61,0]),([w77,w5,w2,w1,w0,w3],[48,50,5,2,58,3,8,6,1,10,4,49,67]),([w5,w2,w11,w0,w3],[3,7,10,11,9,61,2,1,18,36,4,54,53,19,50,8,23,48,0]),([w40,w5,w2,w0,w3],[1,4,7,13,10,61,2,49,8,14,3,53,52,48,5,50,55,0]),([w5,w2,w1,w0,w3,w23],[48,2,5,4,7,49,19,10,12,58,54,15,67,0])]
noncomputable def s14_G7x2:=[([w5,w2,w1,w11,w0,w3],[3,7,10,61,1,57,49,9,4,18,11,50,53,13,54,5,55,0]),([w21,w5,w2,w1,w0],[1,12,18,2,3,63,10,13,8,49,31,58,11,48,4,53,0]),([w5,w2,w1,w0,w3,w235],[50,48,49,1,14,3,24,12,2,36,10,61,64]),([w5,w2,w1,w0,w3,w71],[49,3,5,4,48,26,1,13,7,20,58,6,43,25,50,63,52,0]),([w5,w2,w206,w1,w0,w3],[49,50,31,52,47,58,6,21,12,13,25,67,48,0]),([w5,w2,w1,w9,w0],[3,18,2,14,22,63,10,13,50,8,1,4,51,55,11,0]),([w40,w5,w2,w1,w0,w3],[52,4,49,1,13,55,61,8,5,15,3,0]),([w92,w5,w2,w1,w0,w3],[58,19,20,11,61,18,4,8,1,10,48,43,7,49,0])]
noncomputable def s14_D7:=(BN (BN (BL s14_G7x0) (BL s14_G7x1)) (BL s14_G7x2))
set_option maxHeartbeats 0 in theorem s14_C7x0 : K true s14_T s14_t 6 s14_D6 s14_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x1 : K true s14_T s14_t 6 s14_D6 s14_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x2 : K true s14_T s14_t 6 s14_D6 s14_G7x2 = true := rfl
theorem s14_I7 : LevelNT true s14_T 7 s14_D7 := (LN (LN (LL s14_B s14_W s14_I6 s14_C7x0) (LL s14_B s14_W s14_I6 s14_C7x1)) (LL s14_B s14_W s14_I6 s14_C7x2))
noncomputable def s14_G8x0:=[([w5,w2,w1,w0,w3],[3,8,2,7,4,10,13,18,1,63,67,61,19,24,20,0])]
noncomputable def s14_D8:=(BL s14_G8x0)
theorem s14_C8x0 : K true s14_T s14_t 7 s14_D7 s14_G8x0 = true := rfl
theorem s14_I8 : LevelNT true s14_T 8 s14_D8 := (LL s14_B s14_W s14_I7 s14_C8x0)
theorem s14_L : LowN true s14_R s14_T 9 := lowSearchT s14_B s14_I8 48 (rfl)
def s15_T : Nat := 0x2eea2eea2eea2eea2eea2eea2eea2eea
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s1_B s1_L rfl,mkSlice (w:=2) s15_B s5_B s5_L rfl,mkSlice (w:=4) s15_B s13_B s13_L rfl,mkSlice (w:=8) s15_B s13_B s13_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (1,[]))) (RN (RL (0,[])) (RL (3,[]))))
def s15_t : Tabs := (4,11,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (1,0)) (RL (13,12))) (RL (10,14))) (RN (RN (RL (10,8)) (RL (6,14))) (RL (9,8)))) (RN (RN (RN (RL (6,4)) (RL (13,15))) (RL (5,4))) (RN (RL (10,2)) (RL (6,2))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D3 : BTree StP := BL []
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := levelEmpty
noncomputable def s15_G4x0:=[([w5,w2,w8,w1,w0],[1,2,9,10,3,5,11,4,12])]
noncomputable def s15_D4:=(BL s15_G4x0)
theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_C4x0)
noncomputable def s15_G5x0:=[([w5,w2,w1,w0],[1,14,13,2,3,8,5,6,7,4,12,15,0])]
noncomputable def s15_D5:=(BL s15_G5x0)
theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_C5x0)
theorem s15_L : LowN true s15_R s15_T 6 := lowSearchT s15_B s15_I5 5 (rfl)
def s16_T : Nat := 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  intro s hs; cases hs
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s16_t : Tabs := (0,10,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (2,1)) (RL (2,0))) (RL (5,6))) (RN (RL (3,6)) (RL (5,1)))) (RN (RN (RN (RL (4,1)) (RL (7,6))) (RL (2,6))) (RN (RL (3,1)) (RL (4,6))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D0 : BTree StP := BL []
theorem s16_I0 : LevelNT true s16_T 0 s16_D0 := levelEmpty
noncomputable def s16_G1x0:=[([w178,w2],[1,3,2]),([w171,w1],[1,3,2])]
noncomputable def s16_D1:=(BL s16_G1x0)
theorem s16_C1x0 : K true s16_T s16_t 0 s16_D0 s16_G1x0 = true := rfl
theorem s16_I1 : LevelNT true s16_T 1 s16_D1 := (LL s16_B s16_W s16_I0 s16_C1x0)
noncomputable def s16_G2x0:=[([w67,w2,w1],[1,5,7,3,2,0]),([w46,w2,w1],[1,8,2]),([w6,w2,w1],[2,4,3,5,1,0]),([w16,w2,w1],[2,6,1])]
noncomputable def s16_D2:=(BL s16_G2x0)
set_option maxHeartbeats 0 in theorem s16_C2x0 : K true s16_T s16_t 1 s16_D1 s16_G2x0 = true := rfl
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := (LL s16_B s16_W s16_I1 s16_C2x0)
noncomputable def s16_G3x0:=[([w5,w2,w1],[9,10,6,7,4,8,0])]
noncomputable def s16_D3:=(BL s16_G3x0)
theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearchT s16_B s16_I3 63 (rfl)
def s17_T : Nat := 0xbfc0bfc0bfc0bfc0bfc0bfc0bfc0bfc
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s17_B s5_B s5_L rfl,mkSlice (w:=0) s17_B s2_B s2_L rfl,mkSlice (w:=0) s17_B s16_B s16_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2),(1,3,1)]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,2)]))) (RL (0,[(1,0,2)]))))
def s17_t : Tabs := (6,13,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RL (11,10)) (RL (2,1))) (RN (RL (8,10)) (RL (7,15)))) (RN (RN (RL (11,15)) (RL (9,1))) (RL (4,0)))) (RN (RN (RN (RL (3,1)) (RL (6,12))) (RL (2,10))) (RN (RN (RL (8,0)) (RL (8,12))) (RL (11,1))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D2 : BTree StP := BL []
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := levelEmpty
noncomputable def s17_G3x0:=[([w5,w2,w207,w0],[5,1,4,3,2,8,18,14,16])]
noncomputable def s17_D3:=(BL s17_G3x0)
theorem s17_C3x0 : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := rfl
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LL s17_B s17_W s17_I2 s17_C3x0)
noncomputable def s17_G4x0:=[([w5,w2,w1,w0,w135],[1,7,3,5,6,17,10,2,4,14]),([w41,w5,w2,w1,w0],[12,1,3,6,2,13,5,4,9,8,14,15]),([w5,w52,w2,w1,w0],[1,3,7,2,4,9,11,5,6,10,14,15]),([w110,w5,w2,w1,w0],[7,1,3,5,4,2,6,19,8,14,16,0])]
noncomputable def s17_D4:=(BL s17_G4x0)
set_option maxHeartbeats 0 in theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
noncomputable def s17_G5x0:=[([w5,w2,w1,w0],[14,2,3,7,16,5,1,4,6,15,0])]
noncomputable def s17_D5:=(BL s17_G5x0)
theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_C5x0)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearchT s17_B s17_I5 5 (rfl)
def s18_T : Nat := 0xacf0acf0acf0acf0acf0acf0acf0acf0
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s3_B s3_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D3 : BTree StP := BL []
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := levelEmpty
noncomputable def s18_G4x0:=[([w5,w2,w1,w0],[1])]
noncomputable def s18_D4:=(BL s18_G4x0)
theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_C4x0)
theorem s18_L : LowN true s18_R s18_T 5 := lowSearchT s18_B s18_I4 5 (rfl)
def s19_T : Nat := 0x8fa08fa08fa08fa08fa08fa08fa08fa
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := []
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  intro s hs; cases hs
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s19_t : Tabs := (0,7,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0:=[([w5,w2,w1,w0],[1,3,4,6,7,5,2])]
noncomputable def s19_D3:=(BL s19_G3x0)
theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearchT s19_B s19_I3 5 (rfl)
def s20_T : Nat := 0xacacacacacacacacacacacacacacacac
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := []
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  intro s hs; cases hs
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s20_t : Tabs := (0,6,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D1 : BTree StP := BL []
theorem s20_I1 : LevelNT true s20_T 1 s20_D1 := levelEmpty
noncomputable def s20_G2x0:=[([w5,w2,w1],[2,4,5,1,3,6])]
noncomputable def s20_D2:=(BL s20_G2x0)
theorem s20_C2x0 : K true s20_T s20_t 1 s20_D1 s20_G2x0 = true := rfl
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := (LL s20_B s20_W s20_I1 s20_C2x0)
theorem s20_L : LowN true s20_R s20_T 3 := lowSearchT s20_B s20_I2 63 (rfl)
def s21_T : Nat := 0x8b808b808b808b808b808b808b808b8
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,2,1])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s21_B s13_B s13_L rfl,mkSlice (w:=0) s21_B s20_B s20_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (1,[])) (RL (0,[])))
def s21_t : Tabs := (2,12,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RN (RL (3,1)) (RL (5,12))) (RL (4,6))) (RN (RN (RL (11,15)) (RL (4,12))) (RL (4,1)))) (RN (RN (RN (RL (3,2)) (RL (4,0))) (RL (7,6))) (RN (RN (RL (7,15)) (RL (11,9))) (RL (11,10))))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D2 : BTree StP := BL []
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := levelEmpty
noncomputable def s21_G3x0:=[([w6,w2,w1,w0],[7,3,4,9,1]),([w112,w5,w2,w1],[2,1,5,6,13])]
noncomputable def s21_D3:=(BL s21_G3x0)
theorem s21_C3x0 : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := rfl
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_C3x0)
noncomputable def s21_G4x0:=[([w5,w2,w1,w0],[5,12,2,10,3,11,4,6,8,14,13,0])]
noncomputable def s21_D4:=(BL s21_G4x0)
theorem s21_C4x0 : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LL s21_B s21_W s21_I3 s21_C4x0)
theorem s21_L : LowN true s21_R s21_T 5 := lowSearchT s21_B s21_I4 5 (rfl)
def s22_T : Nat := 0x8b8fccc08b8fccc08b8fccc08b8fccc
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,8,12),(3,4,12),(4,2,18)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x55555555555555555555555555555555,6,[2,1,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,2,1,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[1,0,2,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0x22222222222222222222222222222222,4,[2,3,4]),(0xff000000ff000000ff000000ff0000,3,[0,2,1])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s4_B s4_L rfl,mkSlice (w:=1) s22_B s15_B s15_L rfl,mkSlice (w:=4) s22_B s17_B s17_L rfl,mkSlice (w:=0) s22_B s18_B s18_L rfl,mkSlice (w:=8) s22_B s19_B s19_L rfl,mkSlice (w:=16) s22_B s21_B s21_L rfl,mkSlice (w:=1) s22_B s1_B s1_L rfl,mkSlice (w:=16) s22_B s20_B s20_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,0,2)]))) (RN (RL (1,[])) (RL (7,[])))) (RN (RN (RL (5,[])) (RL (0,[(3,1,3)]))) (RN (RL (2,[])) (RL (1,[(3,2,3)]))))) (RN (RN (RN (RL (4,[])) (RL (2,[(1,1,2)]))) (RN (RL (6,[])) (RL (0,[(3,2,3)])))) (RN (RN (RL (0,[])) (RL (2,[(3,1,3)]))) (RL (0,[(1,1,2)])))))
def s22_t : Tabs := (15,18,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RN (RL (19,18)) (RL (6,4))) (RL (12,4))) (RN (RL (2,18)) (RL (2,1)))) (RN (RN (RL (27,31)) (RL (27,25))) (RN (RL (20,4)) (RL (20,28))))) (RN (RN (RN (RN (RL (12,8)) (RL (12,28))) (RL (3,1))) (RN (RL (10,26)) (RL (21,5)))) (RN (RN (RL (20,16)) (RL (23,31))) (RN (RL (10,8)) (RL (19,17)))))),RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D4 : BTree StP := BL []
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := levelEmpty
noncomputable def s22_G5x0:=[([w5,w2,w1,w0,w222,w3],[1,10,3,2,11,7,20,4,13,14,19,22,23])]
noncomputable def s22_D5:=(BL s22_G5x0)
theorem s22_C5x0 : K true s22_T s22_t 4 s22_D4 s22_G5x0 = true := rfl
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := (LL s22_B s22_W s22_I4 s22_C5x0)
noncomputable def s22_G6x0:=[([w30,w5,w2,w1,w0,w3],[31,2,17,16,20,3,1,18,6,33,19,32,21]),([w5,w2,w1,w0,w135,w3],[1,2,7,20,3,8,11,19,5,27,28,26,4,9,21,0]),([w92,w5,w2,w1,w0,w3],[24,2,9,4,1,15,5,10,30,8,6,29,21,19,20])]
noncomputable def s22_D6:=(BL s22_G6x0)
set_option maxHeartbeats 0 in theorem s22_C6x0 : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := rfl
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LL s22_B s22_W s22_I5 s22_C6x0)
noncomputable def s22_G7x0:=[([w5,w2,w1,w0,w3],[22,10,3,12,25,9,5,1,7,4,8,21,6,23,2,19,24,0])]
noncomputable def s22_D7:=(BL s22_G7x0)
theorem s22_C7x0 : K true s22_T s22_t 6 s22_D6 s22_G7x0 = true := rfl
theorem s22_I7 : LevelNT true s22_T 7 s22_D7 := (LL s22_B s22_W s22_I6 s22_C7x0)
theorem s22_L : LowN true s22_R s22_T 8 := lowSearchT s22_B s22_I7 48 (rfl)
def s23_T : Nat := 0xaff8aff8aff8aff8aff8aff8aff8aff8
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s23_B s16_B s16_L rfl,mkSlice (w:=2) s23_B s6_B s6_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,2)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (0,[(0,0,1),(3,3,2)])) (RL (0,[(3,0,2)]))) (RL (1,[(3,0,1)])))) (RN (RN (RN (RL (0,[])) (RL (1,[(1,0,2)]))) (RL (0,[(3,0,1)]))) (RN (RN (RL (0,[(0,0,1)])) (RL (1,[(3,0,2)]))) (RL (0,[(0,0,2),(3,3,1)])))))
def s23_t : Tabs := (12,19,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RN (RL (3,2)) (RL (4,1))) (RL (8,2))) (RN (RL (8,0)) (RL (10,12)))) (RN (RN (RN (RL (3,1)) (RL (9,0))) (RL (9,1))) (RN (RL (4,2)) (RL (6,12))))) (RN (RN (RN (RN (RL (13,12)) (RL (5,0))) (RL (4,12))) (RN (RL (8,12)) (RL (13,1)))) (RN (RN (RL (4,0)) (RL (8,1))) (RN (RL (5,1)) (RL (15,14)))))),RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D2 : BTree StP := BL []
theorem s23_I2 : LevelNT true s23_T 2 s23_D2 := levelEmpty
noncomputable def s23_G3x0:=[([w5,w2,w8,w136],[2,1,3,13,6,7,4,14]),([w5,w2,w1,w219],[2,1,3,4,6,7,20,21]),([w177,w5,w2,w1],[1,5,6,3,8,2,7,20,22]),([w172,w5,w2,w0],[1,4,5,3,2,6,12,9,20,27]),([w5,w2,w211,w0],[2,1,3,5,6,9,4,20]),([w181,w2,w1,w0],[1,2,3,4,5,7,9,6]),([w187,w2,w1,w0],[1,2,3,8,5,13,9,6]),([w191,w2,w1,w0],[1,2,3,4,12,7,15,10]),([w183,w2,w1,w0],[1,2,3,4,5,7,9,6])]
noncomputable def s23_D3:=(BL s23_G3x0)
set_option maxHeartbeats 0 in theorem s23_C3x0 : K true s23_T s23_t 2 s23_D2 s23_G3x0 = true := rfl
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := (LL s23_B s23_W s23_I2 s23_C3x0)
noncomputable def s23_G4x0:=[([w5,w2,w8,w1,w0],[2,1,3,4,5,7,9,6,10,21,20,0]),([w5,w2,w1,w0,w136],[2,1,3,6,10,13,15,4,5,20,21,0]),([w46,w5,w2,w1,w0],[5,10,1,8,26,25,2,4,18,12]),([w80,w5,w2,w1,w0],[4,3,1,5,2,11,8,12,7,9,6,28,20,0]),([w109,w5,w2,w1,w0],[4,3,8,5,2,1,11,16,19,7,9,6,21,20]),([w67,w5,w2,w1,w0],[5,3,1,4,2,8,17,12,7,9,6,23,20,0]),([w75,w5,w2,w1,w0],[5,3,11,4,2,1,8,16,18,7,9,6,21,20]),([w5,w2,w1,w0,w101],[3,4,8,11,2,29,12,1,6,5,21]),([w13,w5,w2,w1,w0],[4,3,6,1,11,2,5,8,19,7,30,31]),([w112,w5,w2,w1,w0],[2,3,1,6,5,4,10,13,9,14,21,20,0]),([w5,w2,w1,w18,w0],[3,5,11,8,2,24,17,1,4,10,21]),([w57,w5,w2,w1,w0],[2,3,1,4,10,6,5,7,15,14,21,20,0])]
noncomputable def s23_D4:=(BL s23_G4x0)
set_option maxHeartbeats 0 in theorem s23_C4x0 : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := rfl
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_C4x0)
noncomputable def s23_G5x0:=[([w5,w2,w1,w0],[2,1,21,4,3,5,6,8,11,10,20,0])]
noncomputable def s23_D5:=(BL s23_G5x0)
theorem s23_C5x0 : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_C5x0)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchT s23_B s23_I5 5 (rfl)
def s24_T : Nat := 0x3ee03ee03ee03ee03ee03ee03ee03ee
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s24_B s10_B s10_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s24_t : Tabs := (1,0,s24_C.map (mkCut true s24_Z),RE,RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D3 : BTree StP := BL []
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := levelEmpty
noncomputable def s24_G4x0:=[([w5,w2,w1,w0],[1])]
noncomputable def s24_D4:=(BL s24_G4x0)
theorem s24_C4x0 : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_C4x0)
theorem s24_L : LowN true s24_R s24_T 5 := lowSearchT s24_B s24_I4 5 (rfl)
def s25_T : Nat := 0x3eee3eee3eee3eee3eee3eee3eee3eee
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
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
noncomputable def s25_G4x0:=[([w5,w2,w1,w0],[1])]
noncomputable def s25_D4:=(BL s25_G4x0)
theorem s25_C4x0 : K true s25_T s25_t 3 s25_D3 s25_G4x0 = true := rfl
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := (LL s25_B s25_W s25_I3 s25_C4x0)
theorem s25_L : LowN true s25_R s25_T 5 := lowSearchT s25_B s25_I4 5 (rfl)
def s26_T : Nat := 0x3ce03ce03ce03ce03ce03ce03ce03ce
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s26_B s10_B s10_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s26_t : Tabs := (1,0,s26_C.map (mkCut true s26_Z),RE,RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D3 : BTree StP := BL []
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := levelEmpty
noncomputable def s26_G4x0:=[([w5,w2,w1,w0],[1])]
noncomputable def s26_D4:=(BL s26_G4x0)
theorem s26_C4x0 : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := rfl
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LL s26_B s26_W s26_I3 s26_C4x0)
theorem s26_L : LowN true s26_R s26_T 5 := lowSearchT s26_B s26_I4 5 (rfl)
def s27_T : Nat := 0x7880788078807880788078807880788
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s27_B s10_B s10_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s27_t : Tabs := (1,0,s27_C.map (mkCut true s27_Z),RE,RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D3 : BTree StP := BL []
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := levelEmpty
noncomputable def s27_G4x0:=[([w5,w2,w1,w0],[1])]
noncomputable def s27_D4:=(BL s27_G4x0)
theorem s27_C4x0 : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_C4x0)
theorem s27_L : LowN true s27_R s27_T 5 := lowSearchT s27_B s27_I4 5 (rfl)
def s28_T : Nat := 0x3fc8ea003fc8ea003fc8ea003fc8ea
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,4,1,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4]),(0x55555555555555555555555555555555,5,[1,2,3,4])]
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s28_B s24_B s24_L rfl,mkSlice (w:=0) s28_B s25_B s25_L rfl,mkSlice (w:=4) s28_B s26_B s26_L rfl,mkSlice (w:=0) s28_B s27_B s27_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,3)]))) (RL (1,[]))) (RN (RN (RL (2,[])) (RL (1,[(1,0,1)]))) (RL (0,[]))))
def s28_t : Tabs := (6,15,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RN (RL (11,9)) (RL (21,22))) (RN (RL (1,0)) (RL (14,30)))) (RN (RN (RL (19,23)) (RL (14,10))) (RN (RL (16,24)) (RL (20,22))))) (RN (RN (RN (RL (6,2)) (RL (11,10))) (RN (RL (6,4)) (RL (16,0)))) (RN (RN (RL (5,13)) (RL (11,26))) (RL (7,22))))),RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D3 : BTree StP := BL []
theorem s28_I3 : LevelNT true s28_T 3 s28_D3 := levelEmpty
noncomputable def s28_G4x0:=[([w155,w2,w1,w3,w23],[6,2,9,3,4,1,13,16,18])]
noncomputable def s28_D4:=(BL s28_G4x0)
theorem s28_C4x0 : K true s28_T s28_t 3 s28_D3 s28_G4x0 = true := rfl
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := (LL s28_B s28_W s28_I3 s28_C4x0)
noncomputable def s28_G5x0:=[([w2,w1,w0,w3,w23],[1,2,7,6,12,5,4,3,10,8,9,20,11,16,17,21,0])]
noncomputable def s28_D5:=(BL s28_G5x0)
theorem s28_C5x0 : K true s28_T s28_t 4 s28_D4 s28_G5x0 = true := rfl
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := (LL s28_B s28_W s28_I4 s28_C5x0)
noncomputable def s28_G6x0:=[([w5,w2,w1,w0,w3],[5,19,7,14,17,16,18,4,1,2,3,8,15,0])]
noncomputable def s28_D6:=(BL s28_G6x0)
theorem s28_C6x0 : K true s28_T s28_t 5 s28_D5 s28_G6x0 = true := rfl
theorem s28_I6 : LevelNT true s28_T 6 s28_D6 := (LL s28_B s28_W s28_I5 s28_C6x0)
theorem s28_L : LowN true s28_R s28_T 7 := lowSearchT s28_B s28_I6 48 (rfl)
def s29_T : Nat := 0x7f807f807f807f807f807f807f807f8
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s29_B s2_B s2_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s29_t : Tabs := (1,0,s29_C.map (mkCut true s29_Z),RE,RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D3 : BTree StP := BL []
theorem s29_I3 : LevelNT true s29_T 3 s29_D3 := levelEmpty
noncomputable def s29_G4x0:=[([w5,w2,w1,w0],[1])]
noncomputable def s29_D4:=(BL s29_G4x0)
theorem s29_C4x0 : K true s29_T s29_t 3 s29_D3 s29_G4x0 = true := rfl
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := (LL s29_B s29_W s29_I3 s29_C4x0)
theorem s29_L : LowN true s29_R s29_T 5 := lowSearchT s29_B s29_I4 5 (rfl)
def s30_T : Nat := 0x3fe03fe03fe03fe03fe03fe03fe03fe
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s30_B s2_B s2_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s30_t : Tabs := (1,0,s30_C.map (mkCut true s30_Z),RE,RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D3 : BTree StP := BL []
theorem s30_I3 : LevelNT true s30_T 3 s30_D3 := levelEmpty
noncomputable def s30_G4x0:=[([w5,w2,w1,w0],[1])]
noncomputable def s30_D4:=(BL s30_G4x0)
theorem s30_C4x0 : K true s30_T s30_t 3 s30_D3 s30_G4x0 = true := rfl
theorem s30_I4 : LevelNT true s30_T 4 s30_D4 := (LL s30_B s30_W s30_I3 s30_C4x0)
theorem s30_L : LowN true s30_R s30_T 5 := lowSearchT s30_B s30_I4 5 (rfl)
def s31_T : Nat := 0x3fddea003fddea003fddea003fddea
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,2,3,4]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0x3030303030303030303030303030303,4,[0,4,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,1,3,4]),(0x550055005500550055005500550055,4,[4,1,2]),(0xffff0000ffff0000ffff0000ffff,6,[1,2,0,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[1,0,4,3])]
theorem s31_Y : ∀ s ∈ s31_Z, SliceN true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s31_B s29_B s29_L rfl,mkSlice (w:=2) s31_B s30_B s30_L rfl,mkSlice (w:=0) s31_B s2_B s2_L rfl,mkSlice (w:=4) s31_B s7_B s7_L rfl,mkSlice (w:=0) s31_B s8_B s8_L rfl,mkSlice (w:=0) s31_B s23_B s23_L rfl,mkSlice (w:=0) s31_B s17_B s17_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RN (RL (2,[])) (RL (6,[])))) (RN (RN (RL (1,[])) (RL (5,[]))) (RL (3,[]))))
def s31_t : Tabs := (7,9,s31_C.map (mkCut true s31_Z),(RN (RN (RN (RN (RL (1,0)) (RL (8,24))) (RL (8,9))) (RN (RL (11,9)) (RL (7,23)))) (RN (RN (RL (6,4)) (RL (1,9))) (RN (RL (19,23)) (RL (16,0))))),RE)
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s31_D6 : BTree StP := BL []
theorem s31_I6 : LevelNT true s31_T 6 s31_D6 := levelEmpty
noncomputable def s31_G7x0:=[([w5,w2,w1,w0,w3],[1,13,3,6,8,15,2,7,14,5,11,9,4,10,12,16])]
noncomputable def s31_D7:=(BL s31_G7x0)
theorem s31_C7x0 : K true s31_T s31_t 6 s31_D6 s31_G7x0 = true := rfl
theorem s31_I7 : LevelNT true s31_T 7 s31_D7 := (LL s31_B s31_W s31_I6 s31_C7x0)
theorem s31_L : LowN true s31_R s31_T 8 := lowSearchT s31_B s31_I7 48 (rfl)
def s32_T : Nat := 0xa8afa800a8afa800a8afa800a8afa8
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,8,24)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4])]
theorem s32_Y : ∀ s ∈ s32_Z, SliceN true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s32_B s21_B s21_L rfl,by simp⟩
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s32_t : Tabs := (1,0,s32_C.map (mkCut true s32_Z),RE,RE)
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s32_D4 : BTree StP := BL []
theorem s32_I4 : LevelNT true s32_T 4 s32_D4 := levelEmpty
noncomputable def s32_G5x0:=[([w5,w2,w1,w0,w3],[1])]
noncomputable def s32_D5:=(BL s32_G5x0)
theorem s32_C5x0 : K true s32_T s32_t 4 s32_D4 s32_G5x0 = true := rfl
theorem s32_I5 : LevelNT true s32_T 5 s32_D5 := (LL s32_B s32_W s32_I4 s32_C5x0)
theorem s32_L : LowN true s32_R s32_T 6 := lowSearchT s32_B s32_I5 48 (rfl)
def s33_T : Nat := 0x3eefeee03eefeee03eefeee03eefeee
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,8,24)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
def s33_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,3,2,4])]
theorem s33_Y : ∀ s ∈ s33_Z, SliceN true s33_R s33_T s := by
  unfold s33_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s33_B s15_B s15_L rfl,by simp⟩
def s33_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s33_t : Tabs := (1,0,s33_C.map (mkCut true s33_Z),RE,RE)
theorem s33_W : TabsP true s33_R s33_T s33_t := ⟨cutsGoodT s33_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s33_D5 : BTree StP := BL []
theorem s33_I5 : LevelNT true s33_T 5 s33_D5 := levelEmpty
noncomputable def s33_G6x0:=[([w5,w2,w1,w0,w3],[1])]
noncomputable def s33_D6:=(BL s33_G6x0)
theorem s33_C6x0 : K true s33_T s33_t 5 s33_D5 s33_G6x0 = true := rfl
theorem s33_I6 : LevelNT true s33_T 6 s33_D6 := (LL s33_B s33_W s33_I5 s33_C6x0)
theorem s33_L : LowN true s33_R s33_T 7 := lowSearchT s33_B s33_I6 48 (rfl)
def s34_T : Nat := 0xa8eca8eca8eca8eca8eca8eca8eca8ec
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
def s34_Z : List SliceD := []
theorem s34_Y : ∀ s ∈ s34_Z, SliceN true s34_R s34_T s := by
  intro s hs; cases hs
def s34_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s34_t : Tabs := (0,8,s34_C.map (mkCut true s34_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (5,4)) (RL (5,9)))) (RN (RN (RL (11,10)) (RL (11,9))) (RN (RL (2,4)) (RL (2,10))))),RE)
theorem s34_W : TabsP true s34_R s34_T s34_t := ⟨cutsGoodT s34_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s34_D2 : BTree StP := BL []
theorem s34_I2 : LevelNT true s34_T 2 s34_D2 := levelEmpty
noncomputable def s34_G3x0:=[([w5,w2,w1,w0],[1,2,3,5,6,4,7,8])]
noncomputable def s34_D3:=(BL s34_G3x0)
theorem s34_C3x0 : K true s34_T s34_t 2 s34_D2 s34_G3x0 = true := rfl
theorem s34_I3 : LevelNT true s34_T 3 s34_D3 := (LL s34_B s34_W s34_I2 s34_C3x0)
theorem s34_L : LowN true s34_R s34_T 4 := lowSearchT s34_B s34_I3 5 (rfl)
def stop_T : Nat := 0x770074447fff7888770074447fff7888
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,0,16),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[4,3,5,1,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[3,4,1,0,5]),(0xf000f000f000f000f000f000f000f,6,[1,4,0,5]),(0x44444444444444444444444444444444,6,[3,2,4,5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[4,3,2,5,1]),(0xcccccccccccccccccccccccccccccccc,8,[4,3,2,5,0]),(0x500050005000500050005000500050,4,[1,4,5]),(0xff000000ff000000ff000000ff00,6,[2,5,1,0]),(0xcc00cc0000000000cc00cc00,4,[4,0,2]),(0xcccc000000000000cccc,4,[0,2,3]),(0xffffffff00000000ffffffff00000000,6,[3,2,4,1,0]),(0xff00000000000000ff00,4,[2,0,1]),(0xcccccccc00000000cccccccc,5,[4,0,2,3]),(0xaa00aa0000000000aa00aa00,4,[4,1,2]),(0xaaaaaaaa00000000aaaaaaaa,5,[4,1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[4,2,5,1,0]),(0xaaaa000000000000aaaa,4,[1,2,3]),(0xaa000000aa000000aa000000aa00,4,[2,5,1]),(0x5050505000000000505050500000000,3,[3,1,4]),(0xcccc0000cccc0000cccc0000cccc,5,[2,3,5,0]),(0x22222222222222222222222222222222,4,[3,4,2,5]),(0xaaaa0000aaaa0000aaaa0000aaaa,5,[2,3,5,1]),(0xcc000000cc000000cc000000cc00,4,[2,5,0]),(0xf0f0f0f000000000f0f0f0f00000000,5,[3,4,1,0]),(0xf0000000f0000000f0000000f0,4,[1,0,5]),(0xc000c000c000c000c000c000c000c0,4,[0,4,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) stop_B s14_B s14_L rfl,mkSlice (w:=0) stop_B s22_B s22_L rfl,mkSlice (w:=0) stop_B s4_B s4_L rfl,mkSlice (w:=2) stop_B s23_B s23_L rfl,mkSlice (w:=1) stop_B s28_B s28_L rfl,mkSlice (w:=2) stop_B s31_B s31_L rfl,mkSlice (w:=4) stop_B s3_B s3_L rfl,mkSlice (w:=8) stop_B s11_B s11_L rfl,mkSlice (w:=10) stop_B s5_B s5_L rfl,mkSlice (w:=2) stop_B s8_B s8_L rfl,mkSlice (w:=32) stop_B s32_B s32_L rfl,mkSlice (w:=8) stop_B s8_B s8_L rfl,mkSlice (w:=2) stop_B s25_B s25_L rfl,mkSlice (w:=9) stop_B s5_B s5_L rfl,mkSlice (w:=1) stop_B s25_B s25_L rfl,mkSlice (w:=8) stop_B s33_B s33_L rfl,mkSlice (w:=1) stop_B s8_B s8_L rfl,mkSlice (w:=9) stop_B s10_B s10_L rfl,mkSlice (w:=32) stop_B s20_B s20_L rfl,mkSlice (w:=2) stop_B s29_B s29_L rfl,mkSlice (w:=1) stop_B s34_B s34_L rfl,mkSlice (w:=1) stop_B s27_B s27_L rfl,mkSlice (w:=10) stop_B s2_B s2_L rfl,mkSlice (w:=32) stop_B s21_B s21_L rfl,mkSlice (w:=4) stop_B s1_B s1_L rfl,mkSlice (w:=6) stop_B s2_B s2_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (17,[])) (RL (0,[(0,3,4),(2,1,5),(1,0,6)]))) (RL (3,[(1,0,2)]))) (RN (RL (1,[(0,2,3),(1,1,5)])) (RL (1,[(3,3,4)])))) (RN (RN (RN (RL (11,[(0,1,2)])) (RL (0,[(0,3,4),(1,2,5),(0,3,6)]))) (RL (1,[(3,0,4),(0,2,4)]))) (RN (RL (0,[(0,3,4),(1,0,5)])) (RL (0,[(3,2,3),(2,5,0)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,3,4),(1,0,4)]))) (RL (1,[(0,2,3),(3,0,4)]))) (RN (RL (2,[(0,0,2),(2,0,1)])) (RL (0,[(0,3,4),(1,5,0),(2,0,4),(3,7,3)])))) (RN (RN (RN (RL (25,[])) (RL (2,[(0,0,2),(1,4,1),(2,0,1)]))) (RL (0,[(0,3,4),(1,0,5),(3,0,3)]))) (RN (RL (2,[(1,1,2)])) (RL (0,[(0,3,4),(1,0,5),(0,2,3),(3,2,6)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(0,2,3),(3,5,0),(1,1,5),(2,2,7)]))) (RL (1,[(0,2,3),(3,0,4),(0,2,4)]))) (RN (RL (3,[(3,2,3)])) (RL (0,[(1,2,4)])))) (RN (RN (RN (RL (24,[])) (RL (12,[(0,2,3)]))) (RL (0,[(0,3,4),(2,3,4)]))) (RN (RL (0,[(0,3,4),(0,2,3)])) (RL (0,[(0,3,4),(1,0,5),(1,2,6),(0,3,7)]))))) (RN (RN (RN (RN (RL (20,[])) (RL (3,[(0,0,1),(1,4,3)]))) (RL (1,[(2,2,3),(0,0,4)]))) (RN (RL (9,[(0,1,2)])) (RL (0,[(1,0,4),(0,5,3)])))) (RN (RN (RN (RL (12,[])) (RL (1,[(2,2,3),(1,1,4)]))) (RL (0,[(0,3,4),(1,2,4),(0,6,3)]))) (RN (RL (2,[(2,0,2)])) (RL (0,[(3,1,2),(3,5,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(0,3,4),(1,5,0),(2,0,4)]))) (RL (0,[(0,3,4),(3,0,3)]))) (RN (RL (1,[(0,2,3)])) (RL (0,[(3,2,4)])))) (RN (RN (RN (RL (7,[(0,2,3)])) (RL (1,[(0,2,3),(3,5,0),(1,1,5),(3,1,2)]))) (RL (1,[(3,0,1)]))) (RN (RL (5,[(0,1,2)])) (RL (0,[(0,2,3)]))))) (RN (RN (RN (RN (RL (22,[])) (RL (0,[(0,3,4),(1,0,1)]))) (RL (0,[(0,3,4),(1,0,5),(0,2,3)]))) (RN (RL (1,[(2,2,3)])) (RL (1,[(1,1,3)])))) (RN (RN (RN (RL (15,[])) (RL (1,[(2,2,3),(3,0,4)]))) (RL (13,[(1,0,1)]))) (RN (RL (0,[(0,3,4),(1,0,5),(3,2,6)])) (RL (0,[(2,0,1),(1,5,4),(0,3,6)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(0,3,4),(0,0,2)]))) (RL (1,[(0,2,3),(3,0,1)]))) (RN (RL (0,[(0,3,4)])) (RL (0,[(0,2,4)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(2,3,4),(1,0,1)]))) (RL (0,[(0,3,4),(1,0,5),(0,2,3),(1,6,7)]))) (RN (RL (3,[(2,2,3)])) (RL (1,[(0,2,3),(1,1,5),(2,2,6)]))))) (RN (RN (RN (RN (RL (23,[])) (RL (0,[(0,3,4),(0,2,3),(1,6,0)]))) (RL (0,[(2,0,4),(3,5,3)]))) (RN (RL (3,[(1,0,3)])) (RL (14,[(0,2,3)])))) (RN (RN (RN (RL (4,[(1,0,4)])) (RL (2,[(0,0,2),(1,4,1),(2,0,5)]))) (RL (0,[(0,0,3)]))) (RN (RL (2,[(0,0,2)])) (RL (2,[(0,0,2),(2,0,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (18,[])) (RL (0,[(0,3,4),(3,0,3),(3,6,2)]))) (RL (2,[(0,0,2),(1,4,1),(0,0,3)]))) (RN (RL (6,[(2,0,1)])) (RL (0,[(2,2,4)])))) (RN (RN (RN (RL (19,[])) (RL (0,[(0,3,4),(1,2,4)]))) (RL (1,[(3,0,1),(3,5,4)]))) (RN (RL (2,[(2,0,1)])) (RL (1,[(3,1,2)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(0,3,4),(1,2,5),(3,0,3)]))) (RL (0,[(0,3,4),(1,0,2)]))) (RN (RL (0,[(2,3,4)])) (RL (0,[(3,0,4)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(2,3,4),(1,1,2)]))) (RL (0,[(0,3,4),(1,0,5),(1,0,2)]))) (RN (RL (0,[(2,3,4),(3,1,2)])) (RL (1,[(3,1,4)])))))) (RN (RN (RN (RN (RN (RL (16,[])) (RL (0,[(0,3,4),(0,0,2),(3,6,3)]))) (RL (1,[(0,2,3),(3,0,1),(1,5,6)]))) (RN (RL (4,[(1,0,4),(3,3,5)])) (RL (0,[(0,3,4),(1,5,0),(2,0,5)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(0,3,4),(3,0,2),(0,6,3)]))) (RL (0,[(0,3,4),(1,2,5)]))) (RN (RL (0,[(0,3,4),(1,0,5),(1,2,6)])) (RL (0,[(3,2,3)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (0,[(0,3,4),(0,2,3),(0,0,2)]))) (RL (0,[(2,3,4),(2,0,1)]))) (RN (RL (3,[(1,2,3)])) (RL (0,[(1,0,4)])))) (RN (RN (RN (RL (3,[(0,2,3)])) (RL (1,[(0,2,3),(1,0,5)]))) (RL (0,[(0,3,4),(1,2,5),(3,0,6)]))) (RN (RL (0,[(0,3,4),(2,0,5)])) (RL (0,[(0,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,3,4),(3,0,2)]))) (RL (5,[(0,1,2),(1,5,3)]))) (RN (RL (6,[(0,0,2)])) (RL (0,[(1,2,4),(2,5,0)])))) (RN (RN (RN (RL (21,[])) (RL (0,[(0,3,4),(1,1,5)]))) (RL (1,[(3,0,4)]))) (RN (RL (1,[(0,2,3),(3,1,2)])) (RL (1,[(0,2,4)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (0,[(0,3,4),(1,2,5),(0,2,3)]))) (RL (1,[(2,2,3),(0,0,1)]))) (RN (RL (1,[(0,2,3),(2,2,3)])) (RL (1,[(1,1,3),(0,5,2)])))) (RN (RN (RN (RL (8,[(1,0,1)])) (RL (0,[(2,3,4),(1,0,2)]))) (RL (3,[(0,0,1),(1,4,2)]))) (RN (RL (0,[(1,0,2)])) (RL (0,[(2,0,1),(3,5,4)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,3,4),(3,5,1),(1,0,5)]))) (RL (0,[(0,3,4),(1,1,2)]))) (RN (RL (2,[(0,0,2),(1,4,1)])) (RL (0,[(2,0,4)])))) (RN (RN (RN (RL (11,[])) (RL (1,[(2,2,3),(3,0,1)]))) (RL (2,[(0,0,2),(0,0,3)]))) (RN (RL (0,[(3,0,2)])) (RL (0,[(0,3,4),(1,0,5),(2,3,6)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (1,[(0,2,3),(0,2,4)]))) (RL (0,[(1,2,4),(0,5,3)]))) (RN (RL (0,[(0,3,4),(3,0,3),(2,1,5)])) (RL (0,[(3,0,3)])))) (RN (RN (RN (RL (3,[(0,0,1)])) (RL (15,[(0,3,4)]))) (RL (0,[(0,0,4)]))) (RN (RL (10,[(0,3,4)])) (RL (7,[(0,2,3),(3,0,2)])))))))))
def stop_t : Tabs := (160,116,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (23,31)) (RL (11,43))) (RN (RL (58,59)) (RL (3,51)))) (RN (RN (RL (42,43)) (RL (17,49))) (RN (RL (7,15)) (RL (45,41))))) (RN (RN (RN (RL (12,9)) (RL (16,48))) (RN (RL (34,35)) (RL (38,52)))) (RN (RN (RL (58,50)) (RL (11,15))) (RL (57,59))))) (RN (RN (RN (RN (RL (12,5)) (RL (27,59))) (RN (RL (57,53)) (RL (7,6)))) (RN (RN (RL (34,32)) (RL (22,6))) (RL (34,2)))) (RN (RN (RN (RL (44,40)) (RL (23,39))) (RN (RL (13,5)) (RL (34,4)))) (RN (RN (RL (18,50)) (RL (16,8))) (RL (16,5)))))) (RN (RN (RN (RN (RN (RL (29,31)) (RL (27,51))) (RN (RL (16,2)) (RL (24,8)))) (RN (RN (RL (56,40)) (RL (14,47))) (RN (RL (20,4)) (RL (25,9))))) (RN (RN (RN (RL (34,50)) (RL (21,52))) (RN (RL (22,52)) (RL (18,48)))) (RN (RN (RL (44,37)) (RL (19,48))) (RL (17,1))))) (RN (RN (RN (RN (RL (27,15)) (RL (56,9))) (RN (RL (38,6)) (RL (57,43)))) (RN (RN (RL (45,47)) (RL (56,50))) (RL (12,6)))) (RN (RN (RN (RL (44,41)) (RL (56,8))) (RN (RL (16,0)) (RL (26,10)))) (RN (RN (RL (56,41)) (RL (11,2))) (RL (38,39))))))) (RN (RN (RN (RN (RN (RN (RL (27,31)) (RL (17,32))) (RN (RL (20,52)) (RL (18,49)))) (RN (RN (RL (30,31)) (RL (38,36))) (RN (RL (28,15)) (RL (24,10))))) (RN (RN (RN (RL (17,48)) (RL (57,41))) (RN (RL (14,15)) (RL (23,52)))) (RN (RN (RL (56,49)) (RL (7,5))) (RL (34,10))))) (RN (RN (RN (RN (RL (42,10)) (RL (3,32))) (RN (RL (21,48)) (RL (27,35)))) (RN (RN (RL (58,54)) (RL (24,1))) (RL (45,37)))) (RN (RN (RN (RL (56,53)) (RL (42,40))) (RN (RL (3,2)) (RL (3,8)))) (RN (RN (RL (58,43)) (RL (21,5))) (RL (19,35)))))) (RN (RN (RN (RN (RN (RL (34,33)) (RL (27,48))) (RN (RL (13,40)) (RL (3,33)))) (RN (RN (RL (42,41)) (RL (16,9))) (RN (RL (16,1)) (RL (3,0))))) (RN (RN (RN (RL (14,10)) (RL (57,49))) (RN (RL (14,6)) (RL (62,63)))) (RN (RN (RL (38,50)) (RL (17,0))) (RL (19,51))))) (RN (RN (RN (RN (RL (3,35)) (RL (27,43))) (RN (RL (20,5)) (RL (11,9)))) (RN (RN (RL (24,9)) (RL (16,32))) (RL (11,10)))) (RN (RN (RN (RL (3,1)) (RL (42,2))) (RN (RL (38,37)) (RL (7,39)))) (RN (RN (RL (30,15)) (RL (24,0))) (RL (38,54)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0:=[([w6,w24,w54,w7],[4,7,50,68,41,118,119]),([w17,w79,w24,w7],[22,16,28,14,121])]
noncomputable def stop_D3:=(BL stop_G3x0)
theorem stop_C3x0 : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_C3x0)
noncomputable def stop_G4x0:=[([w79,w24,w0,w7,w4],[14,28,104,38,22,50,118,7,0]),([w14,w24,w7,w4],[4,133,14,28,9,16,38,50,7,118]),([w17,w6,w24,w7],[22,7,4,133,28,50,35,68,14,118,0]),([w6,w43,w24,w3],[2,9,35,28,41,68,14,22,133,118]),([w14,w8,w7,w22,w4],[14,9,7,133,15,28,4]),([w6,w10,w8,w54,w7],[4,9,7,50,117,68,41,118,119,0]),([w17,w6,w24,w128,w3],[14,35,28,22,41,3,2,16,118]),([w17,w79,w6,w24,w3],[22,35,28,14,16,70,3,2,118,0])]
noncomputable def stop_D4:=(BL stop_G4x0)
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_C4x0)
noncomputable def stop_G5x0:=[([w19,w6,w1,w0,w7,w22],[7,5,9,1,122,10,50,14]),([w19,w6,w1,w0,w7,w88],[9,5,2,1,122,11,50,14,118,136]),([w38,w14,w8,w7,w4],[12,6,50,7,38,20,31,14,117,15,4,249,148,128,133]),([w6,w1,w0,w49,w22],[133,9,7,5,26,30,11,50,1,43,48,31,118,136,154]),([w14,w1,w0,w7,w22,w4],[7,10,15,1,30,133,11,4,5,117,0]),([w14,w10,w8,w7,w4],[133,118,20,7,9,4,28,6,36,182,0]),([w107,w6,w2,w1,w0,w7],[10,9,1,7,5,123,4,122,118]),([w107,w5,w2,w1,w0,w7],[12,3,1,7,44,123,118,55,122])]
noncomputable def stop_G5x1:=[([w44,w6,w1,w0,w22,w4],[9,5,8,3,122,15,27,2,1,10,14,118]),([w6,w10,w1,w54,w0,w7],[4,9,5,7,1,122,117,48,0]),([w15,w14,w8,w7,w4],[20,3,9,38,41,6,2,14,135,12,15,263,117,133]),([w14,w2,w1,w87,w7,w4],[4,5,12,6,1,52,118,117,9,35,68,61,36]),([w19,w6,w1,w0,w3,w22],[9,5,2,1,3,122,14,31,129])]
noncomputable def stop_G5x2:=[([w6,w83,w1,w0,w49,w7],[9,1,7,5,10,4,122,38,117,118]),([w19,w51,w2,w1,w0,w7],[9,1,7,5,4,123,122,118,154]),([w14,w6,w24,w3,w4],[133,4,35,14,2,41,118,9,22,24,16,28,0]),([w6,w51,w1,w0,w22,w4],[9,5,8,7,1,10,122,14,15,27,118]),([w6,w24,w128,w0,w3,w4],[14,35,38,28,3,22,41,2,118,16,24,119,0]),([w79,w6,w24,w0,w3,w4],[14,35,38,28,22,16,2,118,3,110,70,24,119,0])]
noncomputable def stop_G5x3:=[([w6,w2,w8,w54,w7,w4],[9,58,7,72,4,22,117,32,28,36,0]),([w5,w2,w8,w54,w7,w4],[12,58,3,21,7,72,127,13]),([w43,w2,w8,w7,w4],[144,118,9,20,7,117,6,68,36]),([w158,w6,w127,w0,w4],[150,6,50,38,14,46,9,23,15,244,208,133,118]),([w6,w24,w0,w3,w27],[133,2,14,118,38,70,33,22,35,28,257,119]),([w6,w24,w0,w7,w4],[133,4,7,14,28,30,152,35,118,0]),([w58,w6,w0,w7,w22,w4],[9,5,8,7,1,122,14,36,10,27,28,118]),([w65,w10,w1,w0,w7],[133,118,1,9,7,4,27,117,121]),([w120,w51,w1,w0,w7,w4],[7,5,8,17,9,1,10,122,14,15,27])]
noncomputable def stop_G5x4:=[([w47,w2,w8,w7,w4],[4,9,58,7,38,14,32,31,156,15,135,133,117]),([w6,w10,w1,w0,w87,w7],[9,48,5,7,26,50,117,118,68,16,134]),([w14,w53,w1,w7,w4],[118,32,1,16,5,9,20,7,10,6,119,36]),([w6,w43,w10,w8,w3],[118,119,9,2,28,35,127,20,117,68,0]),([w17,w6,w10,w8,w7],[133,118,14,9,7,28,4,68,117,27,0])]
noncomputable def stop_G5x5:=[([w14,w97,w1,w7,w4],[32,20,1,7,15,16,53,26,31,10,5,6,40,39,119]),([w6,w1,w0,w7,w140,w31],[9,5,7,1,8,20,122,14,15,154]),([w6,w1,w0,w49,w7,w22],[9,5,7,1,10,122,14,38,11,117,154]),([w17,w6,w24,w3],[133,14,3,2,28,16,22,35,118,70,0]),([w14,w83,w1,w0,w7,w4],[9,4,35,1,7,117,118,15,122,120]),([w19,w73,w6,w1,w0,w7],[9,5,7,1,48,122,20,14,154,136]),([w19,w14,w10,w1,w0,w7],[9,50,1,7,20,48,11,31,118,117,119]),([w6,w8,w0,w7,w22,w4],[8,9,14,7,133,28,38,5,36,117,121,118,0])]
noncomputable def stop_D5:=(BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BL stop_G5x2) (BL stop_G5x3))) (BN (BL stop_G5x4) (BL stop_G5x5)))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LN (LL stop_B stop_W stop_I4 stop_C5x2) (LL stop_B stop_W stop_I4 stop_C5x3))) (LN (LL stop_B stop_W stop_I4 stop_C5x4) (LL stop_B stop_W stop_I4 stop_C5x5)))
noncomputable def stop_G6x0:=[([w15,w6,w8,w0,w7,w4],[150,6,3,38,9,14,135,2,33,15,31,133,5,134,118,0]),([w14,w6,w10,w1,w3,w29],[118,9,35,67,20,2,26,68,16,119,24,1,5,204,48,53,49,122]),([w6,w1,w0,w7,w22,w4],[9,5,10,26,7,30,11,50,117,203,162,1,15,121,122,118,0]),([w6,w1,w0,w7,w88,w4],[133,2,5,62,9,26,30,11,43,3,1,105,118,147,120,121,0]),([w6,w10,w1,w0,w49,w7],[133,1,48,9,7,43,26,30,20,40,50,10,118,146,5,0]),([w151,w6,w2,w1,w0,w3,w4],[2,1,6,27,9,10,17,18,4,24,16,52,35,14,36,120,130]),([w62,w44,w6,w1,w0,w3,w4],[9,5,3,8,10,48,15,27,2,1,122,20,31,14,0]),([w106,w6,w2,w1,w0,w7,w4],[9,1,6,27,7,8,4,117,35,10,36,120,118]),([w106,w5,w2,w1,w0,w7,w4],[12,1,6,3,21,77,7,127,54,118])]
noncomputable def stop_G6x1:=[([w63,w14,w2,w1,w7,w4],[144,156,6,10,9,7,4,1,26,36,117,135,0]),([w19,w14,w2,w1,w0,w7,w4],[9,20,32,1,7,6,31,11,118,4,10,36,71,207,120,0]),([w6,w1,w0,w3,w22,w4],[117,10,2,5,9,3,26,17,122,1,11,43,8,105,118,35,121,147,129,0]),([w6,w1,w0,w3,w233,w4],[119,40,15,5,31,33,26,23,39,9,2,146,1,118,6,121,134]),([w19,w5,w20,w1,w0,w3,w22],[17,12,55,2,1,122,11,30,3,22,19,123,129,118,0]),([w6,w10,w1,w0,w37,w7],[133,4,5,9,7,43,26,33,50,1,48,10,40,117,118,146]),([w6,w2,w127,w0,w4],[208,7,121,8,38,14,42,4,46,118,17,133,135,117,129,0]),([w6,w10,w8,w0,w3,w27],[133,118,8,2,9,28,20,38,119,70,30,6,5,0]),([w6,w1,w0,w102,w7,w4],[133,15,5,7,26,33,39,8,50,1,35,40,146,118,10,121]),([w19,w13,w2,w1,w0,w7,w4],[12,3,4,32,1,7,39,45,6,11,118,10,20,122,123])]
noncomputable def stop_G6x2:=[([w62,w6,w1,w0,w3,w4,w27],[2,1,35,33,31,15,122,27,9,5,121,11,14,129,118,119]),([w6,w1,w0,w7,w140,w4],[133,15,5,7,26,30,31,48,39,50,1,40,146,6,118,136,0]),([w6,w20,w8,w0,w3,w4],[118,117,38,2,15,14,28,41,22,35,119,30,5]),([w15,w14,w6,w8,w3,w4],[157,6,135,2,12,38,8,31,119,20,41,15,117,14,148,0]),([w14,w6,w10,w8,w3,w4],[133,118,35,15,2,20,41,4,24,28,6,0]),([w38,w6,w8,w0,w7,w4],[150,6,8,12,14,7,117,15,61,31,135,4,50,30,5,133,0]),([w6,w10,w8,w0,w7,w4],[133,152,15,20,7,28,30,118,6,5,0])]
noncomputable def stop_G6x3:=[([w19,w6,w10,w1,w0,w3,w7],[9,1,2,48,5,33,122,20,118,120,136,0]),([w44,w6,w10,w1,w0,w3,w27],[15,5,33,48,60,2,1,122,9,27,118,20,29]),([w44,w6,w20,w1,w0,w3,w4],[15,5,2,33,35,122,27,1,118,0]),([w6,w43,w2,w8,w3,w4],[121,127,9,20,2,28,61,8,119,117,36,0]),([w43,w5,w2,w8,w3,w4],[118,117,12,119,2,19,13,28,128,121]),([w166,w6,w10,w1,w0,w7,w4],[7,5,30,15,1,122,11,48,20,27,6,14,118,147]),([w119,w2,w1,w0,w7,w4],[121,20,6,135,10,7,15,53,117,133,41,14,1,118]),([w19,w34,w6,w2,w1,w0,w7],[9,1,7,6,5,4,123,8,122,36,53,118,0]),([w6,w43,w10,w1,w0,w3],[152,127,2,91,11,35,9,20,63,1,119,0]),([w19,w34,w5,w2,w1,w0,w7],[12,1,21,3,7,6,44,123,39,8,118,154])]
noncomputable def stop_G6x4:=[([w6,w10,w1,w0,w7,w29],[133,118,27,7,9,43,4,35,117,68,53,38,26,121,122,0]),([w6,w2,w1,w0,w87,w7,w4],[9,5,6,7,4,26,32,117,118,30,55,35,36,52,123,0]),([w5,w2,w1,w0,w87,w7,w4],[12,45,25,6,3,7,72,127,118,39,117]),([w6,w10,w1,w0,w3,w104],[133,2,27,9,35,48,1,33,11,101,4,26,10,43,163,40,180,117]),([w6,w24,w0,w3,w4],[133,38,14,3,16,28,2,22,35,118,70,184,119,0]),([w188,w2,w1,w0,w7,w4],[121,123,6,9,10,5,4,7,136,127,37]),([w47,w2,w1,w0,w7,w4],[156,6,48,10,9,135,7,122,30,15,31,5,0]),([w51,w2,w1,w0,w7,w4],[144,15,5,8,48,17,1,9,40,10,7,118,121,14,77,27,147,122,0]),([w6,w120,w51,w1,w0,w3,w4],[9,5,35,8,2,1,10,122,31,14,15,27,0]),([w19,w15,w6,w1,w0,w7,w4],[9,5,33,123,2,1,6,31,10,14,36,53,120,118,0]),([w65,w6,w10,w1,w0,w3],[118,119,1,2,9,127,35,11,121,117,0])]
noncomputable def stop_G6x5:=[([w14,w2,w8,w7,w4],[156,148,38,6,7,15,14,4,144,118,119,128,0]),([w19,w72,w6,w2,w1,w0,w7],[9,1,7,5,4,6,123,122,36,53,118,154,0]),([w19,w72,w5,w2,w1,w0,w7],[12,1,3,7,44,6,123,39,118,55,154,122,0]),([w19,w38,w6,w1,w0,w7,w4],[9,5,6,7,1,4,30,123,10,12,55,122,14,36,53,31,154]),([w17,w6,w10,w1,w0,w7],[152,122,11,5,9,1,7,10,4,117,91,118,0]),([w19,w5,w2,w1,w0,w3,w22],[12,18,3,1,2,8,123,122,5,13,55,22,58,6,19,129,117,0])]
noncomputable def stop_G6x6:=[([w17,w6,w2,w8,w7,w4],[144,118,9,4,7,22,6,117,14,27,28,30,36,121,0]),([w17,w5,w2,w8,w7,w4],[118,117,12,6,37,13,22,7,72,54,28,3,127,121,0]),([w6,w10,w1,w0,w7,w22,w4],[5,15,25,30,122,11,203,1,4,8,118,0]),([w6,w2,w1,w0,w49,w7,w31],[9,1,7,5,8,4,10,122,26,38,118,123,0]),([w6,w83,w1,w0,w3,w7,w4],[2,1,8,9,5,10,117,118,36,129,147,130]),([w6,w20,w1,w0,w3,w22,w4],[2,1,8,9,5,10,11,117,30,14,36,129,118,120]),([w6,w10,w1,w0,w3,w103],[119,40,9,2,4,1,33,43,5,134,106,48,146,118,62,14,117]),([w5,w2,w1,w0,w49,w7,w31],[12,3,1,7,44,8,123,103,118,55,77,102,122,0])]
noncomputable def stop_G6x7:=[([w15,w14,w1,w0,w7,w4],[269,6,9,20,10,135,40,2,12,15,41,3,1,33,133,120,0]),([w58,w6,w10,w0,w3,w27],[118,119,2,5,8,70,35,122,120,30,20,28,6,121]),([w95,w35,w1,w0,w7,w4],[127,10,9,40,49,7,26,39,32,30,129,24,15,5,123,136]),([w58,w6,w10,w0,w7,w4],[133,118,1,15,7,30,20,5,4,28,6,121,0]),([w58,w6,w20,w0,w3,w4],[118,1,122,15,2,119,129,30,8,28]),([w14,w6,w53,w1,w3,w4],[118,119,5,9,2,35,24,6,135,70,36,117,120,0])]
noncomputable def stop_G6x8:=[([w73,w6,w1,w0,w7,w4],[133,5,9,7,20,60,26,43,31,33,50,1,40,147,121,134,0]),([w44,w6,w2,w8,w0,w3,w4],[38,65,15,2,14,18,41,4,61,3,20,35,5,24,117,119,121,118]),([w14,w2,w1,w0,w7,w4,w31],[20,9,32,1,7,10,31,11,4,118,8,15,66,6,135,156,120,119,0]),([w14,w2,w1,w0,w7,w4,w28],[4,9,11,10,2,1,133,118,49,15,117]),([w66,w1,w0,w7,w4],[123,15,27,17,221,50,135,4,1,10,6,14,7]),([w17,w6,w10,w8,w3],[119,28,127,185,14,3,2,70,121,27,9,117,0]),([w13,w2,w1,w0,w7,w4,w31],[12,3,32,1,4,7,10,45,122,118,20,38,6,123]),([w6,w97,w1,w0,w7,w4],[150,6,9,5,10,30,7,135,32,31,122,14,15,118,119,117,0]),([w5,w97,w1,w0,w7,w4],[117,39,12,8,87,30,44,13,19,90,129,32,7,127,120])]
noncomputable def stop_G6x9:=[([w38,w14,w1,w0,w7,w4],[275,6,12,117,20,7,10,40,15,31,120,30,50,1,133,0]),([w14,w2,w8,w3,w7,w4],[156,20,6,38,2,15,135,148,18,118,133,117,144,0]),([w6,w2,w1,w54,w0,w7,w4],[9,5,6,7,1,4,123,117,30,36,53,11,118,0]),([w5,w2,w1,w54,w0,w7,w4],[12,6,21,3,1,7,127,39,11,5,123,117,121,118,0]),([w14,w10,w1,w0,w7,w4],[133,182,20,7,9,11,1,30,10,48,36,68,120,0]),([w6,w96,w10,w1,w0,w3],[118,122,1,2,48,9,127,3,11,31,136,120]),([w47,w2,w8,w3,w4],[119,14,127,38,9,2,24,186,4,58,36,117,0]),([w6,w47,w2,w8,w3,w4],[121,119,9,8,2,4,38,58,117,127,24,36,0])]
noncomputable def stop_G6x10:=[([w5,w20,w1,w0,w234,w4],[117,43,12,8,25,7,17,55,64,63,13,141,129,133,131,124,121]),([w6,w200,w1,w0,w7,w4],[207,118,1,15,7,30,4,5,120,55,122,121]),([w6,w35,w1,w0,w7,w4],[123,26,15,7,39,135,10,49,40,30,129,24,32,5,136]),([w6,w82,w1,w0,w7,w4],[118,1,123,2,135,9,8,5,129,3,36]),([w5,w35,w1,w0,w7,w4],[117,39,12,51,87,49,19,30,8,129,32,7,134,44,122,120]),([w121,w2,w1,w0,w7,w4],[127,8,9,39,26,7,40,129,5,123,24,121,136,118]),([w62,w6,w1,w0,w3,w4],[117,43,2,129,1,122,3,17,26,10,121,11,40,35,118])]
noncomputable def stop_G6x11:=[([w6,w53,w1,w0,w7,w4],[118,135,10,9,7,5,6,35,32,117,30,36,26,123,0]),([w6,w83,w1,w0,w7,w4],[118,1,9,10,5,7,11,117,8,147,121,233,130,0]),([w15,w6,w1,w0,w7,w4,w31],[9,4,5,10,2,1,123,8,31,3,14,15,27,6,153]),([w74,w6,w1,w0,w7,w4],[123,26,15,33,24,39,7,1,40,10,129,5,135,32]),([w6,w98,w1,w0,w7,w4],[133,118,1,15,2,5,30,11,120,147]),([w5,w53,w1,w0,w7,w4],[118,117,43,12,6,55,25,7,129]),([w6,w2,w1,w0,w7,w139,w4],[9,5,8,7,1,6,4,117,20,10,14,36,123]),([w19,w6,w10,w1,w0,w3],[133,118,1,2,9,48,11,31,10,3,41,20,136]),([w5,w2,w1,w0,w7,w139,w4],[12,6,21,1,77,3,7,127,5,22,11,117,121]),([w43,w2,w1,w0,w7,w4],[123,121,20,9,5,6,7,1,8,117,91,0])]
noncomputable def stop_G6x12:=[([w65,w2,w1,w0,w7,w4],[118,1,121,52,135,6,117,7,9,8,163,0]),([w30,w6,w2,w8,w7,w4],[144,121,8,9,38,7,135,58,22,14,1,117,36,0]),([w30,w5,w2,w8,w7,w4],[144,13,121,3,8,7,37,21,58,22,1,67,127]),([w47,w5,w2,w8,w3,w4],[119,121,13,8,2,21,128,58,19,117]),([w15,w6,w1,w0,w3,w4,w104],[12,27,33,4,1,2,24,119,17,15,31,52,14,53,128])]
noncomputable def stop_G6x13:=[([w19,w6,w10,w1,w0,w7],[118,1,9,48,50,11,31,7,30,20,25,5,133,8,10,237,162,154,0]),([w6,w1,w0,w3,w7,w22,w4],[9,5,8,2,1,10,122,3,14,36,129,117,118,0]),([w33,w6,w10,w1,w0,w7],[133,118,1,2,9,48,5,117,50,62,35,146]),([w185,w20,w1,w0,w3,w22,w4],[9,5,8,2,1,43,17,117,30,3,22,129,122,118]),([w14,w2,w1,w7,w4,w29],[118,32,52,9,27,163,156,7,1,4,102,6,5,68,36,117,0]),([w63,w6,w2,w8,w7,w4],[144,121,8,9,7,58,135,38,22,14,1,117,36,0]),([w63,w5,w2,w8,w7,w4],[144,13,121,8,3,7,58,21,37,22,1,127]),([w6,w1,w0,w3,w22,w4,w27],[9,5,2,1,8,11,122,30,17,14,15,27,60,129,118,0])]
noncomputable def stop_G6x14:=[([w38,w6,w1,w0,w7,w4,w31],[12,5,7,10,1,4,123,8,55,14,15,27,31,6,122,120,0]),([w147,w6,w1,w0,w7,w4],[144,5,9,6,7,1,30,10,24,32,26,40,39,146,123,118,121]),([w15,w6,w8,w0,w3,w4,w27],[2,14,61,41,8,133,9,31,33,118,5,15,65,6,121,123,119,157]),([w17,w5,w2,w24,w3],[119,128,28,19,37,140,22,56,42,16,3,0]),([w170,w20,w1,w0,w3,w4],[122,129,2,1,11,43,119,63,23,10,118,14,40,27])]
noncomputable def stop_D6:=(BN (BN (BN (BL stop_G6x0) (BN (BL stop_G6x1) (BL stop_G6x2))) (BN (BN (BL stop_G6x3) (BL stop_G6x4)) (BN (BL stop_G6x5) (BL stop_G6x6)))) (BN (BN (BN (BL stop_G6x7) (BL stop_G6x8)) (BN (BL stop_G6x9) (BL stop_G6x10))) (BN (BN (BL stop_G6x11) (BL stop_G6x12)) (BN (BL stop_G6x13) (BL stop_G6x14)))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LN (LL stop_B stop_W stop_I5 stop_C6x1) (LL stop_B stop_W stop_I5 stop_C6x2))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x3) (LL stop_B stop_W stop_I5 stop_C6x4)) (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8)) (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LL stop_B stop_W stop_I5 stop_C6x10))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x11) (LL stop_B stop_W stop_I5 stop_C6x12)) (LN (LL stop_B stop_W stop_I5 stop_C6x13) (LL stop_B stop_W stop_I5 stop_C6x14)))))
noncomputable def stop_G7x0:=[([w105,w6,w2,w1,w0,w3,w4],[118,128,1,15,2,4,11,24,122,132,32,129]),([w108,w6,w2,w1,w0,w3,w4],[117,153,2,27,1,15,18,75,118,51,10,131,48,14,121,122,0]),([w6,w10,w8,w0,w3,w4],[133,28,17,14,260,3,38,20,2,119,16,5,36,121,120,127,0]),([w5,w69,w2,w8,w0,w3,w4],[127,128,13,47,8,21,2,6,224,37,22,148,19,1]),([w5,w20,w2,w8,w0,w3,w4],[119,117,131,28,37,22,2,19,8,41,129,1,128,120,132,0])]
noncomputable def stop_G7x1:=[([w6,w10,w1,w0,w37,w3],[119,33,134,26,258,4,10,2,1,9,62,11,117,146,142,0]),([w19,w6,w2,w1,w0,w3,w4],[118,123,1,9,2,4,6,18,41,20,11,31,10,71,121,122,175,119,0]),([w6,w10,w1,w0,w3,w4,w27],[118,119,1,15,2,122,20,9,120,30,11,5,35,121,132]),([w44,w6,w2,w1,w0,w3,w4],[123,15,27,8,2,1,10,18,48,210,24,41,153,20,14,52,65,118,121,119,122,0]),([w44,w5,w2,w1,w0,w3,w4],[123,131,1,3,21,18,89,49,99,12,41,122,210,47,124,143,132]),([w6,w2,w1,w0,w3,w4,w143],[118,119,1,15,2,52,122,121,30,132,128]),([w15,w6,w5,w8,w0,w3,w4],[150,127,2,13,3,22,43,8,19,117,119,57,37,61,1,118,166]),([w152,w5,w2,w1,w0,w4],[140,131,1,3,145,130,4,12,5,16,132,120,138,124,143])]
noncomputable def stop_G7x2:=[([w38,w6,w1,w0,w3,w7,w4],[117,10,2,1,9,122,120,4,6,33,26,5,150,55,3,235,36,134,121]),([w6,w10,w1,w0,w3,w7,w4],[133,1,2,15,4,27,10,33,191,120,20,14,0]),([w63,w6,w2,w1,w0,w7,w4],[144,121,6,10,9,7,5,135,117,1,8,120,149,0]),([w72,w6,w2,w1,w0,w7,w4],[144,15,27,1,7,4,10,77,40,153,118,122,6,32,30,48,14,71,147,121,0]),([w63,w5,w2,w1,w0,w7,w4],[117,121,8,12,21,6,127,19,45,3,1,5,7,13,119,120,147,149,118,122,0]),([w72,w5,w2,w1,w0,w7,w4],[144,13,54,3,21,7,8,1,122,118,30,51,6,32,5,22,77,79,121,147,0])]
noncomputable def stop_G7x3:=[([w6,w1,w0,w3,w102,w4],[119,31,246,1,16,134,8,4,6,9,3,2,23,14,20,10,146,0]),([w6,w1,w0,w3,w88,w4],[133,1,60,3,2,27,259,9,10,11,14,62,162,119,142,136,0]),([w6,w2,w8,w0,w3,w4,w50],[118,119,41,47,117,12,2,121,30,1,36,128,129,0]),([w47,w5,w2,w1,w0,w3,w4],[121,119,6,117,12,2,8,21,19,1,5,128,0]),([w96,w5,w2,w1,w0,w3,w4],[118,123,3,1,12,117,6,60,32,55,7,39,139,138,120]),([w51,w5,w2,w1,w0,w3,w4],[119,122,25,13,47,8,34,12,1,21,17,23,51,118,63,138,130]),([w5,w2,w1,w0,w3,w22,w4],[123,117,13,25,34,2,18,57,44,3,17,55,1,64,11,8,139,138,129,132,0]),([w156,w5,w2,w1,w3,w4],[119,126,3,124,1,128,11,132,16,4,12,7,120]),([w15,w6,w1,w0,w3,w7,w4],[123,26,2,10,33,135,9,205,6,120,5,1])]
noncomputable def stop_G7x4:=[([w15,w6,w8,w0,w3,w4],[127,38,3,2,14,168,20,61,8,15,17,31,119,46,5,121,117,148,161,0]),([w15,w6,w1,w0,w3,w4,w27],[123,26,2,33,5,60,9,52,63,65,254,120,31,119,130,157,121,0])]
noncomputable def stop_G7x5:=[([w6,w20,w1,w0,w3,w4,w27],[118,1,2,35,5,9,8,4,41,119,11,33,120,65,60,261,152,136,0]),([w5,w20,w8,w0,w3,w4],[117,131,35,17,3,2,37,22,8,128,38,28,55,121,120,129,132,0]),([w19,w6,w2,w1,w0,w7,w4],[118,1,9,171,7,5,31,53,32,30,4,11,123,10,50,20,15,6,71,121,135,175,0]),([w30,w6,w2,w1,w0,w7,w4],[121,123,8,9,5,4,7,49,10,6,136,1,120,149,0]),([w33,w6,w2,w1,w0,w7,w4],[118,1,123,2,5,9,135,8,146,136,32,10,6,36,0]),([w34,w6,w2,w1,w0,w7,w4],[144,15,27,1,7,4,10,153,40,118,33,122,32,48,14,75,71,121,135,0]),([w119,w6,w2,w1,w0,w3,w4],[121,119,20,6,2,9,8,10,26,1,117,127,24,0]),([w19,w5,w2,w1,w0,w7,w4],[118,1,3,32,12,21,6,7,11,19,30,171,44,123,8,53,79,175,121,117,0]),([w30,w5,w2,w1,w0,w7,w4],[127,121,122,29,12,21,49,7,6,1,5,117,120,147,149,0]),([w33,w5,w2,w1,w0,w7,w4],[118,117,1,2,6,3,12,123,44,32,47,62,55,39,146]),([w34,w5,w2,w1,w0,w7,w4],[144,13,54,21,3,7,34,1,122,118,33,51,121,32,5,22,29,147,117,132,0])]
noncomputable def stop_G7x6:=[([w6,w2,w1,w0,w3,w7,w4,w31],[9,1,2,5,8,4,10,123,118,15,6,122,162,153,0]),([w17,w6,w2,w8,w3,w4],[119,41,28,127,20,189,9,2,4,121,27,32,65,61,36,117,0]),([w5,w2,w1,w0,w3,w7,w4,w31],[12,33,3,1,2,44,8,123,118,122,55,13,29,6,153]),([w17,w6,w5,w2,w8,w3,w4],[118,127,2,13,37,28,128,19,121,22,54,117,131,0]),([w17,w16,w2,w8,w3,w4],[119,117,41,28,3,271,23,22,14,27,58,4,12,7,36,128]),([w81,w20,w1,w0,w3,w4],[122,131,23,35,1,17,119,2,5,11,15,41,31,9,132,125,0]),([w113,w5,w2,w8,w3,w4],[119,13,17,28,128,23,124,126,4,3,7]),([w17,w6,w10,w1,w0,w3],[119,11,127,4,16,3,43,2,5,10,9,152,70,27,1,117,121,185,0]),([w174,w2,w1,w0,w3,w4],[119,122,131,23,18,1,16,3,7,126,132,124]),([w5,w20,w2,w1,w0,w3,w22,w4],[12,17,1,8,11,129,2,44,123,117,22,13,60,132,0])]
noncomputable def stop_G7x7:=[([w42,w2,w1,w0,w7,w4],[123,26,218,4,10,135,6,30,9,5,7,136,0]),([w6,w2,w1,w0,w3,w229,w4],[135,10,2,181,245,8,4,26,24,18,89,49,41,133,15,52,31,180,117,243]),([w6,w2,w1,w0,w3,w138,w4],[127,121,10,122,2,1,8,12,18,4,114,19,20,14,124,117]),([w6,w2,w8,w0,w3,w23,w4],[117,121,2,13,8,38,128,127,6,14,32,61,4,1,173,148]),([w5,w69,w2,w1,w0,w3,w4,w250],[12,18,1,19,8,2,44,128,13,47,129,123,4,33,35,22,67,118,122])]
noncomputable def stop_G7x8:=[([w6,w2,w1,w0,w7,w142,w4],[121,8,135,9,7,53,4,31,10,26,1,133,117,30,15,5,181,149,123,118,0]),([w42,w179,w6,w2,w0,w4],[123,14,15,39,1,4,56,121,38,7,24,42,117,46,8,30,35,48,118,149]),([w5,w2,w1,w0,w7,w142,w4],[117,121,53,12,21,8,127,19,1,3,26,22,7,13,44,119,147,149,122,118]),([w5,w2,w24,w0,w3,w4],[119,28,128,37,140,34,22,17,3,56,16,19,23,184,0]),([w14,w6,w2,w8,w3,w4],[148,179,24,2,6,38,15,46,14,4,41,119,118,16,135,0]),([w16,w6,w8,w0,w3,w4],[117,148,61,2,38,3,14,160,23,15,16,24,28,201,227]),([w6,w2,w8,w133,w3,w4],[148,135,38,2,274,61,18,15,14,17,4,5,28,128,124,276,265]),([w6,w2,w8,w9,w3,w4],[127,121,2,18,69,4,15,22,61,28,17,14,38,119,117,133]),([w16,w2,w8,w9,w3,w4],[117,3,2,69,42,192,127,18,17,23,15,14,119,28,121]),([w5,w2,w8,w132,w3,w4],[119,13,128,17,23,126,198,4,18,3,7,67,131])]
noncomputable def stop_G7x9:=[([w14,w2,w1,w0,w3,w7,w4],[156,135,10,6,2,15,120,33,1,41,133,20,49,117,144,0]),([w6,w2,w8,w0,w7,w4],[121,148,7,8,6,20,15,14,32,144,118,50,30,38,5,135,128,119,0]),([w42,w6,w2,w8,w0,w4],[121,135,7,8,38,15,61,46,118,119,133,32,17,5,117,0]),([w56,w15,w6,w1,w0,w3,w4],[150,119,17,15,3,127,27,2,14,66,157,145,118]),([w5,w2,w8,w0,w7,w4],[121,3,148,7,37,8,6,21,13,32,28,128,30,1,144,118,127,0])]
noncomputable def stop_G7x10:=[([w6,w2,w1,w0,w7,w61,w4],[121,135,8,9,7,4,31,10,6,26,1,123,117,30,15,133,129,149,118,0]),([w6,w2,w8,w0,w3,w4,w28],[133,118,15,2,17,119,4,28,46,18,31,38,5,117,127,121]),([w13,w2,w1,w0,w3,w7,w4],[117,121,6,10,12,18,122,2,120,1,20,134,4,3,37]),([w5,w2,w1,w0,w7,w61,w4],[117,121,8,12,21,6,127,19,1,3,122,26,22,7,13,147,149,118]),([w16,w2,w8,w0,w3,w4,w28],[161,117,3,14,273,42,16,23,2,28,128,5,15,131,118,137]),([w47,w2,w1,w0,w3,w4],[119,134,10,5,9,2,24,4,1,6,121,186,36,136,120,0]),([w6,w47,w2,w1,w0,w3,w4],[121,119,6,9,2,10,4,5,1,136,134,8,24,0]),([w6,w96,w2,w1,w0,w3,w4],[118,127,1,9,2,8,6,5,4,32,11,31,36,71,136,120,0]),([w6,w51,w2,w1,w0,w3,w4],[119,40,15,1,10,63,8,2,5,9,123,48,118,17,14,75,27,130,121,153,125,0])]
noncomputable def stop_G7x11:=[([w6,w10,w1,w0,w3,w29],[119,16,11,127,4,3,40,27,10,9,2,43,118,53,14,117,121,130,0]),([w5,w20,w1,w0,w3,w22,w4],[117,43,12,55,2,17,25,8,122,57,11,3,63,30,129,64,131,152,120,0])]
noncomputable def stop_G7x12:=[([w15,w13,w6,w1,w0,w3,w4],[117,129,8,19,12,157,3,122,6,20,37,1,61,38,52,127,120]),([w165,w5,w69,w2,w1,w0,w3,w4],[2,19,6,25,12,8,127,129,47,117,4,35,1,39,121])]
noncomputable def stop_G7x13:=[([w15,w14,w6,w1,w0,w3,w4],[157,135,10,2,8,12,24,120,20,6,119,1,41,31,117,164,0]),([w14,w6,w10,w1,w0,w3,w4],[133,204,24,20,2,9,41,11,120,1,48,36,0]),([w6,w2,w1,w0,w7,w4,w29],[118,121,72,135,52,163,7,27,6,117,123,149,0]),([w6,w2,w1,w0,w7,w4,w31],[118,1,7,5,8,9,4,31,11,10,162,123,50,32,20,72,66,6,170,121,135,0]),([w6,w2,w1,w0,w7,w4,w28],[118,123,2,1,30,5,9,4,10,11,122,20,62,206,119,120,134,0]),([w5,w2,w1,w0,w7,w4,w29],[118,127,47,12,3,121,72,54,117,6,147,120,149,122,0]),([w5,w2,w1,w0,w7,w4,w31],[118,1,3,7,32,21,8,44,162,12,11,19,123,72,88,6,170,147,121,117,0]),([w5,w2,w1,w0,w7,w4,w28],[118,122,1,12,30,3,2,44,21,123,11,62,206,126,136]),([w6,w2,w1,w0,w3,w4,w104],[119,40,9,2,27,1,180,101,33,24,4,26,163,48,53,128,160,155,136,0]),([w30,w6,w5,w2,w8,w3,w4],[117,121,119,13,37,2,8,19,22,1,67,128,21,0]),([w5,w2,w1,w0,w137,w23,w4],[144,129,29,1,13,21,85,122,121,33,32,26,22,118,34,67,120,134,126,132])]
noncomputable def stop_G7x14:=[([w149,w5,w2,w1,w0,w3,w4],[127,129,141,29,122,1,20,9,18,22,2,139,132]),([w15,w6,w1,w0,w7,w4],[120,2,1,8,205,4,6,123,27,31,33,20,10,150,15,135,14,0]),([w15,w42,w6,w1,w0,w4],[123,26,135,10,2,120,39,1,40,24,4,3,42,56,8,136,121]),([w15,w122,w5,w1,w0,w3,w4],[127,141,129,29,2,1,122,120,37,117]),([w62,w5,w2,w1,w0,w3,w4],[123,129,25,8,13,51,117,19,17,1,124,11,18,35,34,138,0])]
noncomputable def stop_G7x15:=[([w6,w2,w1,w0,w49,w7,w4],[144,5,15,7,48,26,30,39,1,40,146,118,122,32,6,10,66,121,149,0]),([w5,w2,w1,w0,w49,w7,w4],[144,21,1,3,30,25,12,7,39,51,122,103,6,118,32,44,8,88,121,149,0]),([w6,w2,w8,w55,w3,w4],[161,121,20,15,31,17,2,61,32,38,58,128,119,127]),([w6,w35,w1,w0,w3,w4],[119,134,10,26,9,2,49,24,150,56,42,8,32,36,125,120,118,0]),([w6,w125,w1,w0,w3,w4],[133,121,4,5,53,3,2,119,124,35,14,27,66,120,132]),([w6,w82,w1,w0,w3,w4],[127,3,2,5,123,40,8,4,39,9,1,56,118,14,66,120,125,121,0]),([w6,w5,w35,w1,w0,w3,w4],[150,119,8,2,12,49,43,117,129,5,37,0]),([w6,w5,w82,w1,w0,w3,w4],[118,117,43,1,12,2,134,3,6,120,131,129]),([w16,w2,w8,w55,w3,w4],[128,28,23,15,119,17,193,31,18,2,3,14,117,38,121]),([w16,w35,w1,w0,w3,w4],[119,117,40,39,16,56,18,23,26,6,5,24,66,120,137]),([w121,w2,w1,w0,w3,w4],[119,134,10,239,5,24,1,2,8,4,14,125,139,129,120,127,0])]
noncomputable def stop_G7x16:=[([w6,w2,w8,w0,w3,w7,w4],[121,135,8,2,15,38,6,148,133,118,117,14,33,5,144,0]),([w58,w6,w10,w0,w3,w4],[119,28,17,5,122,3,2,118,169,1,27,129,14,40,20,4,6,0]),([w5,w2,w8,w0,w3,w7,w4],[117,121,29,12,3,6,127,2,37,21,13,14,32,1,118,144,0]),([w6,w2,w8,w0,w3,w4,w27],[118,119,15,61,41,2,20,121,33,65,9,5,128,117,0]),([w6,w2,w1,w0,w37,w7,w4],[123,26,15,33,48,7,5,39,40,8,135,118,32,1,136,10,146,121,149,0]),([w77,w2,w1,w0,w7,w4],[127,123,4,247,25,3,30,15,5,7,8,6,32,120,0]),([w5,w2,w1,w0,w37,w7,w4],[122,25,12,33,57,51,39,44,8,134,117,7,21,3,118,32,29,121,149]),([w6,w2,w1,w0,w3,w4,w31],[118,123,9,2,1,4,10,5,8,18,11,31,41,20,24,6,170,122,125,121,117]),([w95,w35,w1,w0,w3,w4],[119,134,10,26,9,2,49,24,150,56,8,32,36,136,137,118,0])]
noncomputable def stop_G7x17:=[([w14,w6,w2,w1,w0,w3,w4,w28],[9,4,2,10,31,1,133,41,11,118,49,15,117,119,0]),([w38,w6,w1,w0,w7,w4],[12,6,1,236,10,120,20,52,117,48,30,26,5,147,50,31,150,7,15,122,0]),([w6,w10,w1,w0,w7,w4],[1,9,120,11,191,25,133,4,10,30,5,50,20,7,15,147,152,118,130,0]),([w6,w66,w1,w0,w3,w4],[123,26,120,8,2,1,135,10,4,39,42,56,40,24,121,125,0]),([w6,w20,w1,w0,w3,w4],[120,2,1,11,209,27,117,35,8,63,4,33,15,119,10,14,129,152,118,0]),([w95,w5,w35,w1,w0,w3,w4],[150,119,8,2,12,49,43,117,129,5,37,0]),([w6,w10,w1,w0,w3,w27],[2,1,11,120,256,60,133,5,35,20,10,63,25,33,9,119,118,152,0]),([w5,w52,w20,w1,w0,w3,w4],[119,129,11,117,43,55,8,120,76,64,141,124,132,130]),([w32,w17,w5,w2,w8,w3],[119,131,23,28,127,37,22,12,128,54,4,61,19,7,132,141,118,130]),([w73,w6,w1,w0,w3,w4],[122,266,119,60,4,16,31,1,10,27,20,11,3,2,14,125,134,129,0]),([w15,w6,w1,w0,w3,w4,w50],[117,123,26,2,75,12,3,1,17,51,31,10,120,5,129,118,130,157,164,127,0]),([w17,w5,w10,w2,w8,w3],[119,28,128,127,197,37,3,14,43,54,6,12,7,124,117,131,140,0])]
noncomputable def stop_G7x18:=[([w33,w6,w10,w1,w0,w3],[122,3,2,1,48,127,16,118,43,9,64,29,10,4,31,14,136,119,0]),([w17,w6,w2,w1,w0,w7,w4],[121,123,20,11,5,72,9,1,7,4,117,6,149,118,0]),([w19,w6,w2,w1,w0,w3,w7,w4],[9,1,2,5,6,4,123,118,122,10,33,36,171,0]),([w17,w5,w2,w1,w0,w7,w4],[117,121,6,21,11,12,122,127,5,1,7,72,147,149,118,0]),([w19,w5,w2,w1,w0,w3,w7,w4],[12,33,3,1,118,2,123,39,44,122,8,55,6,120,0])]
noncomputable def stop_G7x19:=[([w14,w2,w1,w0,w7,w4],[156,20,6,7,120,9,10,1,30,11,144,252,119,128,0]),([w14,w6,w2,w1,w3,w4,w29],[118,119,52,9,2,26,135,1,6,179,5,41,36,117,120,0]),([w42,w6,w66,w1,w0,w4],[123,26,135,10,120,39,1,40,24,7,4,42,56,8,121,136,0]),([w13,w2,w1,w0,w7,w4],[121,6,120,13,10,7,45,30,4,3,1,11,122,20,37,54,119,123,0]),([w15,w5,w69,w1,w0,w3,w4],[117,129,39,25,2,51,122,120,57,1,19,6,134,137]),([w15,w5,w20,w1,w0,w3,w4],[123,129,25,8,2,57,43,117,120,1,51,19,137]),([w44,w6,w2,w1,w0,w3,w4,w27],[9,1,4,24,8,2,5,33,123,15,118,35,10,122,121,119,0]),([w5,w193,w20,w1,w0,w3,w4],[152,117,12,35,17,2,11,128,63,1,37,55,8,120,0]),([w62,w5,w20,w1,w0,w3,w4],[117,43,129,25,8,89,49,17,35,3,122,63,51,11,57,120,152,131,0])]
noncomputable def stop_G7x20:=[([w6,w2,w1,w0,w3,w103,w4],[119,40,15,2,5,39,1,33,48,134,146,6,118,136,108,14,66,121,0]),([w5,w2,w1,w0,w3,w103,w4],[117,145,13,47,1,39,2,44,21,33,146,82,22,118,51,6,62,130,138]),([w117,w5,w20,w2,w1,w0,w3,w4],[12,19,41,8,11,2,1,129,119,117,22,152,131]),([w30,w6,w2,w8,w3,w4],[127,38,119,187,14,24,9,2,22,8,1,32,36,117,121,0]),([w65,w6,w2,w1,w0,w3,w4],[118,127,1,2,9,52,8,121,20,117,119,0]),([w15,w6,w1,w0,w3,w23,w4],[117,39,129,2,1,122,12,10,33,26,134,120,3,40,24,5,157,164,127]),([w65,w5,w2,w1,w0,w3,w4],[118,119,1,117,12,6,47,121,128,139]),([w30,w16,w2,w8,w3,w4],[117,119,38,42,3,268,22,14,18,58,1,61,4,7,36]),([w42,w6,w10,w1,w0,w4],[133,5,17,11,40,120,4,43,42,10,50,16,20,14,27,121,119,118]),([w94,w6,w10,w1,w0,w3],[119,11,120,122,27,8,3,16,43,10,40,20,14,121,132,118]),([w117,w5,w20,w1,w0,w3,w4],[152,117,12,19,2,41,128,1,11,17,22,8,120,131,129])]
noncomputable def stop_G7x21:=[([w111,w6,w1,w0,w3,w4],[121,123,3,8,2,10,5,24,4,14,124,120,127]),([w6,w53,w1,w0,w3,w4],[119,16,35,65,43,127,4,2,5,42,118,32,20,14,40,129,121,125,0]),([w74,w6,w1,w0,w3,w4],[119,134,10,250,4,5,24,1,9,2,8,32,14,125,127,0]),([w6,w98,w1,w0,w3,w4],[133,1,35,60,2,75,27,16,42,11,118,50,14,40,129,125,121,0]),([w6,w5,w53,w1,w0,w3,w4],[118,117,43,12,55,129,2,16,6,119,35,145,132,0]),([w74,w6,w5,w1,w0,w3,w4],[117,146,2,1,25,130,57,19,134,39,6,129,51,137]),([w5,w2,w1,w0,w23,w141,w4],[144,121,6,117,13,21,1,137,22,129]),([w38,w15,w6,w1,w0,w3,w4],[117,39,129,44,12,3,26,33,40,6,122,24,120,134,1,66,164,157]),([w6,w43,w2,w1,w0,w3,w4],[121,127,20,24,9,11,2,8,5,130,1,119,0]),([w43,w5,w2,w1,w0,w3,w4],[121,117,19,12,119,21,2,11,1,6,130,5,0]),([w16,w124,w1,w0,w3,w4],[117,145,4,11,26,16,42,5,40,75,6,9,121]),([w169,w35,w1,w0,w3,w4],[119,136,6,3,26,56,18,16,5,40,24,39,23,66,120,137])]
noncomputable def stop_G7x22:=[([w6,w10,w20,w1,w0,w3,w4],[122,25,129,2,11,63,119,5,43,10,120,17,30,40,209,118,169,0])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2)) (BN (BL stop_G7x3) (BN (BL stop_G7x4) (BL stop_G7x5)))) (BN (BN (BN (BL stop_G7x6) (BL stop_G7x7)) (BL stop_G7x8)) (BN (BN (BL stop_G7x9) (BL stop_G7x10)) (BL stop_G7x11)))) (BN (BN (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BN (BL stop_G7x14) (BL stop_G7x15))) (BN (BL stop_G7x16) (BL stop_G7x17))) (BN (BN (BL stop_G7x18) (BL stop_G7x19)) (BN (BL stop_G7x20) (BN (BL stop_G7x21) (BL stop_G7x22))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LL stop_B stop_W stop_I6 stop_C7x2)) (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7)) (LL stop_B stop_W stop_I6 stop_C7x8)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10)) (LL stop_B stop_W stop_I6 stop_C7x11)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13)) (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15))) (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LL stop_B stop_W stop_I6 stop_C7x17))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x18) (LL stop_B stop_W stop_I6 stop_C7x19)) (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LN (LL stop_B stop_W stop_I6 stop_C7x21) (LL stop_B stop_W stop_I6 stop_C7x22))))))
noncomputable def stop_G8x0:=[([w145,w5,w2,w1,w0,w3,w4],[119,121,3,131,1,125,132,12,5,126]),([w105,w5,w2,w1,w0,w3,w4],[128,131,18,45,13,11,122,12,19,4,27,16,7,125,123,0]),([w108,w5,w2,w1,w0,w3,w4],[117,34,122,18,3,1,12,17,216,13,45,47,8,4,27,85,22,120,125,0]),([w32,w5,w2,w1,w0,w37,w3],[119,51,1,134,25,21,23,2,34,6,12,131,42,130,29,10,24,57,73,137,136,146,129]),([w182,w2,w1,w0,w3,w4],[120,126,10,240,16,26,49,2,8,4,3,23,11,13,119,142,125,132])]
noncomputable def stop_G8x1:=[([w30,w6,w2,w1,w0,w3,w4],[127,10,119,4,2,5,9,24,121,49,42,8,187,1,32,36,86,120,136,155,151,0]),([w6,w2,w1,w55,w0,w3,w4],[121,123,20,17,31,15,24,5,2,32,10,53,27,58,130,124,145,127,0]),([w56,w6,w2,w1,w0,w3,w4],[119,121,15,20,2,10,53,27,18,132,24,14,80,127,120,145,128,124,126,0]),([w33,w6,w2,w1,w0,w3,w4],[123,18,2,4,1,127,8,9,11,39,5,56,118,10,48,31,14,64,71,120,136,121,160,119,0]),([w34,w6,w2,w1,w0,w3,w4],[123,15,27,17,24,119,248,4,1,60,10,11,2,32,14,71,120,130,134,0]),([w30,w16,w2,w1,w0,w3,w4],[117,119,10,194,16,18,6,5,1,52,4,137,3,2,86,120,125,159,124,0]),([w16,w2,w1,w55,w0,w3,w4],[119,122,31,23,15,11,53,16,5,121,124,10,61,27,58,193,137,120,125,158,117,0]),([w56,w16,w2,w1,w0,w3,w4],[119,177,3,15,11,52,10,128,18,23,27,2,14,80,117,132,130,121,137]),([w33,w16,w2,w1,w0,w3,w4],[122,134,18,26,3,2,117,1,39,11,16,6,10,4,23,64,71,131,158,160,130,137]),([w34,w16,w2,w1,w0,w3,w4],[122,119,23,17,27,15,40,18,16,26,24,75,11,4,46,10,71,158,160,117]),([w5,w2,w1,w0,w3,w4,w143],[122,124,17,19,13,6,3,131,128,4,12,11,1,7,125,120,0]),([w5,w190,w2,w1,w0,w3,w4],[119,124,23,130,11,13,6,140,4,3,37,1,7,143,120,125,138]),([w5,w2,w1,w0,w3,w4,w245],[123,131,3,1,126,130,132,4,12,5,11,16,7]),([w89,w78,w2,w1,w0,w3,w4],[140,131,1,63,3,119,11,132,130,4,17,16,7,125,120,0]),([w15,w5,w2,w8,w0,w3,w4],[127,29,18,2,3,22,230,59,37,19,17,13,117,57,148,1,126,124,119,131,161,0]),([w32,w5,w2,w8,w0,w3,w4],[119,131,23,46,18,37,19,34,2,22,128,132,4,118,57,109,1,28,123,143,124,141,120,161,0]),([w146,w5,w2,w1,w0,w3,w4],[128,137,11,119,1,132,4,131,3,7,126])]
noncomputable def stop_G8x2:=[([w167,w5,w2,w1,w0,w3,w4],[130,126,13,145,19,23,17,25,51,16,1,4,137,29,124]),([w175,w5,w2,w1,w0,w3,w4],[122,120,13,126,60,1,23,17,16,2,4,3,22,121,130,124,118,125,132]),([w5,w2,w1,w0,w3,w231,w4],[119,140,25,125,21,1,51,6,23,56,42,47,39,88,132,138,139,120]),([w5,w2,w1,w0,w3,w228,w4],[123,117,34,33,21,1,3,2,42,8,5,11,22,64,125,118,138,139])]
noncomputable def stop_G8x3:=[([w5,w2,w8,w0,w3,w4,w50],[128,131,47,117,12,17,37,22,28,8,4,38,3,1,7,119,129,167,132,124,143,121,0]),([w78,w5,w2,w8,w0,w3,w4],[128,21,28,13,119,117,213,46,8,83,3,1,7,124,143,131,121]),([w5,w2,w1,w0,w3,w102,w4],[119,130,19,25,57,134,8,39,56,42,3,1,51,16,29,138,139,125,120,0]),([w5,w2,w1,w0,w3,w88,w4],[123,25,122,57,13,34,18,140,2,17,1,64,16,3,11,29,62,138,139,130,142,126,0]),([w5,w2,w1,w55,w3,w4,w29],[122,131,145,17,12,23,1,4,124,11,5,3,16,22,7,25,126,130,132,0]),([w5,w2,w1,w0,w3,w4,w248],[119,124,23,127,47,16,132,12,45,4,9,128,24,7,121,120,125,131,138]),([w5,w2,w1,w0,w3,w4,w249],[123,131,16,1,126,2,11,12,29,4,122,5,24,23,19,132,130]),([w56,w15,w5,w2,w1,w0,w3,w4],[119,137,13,3,59,29,127,2,18,150,10,57,22,54,117,145,0])]
noncomputable def stop_G8x4:=[([w5,w10,w2,w8,w0,w3,w4],[119,28,128,13,22,17,140,232,34,46,3,16,43,1,7,131,124,143,141,0]),([w5,w10,w2,w1,w0,w37,w3],[119,130,25,51,6,134,34,16,3,56,42,1,73,47,10,23,62,11,120,137,136,0]),([w42,w6,w2,w1,w0,w3,w4],[123,26,135,10,178,120,2,18,1,8,4,151,136,0]),([w94,w6,w2,w1,w0,w3,w4],[119,15,11,27,123,120,4,2,8,121,42,56,1,32,24,14,132,125,160,130,118,0]),([w94,w5,w2,w1,w0,w3,w4],[140,120,1,11,21,8,3,13,130,22,7,121,67,124,125,143,118,119])]
noncomputable def stop_G8x5:=[([w5,w2,w1,w0,w3,w225,w4],[122,120,128,39,29,23,18,16,1,2,4,10,3,22,131,6,121,124,125,138,143]),([w17,w5,w2,w8,w3,w4],[126,41,21,3,69,200,28,12,42,128,37,13,22,6,19,54,119,61,7,124,0]),([w30,w6,w5,w2,w1,w0,w3,w4],[117,121,119,29,12,49,21,19,1,8,5,128,124,120,125,151,137,0]),([w33,w6,w5,w2,w1,w0,w3,w4],[118,123,1,2,13,117,6,120,29,31,55,11,19,79,132,125,130,122,0]),([w34,w6,w5,w2,w1,w0,w3,w4],[122,153,13,54,119,2,60,21,47,118,1,82,22,51,34,79,130,125,121,117,137,131,0]),([w5,w2,w1,w0,w3,w4,w242],[119,131,3,44,126,11,128,132,4,41,16,7,120]),([w5,w2,w1,w0,w3,w4,w240],[117,131,18,1,3,2,47,120,4,17,16,132,136])]
noncomputable def stop_G8x6:=[([w5,w2,w1,w0,w3,w4,w243],[128,141,21,11,45,3,131,119,126,132]),([w5,w2,w1,w0,w3,w4,w241],[123,131,3,1,59,2,127,21,12,11,5,29,120,125,132,118]),([w5,w2,w1,w0,w3,w137,w4],[123,13,21,3,17,119,60,2,1,18,131,85,34,153,5,22,67,97,122,126,120,138,124,0])]
noncomputable def stop_G8x7:=[([w6,w2,w1,w0,w3,w61,w4],[127,10,46,119,4,2,26,9,1,24,8,121,42,20,32,36,84,117,151,155,134,0]),([w6,w5,w2,w1,w0,w3,w61,w4],[117,121,119,8,12,21,2,1,19,26,128,22,137,134,125,151,0]),([w16,w2,w1,w0,w3,w61,w4],[117,119,53,16,267,26,18,10,137,4,3,2,84,52,124,159,136]),([w5,w2,w1,w0,w3,w230,w4],[117,137,18,29,120,1,3,124,23,4,22,7,128,126,138]),([w5,w2,w1,w0,w221,w3,w4],[121,145,19,23,126,16,125,12,5,37,1,53,132,138,139]),([w5,w2,w1,w0,w218,w3,w4],[122,120,13,126,11,8,23,1,16,145,20,3,22,7,121,132,130,118,139]),([w5,w2,w1,w0,w3,w138,w4],[122,137,18,1,6,2,3,34,124,4,19,22,141,125,126,0]),([w5,w2,w8,w0,w3,w23,w4],[117,21,34,12,128,37,223,18,6,3,22,59,13,126,148,1,7,124,0]),([w5,w2,w1,w0,w3,w141,w4],[137,119,6,3,124,21,18,1,10,22,7,29,126,121,117,138,0]),([w5,w2,w1,w0,w217,w3,w4],[141,130,19,23,126,16,8,53,20,9,37,1,124,125,120,138]),([w5,w2,w1,w0,w3,w4,w244],[119,122,131,3,11,16,132,4,12,5,49,7,128,126]),([w5,w2,w1,w0,w3,w239,w4],[123,137,3,1,29,2,18,122,4,124,10,23,22,126]),([w5,w2,w1,w0,w3,w226,w4],[137,119,3,29,1,124,18,128,4,10,23,22,7,126,138])]
noncomputable def stop_G8x8:=[([w56,w17,w5,w2,w1,w3,w4],[119,124,3,41,21,11,130,12,126,132,54,7,0]),([w5,w10,w2,w1,w0,w3,w29],[119,47,128,127,46,16,6,54,3,73,34,141,12,11,22,7,131,117,188,124,130,0]),([w90,w13,w2,w1,w0,w3,w4],[121,122,78,12,6,1,120,10,18,3,37,2,126,136,125]),([w5,w186,w2,w1,w0,w3,w4],[119,130,13,23,25,17,126,51,16,1,47,29,4,137,124,132]),([w6,w2,w8,w0,w3,w4],[8,61,167,42,9,14,151,38,127,2,18,4,24,121,17,15,28,16,124,20,5,6,119,155,0]),([w6,w5,w2,w8,w0,w3,w4],[121,148,2,8,37,59,13,19,21,29,119,117,4,43,1,6,126,124,131,127,128,118,0]),([w16,w2,w8,w0,w3,w4],[28,6,38,9,24,14,159,117,42,167,128,18,2,15,4,148,124,16,3,23,5,131,158,0]),([w16,w5,w2,w8,w0,w3,w4],[117,148,37,128,13,28,3,159,116,23,1,7,58,119,121,0]),([w81,w2,w1,w0,w3,w4,w50],[122,131,120,23,140,1,41,12,15,27,31,16,3,7,5,18,130,132,117,0]),([w5,w2,w8,w9,w3,w4],[126,18,3,2,69,124,34,13,37,59,28,161,22,17,23,121,4,117,143,0])]
noncomputable def stop_G8x9:=[([w32,w17,w5,w2,w1,w0,w3],[127,145,11,13,23,21,2,44,34,6,1,141,131,130,10,73,24,19,117,124,129,0]),([w168,w5,w2,w1,w0,w3,w4],[140,124,130,11,21,13,119,17,3,37,1,7,120,125,143,127]),([w32,w5,w2,w1,w0,w3,w29],[119,47,131,127,23,34,54,25,12,128,124,4,9,46,24,7,73,132,118,120,129,145]),([w5,w2,w8,w0,w3,w4,w28],[140,131,18,3,37,13,22,19,2,28,29,118,126,128,4,1,124,0]),([w33,w34,w5,w2,w1,w0,w4],[119,131,3,1,64,18,2,130,132,29,17,23,4,5,16,126,0]),([w6,w2,w1,w0,w3,w4,w27],[120,2,5,24,202,11,1,8,4,123,33,27,119,63,9,65,60,121,23,20,14,15,118,0]),([w5,w2,w1,w0,w3,w4,w27],[131,120,1,47,23,63,8,202,33,19,21,122,124,57,100,119,65,60,125,121,143,0]),([w17,w5,w10,w2,w1,w0,w3],[119,11,130,127,34,16,3,6,73,56,1,10,25,12,141,5,23,7,120,124,117,174,197,0]),([w5,w2,w1,w0,w37,w4,w28],[140,131,1,122,11,12,19,145,132,4,5,31,3,16,28,29,126,0]),([w6,w2,w1,w0,w3,w7,w4],[120,2,1,10,165,6,5,4,135,15,26,121,123,33,3,18,125,0]),([w5,w2,w1,w0,w3,w7,w4],[120,165,1,6,29,3,21,2,44,18,13,117,25,121,33,122,134,132,0])]
noncomputable def stop_G8x10:=[([w42,w6,w2,w1,w0,w4],[120,24,178,26,10,1,135,11,46,4,17,123,32,16,15,121,0]),([w42,w5,w2,w1,w0,w4],[120,126,178,29,16,11,56,1,25,17,23,7,13,125,130]),([w5,w2,w1,w0,w3,w227,w4],[117,120,1,21,130,11,13,3,8,22,7,121,125,124,136,118,143]),([w5,w2,w1,w0,w3,w232,w4],[122,120,25,74,21,140,39,29,3,2,1,18,10,121,139]),([w6,w2,w1,w0,w101,w3,w4],[121,127,20,24,2,8,11,9,5,119,46,32,43,14,125,120,124,151,155]),([w80,w2,w1,w0,w3,w23,w4],[117,137,52,6,120,128,44,10,16,4,14,61,125,126,124])]
noncomputable def stop_G8x11:=[([w6,w2,w1,w0,w3,w23,w4],[120,2,1,10,253,6,21,44,117,24,18,26,125,33,13,52,31,122,121,119,173,126,134,0]),([w6,w2,w1,w0,w133,w3,w4],[119,135,10,40,120,264,4,2,1,32,8,117,124,151,0]),([w6,w2,w1,w9,w0,w3,w4],[121,123,69,2,18,4,5,8,9,35,52,10,1,84,136,124,142,119,0]),([w6,w2,w1,w0,w37,w3,w4],[119,134,26,33,251,4,1,24,8,9,2,11,10,66,136,146,142,151,0]),([w6,w5,w2,w1,w0,w37,w3,w4],[117,146,1,2,8,21,47,25,13,130,134,82,51,39,29,62,118,121,131,137,125,151,0]),([w16,w2,w1,w9,w0,w3,w4],[117,134,122,11,3,69,16,2,53,5,121,124,52,23,36,1,84,192,137,120,125,143,158,119,0]),([w16,w2,w1,w0,w37,w3,w4],[117,134,26,57,130,18,6,3,5,40,24,39,4,12,11,10,66,158,159,137,131,120,125]),([w5,w52,w2,w1,w0,w3,w23,w4],[117,121,127,128,21,6,120,45,129,37,2,62,124,0]),([w15,w5,w2,w1,w0,w3,w4,w50],[123,117,25,13,51,112,129,44,19,120,12,8,168,141,0]),([w5,w2,w1,w0,w132,w3,w4],[145,126,13,130,51,17,23,1,29,16,4,137,5,198,2,132,143,0])]
noncomputable def stop_G8x12:=[([w15,w6,w5,w1,w0,w3,w4],[120,2,1,8,183,59,123,43,57,19,25,117,150,125,12,55,13,118,130,126,121,166,127,0]),([w34,w5,w2,w8,w0,w3,w4],[119,13,128,47,126,29,17,23,16,238,46,4,1,7,22,124,131]),([w154,w5,w2,w1,w0,w3,w4],[123,141,19,34,23,1,124,119,120,20,24,10,37,58,125,129,138,121]),([w15,w5,w52,w1,w0,w3,w4],[127,137,19,43,13,18,2,17,45,16,21,3,87,129,120,126,119]),([w73,w5,w2,w1,w0,w3,w4],[140,130,25,17,57,19,13,145,51,1,23,124,11,42,16,3,34,29,138,143,134,0])]
noncomputable def stop_G8x13:=[([w6,w10,w1,w0,w3,w4],[17,169,25,11,133,1,4,10,35,3,5,120,2,16,20,15,119,125,0]),([w6,w5,w10,w1,w0,w3,w4],[122,120,25,128,11,3,16,21,55,64,43,107,125,100,10,98,121,142]),([w5,w69,w2,w1,w0,w3,w4],[120,45,225,8,25,34,128,21,18,2,13,19,125,6,47,117,129,124,132,122,0]),([w66,w5,w1,w0,w3,w4],[126,43,125,195,25,19,16,13,123,23,17,12,49,142,134,120,130,0]),([w5,w20,w2,w1,w0,w3,w4],[120,45,196,19,8,17,117,1,11,2,34,13,125,131,130,22,67,129,124,0]),([w33,w5,w10,w2,w1,w0,w3],[140,122,134,18,3,1,2,6,16,11,29,73,9,131,5,137,19,22,64,130,141,136,0]),([w5,w2,w8,w55,w3,w4],[124,17,3,19,12,8,34,161,37,18,13,128,22,16,2,121,4,126,141,131,0]),([w189,w2,w1,w0,w3,w4],[126,10,16,125,13,19,12,6,45,119,23,76,40,137,4,173,3,142,120,132,134,0]),([w5,w35,w1,w0,w3,w4],[126,43,46,16,12,19,44,6,128,13,87,18,17,137,51,119,4,120,136,166,132,0])]
noncomputable def stop_G8x14:=[([w80,w5,w2,w1,w0,w3,w4,w28],[118,117,12,29,44,140,3,2,137,19,11,128,41,136]),([w77,w6,w2,w1,w0,w3,w4],[127,29,120,5,25,2,4,123,59,121,18,42,56,1,8,9,43,36,151,125,155,0]),([w78,w6,w2,w1,w0,w3,w4],[119,13,11,25,123,21,120,2,1,8,121,17,42,32,5,24,98,125,160,131]),([w176,w5,w2,w1,w0,w3,w4],[119,117,124,21,11,3,13,1,22,7,143,130,120,125])]
noncomputable def stop_G8x15:=[([w15,w13,w5,w2,w1,w0,w3,w4],[127,122,29,141,1,129,12,19,6,37,120,143,0]),([w32,w13,w5,w2,w1,w0,w3,w4],[119,122,19,13,141,54,78,1,120,129,37,132]),([w5,w52,w2,w1,w0,w3,w4,w28],[119,137,13,11,17,21,16,140,2,45,18,29,19,37,128,117,120,131,134,126]),([w6,w2,w1,w0,w3,w4,w29],[119,52,46,127,4,27,9,2,65,121,42,32,20,14,36,58,11,117,151,118,132,120,155,145,0]),([w6,w2,w1,w0,w3,w4,w28],[123,27,2,18,48,190,60,1,11,9,10,46,31,127,20,14,66,122,120,118,119,121,0]),([w6,w5,w2,w1,w0,w3,w4,w29],[118,119,117,47,121,12,2,54,6,128,145,124,132,125,142,151,0]),([w6,w5,w2,w1,w0,w3,w4,w28],[118,123,13,1,2,29,21,122,11,19,131,31,10,45,117,62,137,125,120,190,130,0]),([w16,w2,w1,w0,w3,w4,w29],[119,117,40,16,11,270,26,23,4,12,15,58,53,124,132,125,120,159,130]),([w16,w2,w1,w0,w3,w4,w28],[123,26,15,18,122,3,272,10,46,11,4,16,23,119,66,117,131,177,0]),([w5,w2,w1,w0,w3,w4,w251],[123,124,3,11,25,2,122,69,132,4,12,52,49,126,130])]
noncomputable def stop_G8x16:=[([w5,w20,w1,w0,w3,w4],[196,35,125,55,43,3,12,8,1,117,17,11,2,132,128,63,33,22,67,124,142,0]),([w15,w6,w1,w0,w3,w4],[3,9,5,10,183,46,6,4,123,52,1,31,20,8,120,127,2,17,27,14,15,125,0]),([w66,w5,w2,w1,w0,w3,w4],[123,120,13,45,34,126,195,19,125,22,1,134,0]),([w180,w5,w2,w1,w0,w3,w4],[123,120,13,19,45,119,34,125,64,21,82,22,8,67,139,138,118]),([w5,w199,w2,w1,w0,w3,w4],[119,137,6,19,1,21,45,16,12,2,24,10,22,129,143,139,138]),([w32,w21,w5,w2,w1,w0,w3,w4],[119,141,17,11,21,140,2,23,81,1,12,52,34,47,22,128,127,124,121,134]),([w5,w35,w2,w1,w0,w3,w4],[119,134,34,76,13,19,44,18,56,136,166,141,10,7,120,125,129,137,0]),([w5,w125,w2,w1,w0,w3,w4],[141,128,34,45,25,11,3,140,124,10,138,0]),([w5,w82,w2,w1,w0,w3,w4],[123,126,34,13,1,3,2,25,11,6,131,137,120,24,10,45,64,125,129,0]),([w5,w198,w2,w1,w0,w3,w4],[119,19,1,17,34,123,21,23,18,29,25,130,12,51,153,124,138,129,143])]
noncomputable def stop_G8x17:=[([w58,w5,w10,w2,w0,w3,w4],[119,28,130,22,13,140,17,51,1,73,16,42,169,3,6,43,131,0]),([w6,w2,w1,w0,w7,w4],[120,7,1,10,165,6,4,11,5,32,26,30,15,121,119,50,20,126,125,0]),([w5,w2,w1,w0,w7,w4],[120,165,8,1,21,3,11,6,7,32,25,44,13,121,30,143,130,125,0]),([w15,w5,w2,w1,w0,w3,w23,w4],[122,134,25,29,2,126,12,39,129,44,120,94,59,168,141,0]),([w32,w5,w2,w1,w0,w3,w23,w4],[123,128,13,25,74,21,1,34,120,94,44,129,131,73,126,141,0])]
noncomputable def stop_G8x18:=[([w90,w5,w2,w8,w0,w3,w4],[117,121,3,13,37,34,2,19,23,18,127,128,14,28,1,126,124,118]),([w81,w5,w2,w8,w0,w3,w4],[128,121,23,74,113,119,46,6,140,38,1,7,124,143,131,117,120]),([w5,w52,w2,w1,w0,w3,w4,w50],[119,121,117,11,129,8,47,120,37,45,132,130,124,0]),([w89,w5,w2,w8,w0,w3,w4],[128,121,13,148,19,6,17,2,41,83,3,16,1,131,119,143,124,117]),([w5,w2,w1,w0,w3,w238,w4],[122,137,145,23,1,18,2,8,126,4,9,53,16,3,22,124,62,125,120,138]),([w13,w6,w2,w1,w0,w3,w4],[121,19,6,120,2,41,10,13,45,122,1,119,20,8,4,37,54,134,0]),([w14,w6,w2,w1,w0,w3,w4],[179,120,24,2,6,15,20,1,46,10,41,11,119,16,49,135,0]),([w6,w2,w1,w0,w3,w4,w50],[120,2,1,31,262,47,117,10,27,63,4,44,119,33,125,8,15,14,9,130,121,118,134,0]),([w30,w5,w2,w8,w3,w4],[126,34,18,3,199,21,37,22,119,13,19,17,58,117,1,12,7,128,124,0]),([w5,w2,w1,w0,w3,w4,w246],[128,120,124,117,17,47,44,132,4,3,16,7,125,131,138]),([w5,w2,w1,w0,w3,w4,w247],[123,131,16,1,120,2,3,126,60,4,24,132,130]),([w34,w5,w2,w1,w0,w4,w28],[140,131,122,64,54,145,23,132,17,126,4,12,5])]
noncomputable def stop_G8x19:=[([w5,w196,w2,w1,w0,w3,w4],[119,121,6,19,1,125,21,120,127,43,37,139,138,143]),([w122,w5,w2,w1,w0,w3,w4],[141,19,120,6,13,45,2,34,125,78,122,37,1,54,130,132,0]),([w144,w5,w2,w1,w0,w3,w4],[123,131,3,1,21,42,46,11,229,29,118,129,24,62,119,132,140,134]),([w111,w5,w2,w1,w0,w3,w4],[141,123,19,69,3,49,124,6,126,24,57,37,120,125,138,121,129,0]),([w5,w53,w2,w1,w0,w3,w4],[119,126,34,13,25,45,2,6,19,46,16,141,131,24,10,90,129,120,125,0]),([w74,w5,w2,w1,w0,w3,w4],[134,34,126,13,145,25,51,45,2,57,18,56,130,146,10,6,19,137,120,125,139,136,0]),([w5,w98,w2,w1,w0,w3,w4],[123,140,11,29,122,17,34,1,16,19,2,42,90,131,5,24,22,64,67,62,138,0])]
noncomputable def stop_G8x20:=[([w16,w6,w1,w0,w3,w4],[120,2,1,52,10,201,27,16,117,4,11,3,23,24,125,14,15,128,122,0]),([w21,w6,w2,w1,w0,w3,w4],[127,121,20,2,18,10,17,1,52,11,14,15,86,124,134,119,117,133]),([w17,w6,w2,w1,w0,w3,w4],[119,41,11,20,127,5,9,2,121,4,65,42,27,1,32,24,36,80,130,151,155,189,0]),([w17,w6,w5,w2,w1,w0,w3,w4],[119,121,117,21,11,12,65,1,2,130,5,19,125,151,118,124,0]),([w21,w16,w2,w1,w0,w3,w4],[117,177,127,2,11,52,23,16,53,1,15,17,14,86,119,136,121,137]),([w17,w16,w2,w1,w0,w3,w4],[119,117,11,16,174,6,40,5,27,53,4,12,23,80,120,125,159,124,0]),([w38,w15,w5,w2,w1,w0,w3,w4],[122,25,134,117,6,12,44,129,51,19,120,39,141,168,0]),([w113,w5,w2,w1,w0,w3,w4],[119,124,23,130,11,17,13,126,4,3,1,7,0]),([w5,w124,w2,w1,w0,w3,w4],[145,126,34,241,19,21,6,44,1,56,130,120,12,24,10,37,125,129,139,0])]
noncomputable def stop_G8x21:=[([w32,w5,w10,w1,w0,w3,w4],[119,131,1,11,130,23,12,17,25,132,140,142,7]),([w32,w33,w5,w2,w1,w0,w3],[123,131,18,1,23,34,127,2,21,74,11,97,12,5,132,142,140,129,119,118])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BN (BL stop_G8x0) (BN (BL []) (BL stop_G8x1))) (BL stop_G8x2)) (BN (BL stop_G8x3) (BL stop_G8x4))) (BN (BN (BN (BL stop_G8x5) (BN (BL stop_G8x6) (BL stop_G8x7))) (BL stop_G8x8)) (BL stop_G8x9))) (BN (BN (BN (BN (BL stop_G8x10) (BL stop_G8x11)) (BN (BL stop_G8x12) (BL stop_G8x13))) (BN (BN (BL stop_G8x14) (BL stop_G8x15)) (BL stop_G8x16))) (BN (BL stop_G8x17) (BN (BL stop_G8x18) (BN (BN (BL stop_G8x19) (BL stop_G8x20)) (BL stop_G8x21))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x19 : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x20 : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := rfl
theorem stop_C8x21 : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN levelEmpty (LL stop_B stop_W stop_I7 stop_C8x1))) (LL stop_B stop_W stop_I7 stop_C8x2)) (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LL stop_B stop_W stop_I7 stop_C8x4))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x5) (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LL stop_B stop_W stop_I7 stop_C8x7))) (LL stop_B stop_W stop_I7 stop_C8x8)) (LL stop_B stop_W stop_I7 stop_C8x9))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x10) (LL stop_B stop_W stop_I7 stop_C8x11)) (LN (LL stop_B stop_W stop_I7 stop_C8x12) (LL stop_B stop_W stop_I7 stop_C8x13))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x14) (LL stop_B stop_W stop_I7 stop_C8x15)) (LL stop_B stop_W stop_I7 stop_C8x16))) (LN (LL stop_B stop_W stop_I7 stop_C8x17) (LN (LL stop_B stop_W stop_I7 stop_C8x18) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x19) (LL stop_B stop_W stop_I7 stop_C8x20)) (LL stop_B stop_W stop_I7 stop_C8x21))))))
noncomputable def stop_G9x0:=[([w184,w5,w2,w1,w0,w3,w4],[120,126,60,3,2,1,212,42,16,23,25,11,18,4,24,17,13,49,47,125,0]),([w90,w5,w2,w1,w0,w3,w4],[120,49,8,222,16,25,19,21,126,47,33,3,2,29,18,92,13,122,125,139,124,121,0]),([w81,w5,w2,w1,w0,w3,w4],[120,54,74,219,16,6,140,29,25,23,46,130,17,21,2,18,10,3,13,126,125,121,139,124,0]),([w89,w5,w2,w1,w0,w3,w4],[120,59,1,2,23,215,16,6,29,17,122,132,42,4,63,33,83,3,22,128,49,126,125,124,121,0]),([w30,w5,w2,w1,w0,w3,w4],[126,29,21,3,2,46,13,44,19,128,34,18,17,54,124,194,119,1,96,120,136,125,142,138,139,199,0]),([w5,w2,w1,w55,w0,w3,w4],[124,23,42,19,34,12,8,130,44,17,13,123,18,3,2,121,4,45,126,25,1,58,145,120,125,0]),([w56,w5,w2,w1,w0,w3,w4],[124,42,3,99,34,12,8,54,128,25,13,132,104,18,126,2,121,1,4,141,80,120,125,0]),([w33,w5,w2,w1,w0,w3,w4],[126,18,3,2,49,21,8,13,25,131,64,6,1,137,74,140,47,29,45,79,120,176,136,125,139,134,0]),([w34,w5,w2,w1,w0,w3,w4],[42,16,13,1,128,54,172,21,47,29,17,123,25,126,18,3,46,60,34,2,120,119,11,79,125,124,176,122,0]),([w5,w2,w1,w0,w3,w61,w4],[126,21,46,34,3,2,13,25,19,53,119,1,18,17,117,124,255,76,93,49,128,120,125,139,138,0]),([w5,w2,w8,w0,w3,w4],[21,3,42,28,6,139,22,59,34,13,2,126,37,17,19,124,18,8,167,138,0])]
noncomputable def stop_G9x1:=[([w15,w5,w2,w1,w0,w3,w4],[18,2,1,29,127,228,59,57,19,142,25,49,17,8,120,123,3,46,126,13,45,125,124,139,0]),([w32,w5,w2,w1,w0,w3,w4],[17,234,25,11,119,49,21,81,57,142,18,120,85,2,132,46,59,126,16,123,125,124,139,0]),([w5,w2,w1,w0,w3,w23,w4],[125,21,12,44,6,3,34,226,59,25,126,18,74,120,13,45,128,33,24,2,124,122,0]),([w5,w197,w2,w1,w0,w3,w4],[126,29,18,2,21,1,211,142,16,59,17,25,49,13,19,136,120,3,125,0]),([w5,w10,w2,w1,w0,w3,w4],[42,1,19,2,231,142,25,122,81,17,11,16,18,3,47,120,46,140,126,23,13,125,130,124,139,0]),([w5,w2,w1,w0,w101,w3,w4],[126,34,21,125,11,13,3,6,45,119,76,17,124,42,5,121,120,19,7,138,139,0]),([w77,w5,w2,w1,w0,w3,w4],[126,29,125,220,25,16,59,56,45,34,120,13,23,18,4,92,17,3,123,74,142,139,0]),([w78,w5,w2,w1,w0,w3,w4],[125,21,25,11,13,45,3,119,81,214,8,46,117,19,17,120,18,83,2,126,123,124,0]),([w5,w2,w1,w9,w0,w3,w4],[126,124,18,3,34,69,2,59,13,11,123,17,23,49,121,4,1,93,136,120,125,143,0]),([w5,w2,w1,w0,w37,w3,w4],[126,33,57,242,25,45,6,47,130,21,56,13,145,16,11,29,62,136,120,125,139,172,0]),([w5,w2,w1,w0,w3,w4,w29],[126,16,46,2,11,13,69,25,21,188,47,54,128,6,124,17,119,24,58,1,120,125,139,138,0]),([w5,w2,w1,w0,w3,w4,w28],[21,176,46,25,45,122,11,29,18,74,126,13,16,123,60,3,34,131,120,12,2,62,47,125,124,172,0])]
noncomputable def stop_G9x2:=[([w5,w52,w2,w1,w0,w3,w4],[124,42,111,6,2,142,13,16,45,59,21,17,76,11,120,18,8,29,126,119,125,0]),([w110,w5,w2,w1,w0,w3,w4],[126,29,46,142,11,13,45,3,78,128,76,17,39,141,124,9,24,7,143,120,138,117,125,139,0]),([w13,w5,w2,w1,w0,w3,w4],[124,78,19,6,125,12,3,34,45,120,46,13,2,122,95,41,37,1,54,126,130,0]),([w5,w2,w1,w0,w3,w4,w50],[125,12,44,47,16,217,81,17,11,117,23,120,19,13,3,45,1,131,4,63,33,10,42,130,22,2,67,126,142,124,0]),([w6,w2,w1,w0,w3,w4],[2,5,24,8,155,1,10,142,17,18,4,11,15,27,120,6,16,20,14,124,0]),([w6,w5,w2,w1,w0,w3,w4],[120,1,8,2,59,155,21,19,25,45,13,6,29,121,78,43,142,126,125,124,0]),([w16,w2,w1,w0,w3,w4],[5,11,6,158,24,10,142,46,9,18,26,120,16,125,17,3,4,23,2,15,0]),([w16,w5,w2,w1,w0,w3,w4],[120,2,49,158,25,16,6,125,11,29,128,3,23,13,21,117,142,122,0]),([w21,w5,w2,w1,w0,w3,w4],[126,124,3,34,42,2,59,11,17,13,23,121,117,1,141,49,4,22,96,143,140,0]),([w17,w5,w2,w1,w0,w3,w4],[126,41,21,3,11,69,12,44,42,130,13,19,174,124,6,25,145,24,45,7,80,120,125,138,139,200,0]),([w80,w5,w2,w1,w0,w3,w4],[124,120,115,65,2,3,13,46,23,44,25,11,29,126,4,5,41,125,128,0]),([w109,w5,w2,w1,w0,w3,w4],[120,126,59,8,16,2,23,25,44,42,39,17,13,11,124,20,95,121,138,139,125,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BN (BL stop_G9x1) (BL stop_G9x2)))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LN (LL stop_B stop_W stop_I8 stop_C9x1) (LL stop_B stop_W stop_I8 stop_C9x2)))
noncomputable def stop_G10x0:=[([w5,w2,w1,w0,w3,w4],[21,3,138,46,25,11,6,45,59,34,12,17,142,2,18,8,13,19,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (9871762545642080119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 182101877235890958491454758938680002423
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨16, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨16, by omega⟩ ⟨48, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨48, by omega⟩ ⟨56, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨16, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨48, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨56, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [12]⟩, ⟨.not, [3]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127859__k13

theorem PEqualNP.Outside.V_meta_127859__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871762545642080119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871762545642080119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127859__k13.Main.upper, PEqualNP.Outside.V_meta_127859__k13.LB.lower⟩
