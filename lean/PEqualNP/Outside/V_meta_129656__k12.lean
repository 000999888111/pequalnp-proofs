import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129656__k12

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
abbrev Row := Fin 64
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
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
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
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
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
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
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
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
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
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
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
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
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
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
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
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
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
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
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
    have := congrArg (bit ⟨63, by omega⟩) h_eq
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
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

def w0 : Nat := 0x00000000aaaaaaaa
def w1 : Nat := 0x00000000cccccccc
def w2 : Nat := 0x00000000f0f0f0f0
def w3 : Nat := 0x00000000fafafafa
def w4 : Nat := 0x0000aaaa0000aaaa
def w5 : Nat := 0x0000f0f00000f0f0
def w6 : Nat := 0x0000ffff00000000
def w7 : Nat := 0x0000ffff0000f0f0
def w8 : Nat := 0x0404040444444444
def w9 : Nat := 0x0808080888888888
def w10 : Nat := 0x0a0a0a0a0a0a0a0a
def w11 : Nat := 0x0a0a0a0aaaaaaaaa
def w12 : Nat := 0x0c0c0c0c0c0c0c0c
def w13 : Nat := 0x0c0c0c0ccccccccc
def w14 : Nat := 0x0f0f0a0a0f0f0a0a
def w15 : Nat := 0x0f0f0f0f00000000
def w16 : Nat := 0x0f0f0f0f0a0a0a0a
def w17 : Nat := 0x0f0f0f0ff0f0f0f0
def w18 : Nat := 0x2a2a2a2a2a2a2a2a
def w19 : Nat := 0x3030303030303030
def w20 : Nat := 0x30303030f0f0f0f0
def w21 : Nat := 0x3300330033003300
def w22 : Nat := 0x330033003f003f00
def w23 : Nat := 0x3333333330303030
def w24 : Nat := 0x3f3f3f3f00000000
def w25 : Nat := 0x40404040f0f0f0f0
def w26 : Nat := 0x4444444440404040
def w27 : Nat := 0x4444444444444444
def w28 : Nat := 0x44444444cccccccc
def w29 : Nat := 0x4c4c4c4c4c4c4c4c
def w30 : Nat := 0x5050505050505050
def w31 : Nat := 0x50505050f0f0f0f0
def w32 : Nat := 0x5555555500000000
def w33 : Nat := 0x5555555550505050
def w34 : Nat := 0x55555555aaaaaaaa
def w35 : Nat := 0x5a5a5a5a5a5a5a5a
def w36 : Nat := 0x5f5f5f5f00000000
def w37 : Nat := 0x7070707070707070
def w38 : Nat := 0x7777777700000000
def w39 : Nat := 0x7777777770707070
def w40 : Nat := 0x8888888880808080
def w41 : Nat := 0x8888888888888888
def w42 : Nat := 0x8c8c8c8c8c8c8c8c
def w43 : Nat := 0x8f8f8f8f00000000
def w44 : Nat := 0x8f8f8f8f88888888
def w45 : Nat := 0xa0a0a0a0a0a0a0a0
def w46 : Nat := 0xa0a0a0a0f0f0f0f0
def w47 : Nat := 0xaaaaaaaa00000000
def w48 : Nat := 0xaaaaaaaaa0a0a0a0
def w49 : Nat := 0xaaaaaaaaaaaaaaaa
def w50 : Nat := 0xafafafaf00000000
def w51 : Nat := 0xb0b0b0b0b0b0b0b0
def w52 : Nat := 0xbbbbbbbb00000000
def w53 : Nat := 0xbbbbbbbbb0b0b0b0
def w54 : Nat := 0xc0c0c0c0c0c0c0c0
def w55 : Nat := 0xc4c4c4c444444444
def w56 : Nat := 0xc4c4c4c4c4c4c4c4
def w57 : Nat := 0xc8c8c8c888888888
def w58 : Nat := 0xc8c8c8c8c0c0c0c0
def w59 : Nat := 0xc8c8c8c8c8c8c8c8
def w60 : Nat := 0xcccccccc00000000
def w61 : Nat := 0xcccccccc40404040
def w62 : Nat := 0xcccccccc44444444
def w63 : Nat := 0xcccccccc88888888
def w64 : Nat := 0xccccccccc0c0c0c0
def w65 : Nat := 0xcccccccccccccccc
def w66 : Nat := 0xccffccffc0f0c0f0
def w67 : Nat := 0xeaeaeaeaeaeaeaea
def w68 : Nat := 0xeeeeeeeeeeeeeeee
def w69 : Nat := 0xf0f0a0a0f0f0a0a0
def w70 : Nat := 0xf0f0f0f000000000
def w71 : Nat := 0xf0f0f0f050505050
def w72 : Nat := 0xf0f0f0f080808080
def w73 : Nat := 0xf0f0f0f0a0a0a0a0
def w74 : Nat := 0xf0f0f0f0f0f0f0f0
def w75 : Nat := 0xf0f0f0f0fafafafa
def w76 : Nat := 0xf0f0fffff0f0f0f0
def w77 : Nat := 0xf4f4f4f400000000
def w78 : Nat := 0xf4f4f4f444444444
def w79 : Nat := 0xf4f4f4f4f4f4f4f4
def w80 : Nat := 0xf5f5f5f500000000
def w81 : Nat := 0xf5f5f5f5a0a0a0a0
def w82 : Nat := 0xf5f5f5f5f0f0f0f0
def w83 : Nat := 0xf8f8f8f888888888
def w84 : Nat := 0xf8f8f8f8f8f8f8f8
def w85 : Nat := 0xfafafafa00000000
def w86 : Nat := 0xfafafafa50505050
def w87 : Nat := 0xfafafafaaaaaaaaa
def w88 : Nat := 0xfafafafaf0f0f0f0
def w89 : Nat := 0xfafafafafafafafa
def w90 : Nat := 0xfbfbfbfbf0f0f0f0
def w91 : Nat := 0xfcfcfcfcfcfcfcfc
def w92 : Nat := 0xff000000ff000000
def w93 : Nat := 0xff00ff00f000f000
def w94 : Nat := 0xff00ff00ff00ff00
def w95 : Nat := 0xffccccccffc0c0c0
def w96 : Nat := 0xffff0000f0f00000
def w97 : Nat := 0xffff0000ffff0000
def w98 : Nat := 0xffff0000ffffcccc
def w99 : Nat := 0xffff8888ffff8888
def w100 : Nat := 0xffffaaaa00000000
def w101 : Nat := 0xffffaaaaffffaaaa
def w102 : Nat := 0xffffc0c0ffffc0c0
def w103 : Nat := 0xfffff0f000000000
def w104 : Nat := 0xfffff0f0fffff0f0
def w105 : Nat := 0xfffffafaf0f0f0f0
def w106 : Nat := 0xffffffff00000000
def w107 : Nat := 0xffffffff0a0a0a0a
def w108 : Nat := 0xffffffff44444444
def w109 : Nat := 0xffffffff50505050
def w110 : Nat := 0xffffffff70707070
def w111 : Nat := 0xffffffff88888888
def w112 : Nat := 0xffffffffa0a0a0a0
def w113 : Nat := 0xffffffffaaaaaaaa
def w114 : Nat := 0xfffffffff0f0f0f0
def s0_T : Nat := 0xacacacacacacacac
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,5,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w49,w65,w74],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x2e2e2e2e2e2e2e2e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_Y : ∀ q ∈ s1_Z, SliceN true s1_R s1_T q := by
  intro q h; cases h
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,6,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0 : List StP := [([w49,w65,w74],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_G2x0_ok : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
noncomputable def s1_D2 : BTree StP := (BL s1_G2x0)
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_G2x0_ok)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearchT s1_B s1_I2 0 rfl
def s2_T : Nat := 0x038a038a038a038a
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0x000000000000aaaa,3,[3,2,1]),(0x0000000000000f0f,3,[0,3,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_Y : ∀ q ∈ s2_Z, SliceN true s2_R s2_T q := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s0_B s0_L rfl,mkSlice (w := 0) s2_B s1_B s1_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s2_t : Tabs := (2,13,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RN (RL (1,0)) (RL (7,2))) (RN (RL (7,5)) (RL (8,12)))) (RN (RN (RL (8,10)) (RL (7,15))) (RL (3,10)))) (RN (RN (RN (RL (8,0)) (RL (7,6))) (RL (3,2))) (RN (RN (RL (1,5)) (RL (8,4))) (RL (3,11))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s2_D2 : BTree StP := BL []
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := levelEmpty
noncomputable def s2_G3x0 : List StP := [([0x00aa00aa00aa00aa,w65,w74,w94],[4,3,5,1,9,7,12,2]),([w49,w65,w91,w94],[1,2,8,6,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_G3x0_ok : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
noncomputable def s2_D3 : BTree StP := (BL s2_G3x0)
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_G3x0_ok)
noncomputable def s2_G4x0 : List StP := [([w49,w65,w74,w94],[1,3,5,13,2,11,4,10,14,15,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_G4x0_ok : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
noncomputable def s2_D4 : BTree StP := (BL s2_G4x0)
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LL s2_B s2_W s2_I3 s2_G4x0_ok)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchT s2_B s2_I4 0 rfl
def s3_T : Nat := 0x002e002e002e002e
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s3_B s1_B s1_L rfl
theorem s3_L : LowN true s3_R s3_T 4 := lowProjected (k := 3) s3_B s3_slice (by decide)
def s4_T : Nat := 0x1818181818181818
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_Y : ∀ q ∈ s4_Z, SliceN true s4_R s4_T q := by
  intro q h; cases h
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,11,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (3,2)) (RL (3,6))) (RL (3,7))) (RN (RN (RL (3,1)) (RL (4,2))) (RL (3,5)))) (RN (RN (RN (RL (4,0)) (RL (4,1))) (RL (4,6))) (RN (RL (4,5)) (RL (3,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0 : List StP := [([w41,w68,w74],[2,5,8]),([w49,w65,0xf2f2f2f2f2f2f2f2],[10,1,3,2,5]),([w49,w65,0xd0d0d0d0d0d0d0d0],[6,3,1,9,2]),([w49,w65,w79],[11,3,1,2,5]),([w49,w51,w65],[1,4,5,2]),([w49,0xecececececececec,w74],[6,3,1,7,2]),([w29,w49,w74],[4,1,3,7,2]),([w49,w59,w74],[4,3,5,2,8]),([0x3232323232323232,w49,w74],[8,4,3,6]),([w10,w30,w65],[6,3,9]),([w65,w67,w74],[4,1,3,7,2]),([w18,w65,w74],[4,1,3,7,2]),([0xa8a8a8a8a8a8a8a8,w65,w74],[4,1,7,2,5]),([0x5454545454545454,w65,w74],[8,6,1,4]),([w12,w19,w49],[4,1,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G2x0_ok : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
noncomputable def s4_D2 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s4_G2x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LN (LN (LN (LN (LN (LN (LL s4_B s4_W s4_I1 s4_G2x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s4_G3x0 : List StP := [([w41,w49,w65,w74],[2,5,1,3,6,4,0]),([w49,w65,w68,w74],[2,5,1,3,4,6,0]),([0x2222222222222222,w49,w65,w74],[5,2,4,3,6,1,8,0]),([w27,w49,w65,w74],[5,2,1,6,4,3,8,0]),([w45,w49,w65,w74],[3,6,4,5,9,2,1,0]),([w49,w65,w74,w89],[3,6,4,9,5,1,2,0]),([w10,w49,w65,w74],[6,3,1,5,2,4,0]),([w30,w49,w65,w74],[3,6,4,2,1,5,0]),([w49,w54,w65,w74],[1,4,6,5,7,2,3,0]),([w49,w65,w74,w91],[4,1,7,6,5,3,2,0]),([w12,w49,w65,w74],[4,1,3,5,2,6,0]),([w19,w49,w65,w74],[1,4,6,2,3,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G3x0_ok : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
noncomputable def s4_D3 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s4_G3x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LN (LN (LN (LN (LN (LN (LL s4_B s4_W s4_I2 s4_G3x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s4_G4x0 : List StP := [([w49,w65,w74],[4,1,6,3,2,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G4x0_ok : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
noncomputable def s4_D4 : BTree StP := (BL s4_G4x0)
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_G4x0_ok)
theorem s4_L : LowN true s4_R s4_T 5 := lowSearchT s4_B s4_I4 0 rfl
def s5_T : Nat := 0x0188018801880188
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x0000000000000f0f,5,[0,1,3]) := mkSlice (w := 0) s5_B s4_B s4_L rfl
theorem s5_L : LowN true s5_R s5_T 6 := lowProjected (k := 5) s5_B s5_slice (by decide)
def s6_T : Nat := 0x18fa18fa18fa18fa
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x000000000000ff00,5,[0,1,2]) := mkSlice (w := 8) s6_B s4_B s4_L rfl
theorem s6_L : LowN true s6_R s6_T 6 := lowProjected (k := 5) s6_B s6_slice (by decide)
def s7_T : Nat := 0x808a808a808a808a
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_slice : SliceN true s7_R s7_T (0x000000000000aaaa,3,[3,2,1]) := phaseSlice (w := 1) (flip := true) s1_B s1_L rfl
theorem s7_L : LowN true s7_R s7_T 4 := lowProjected (k := 3) s7_B s7_slice (by decide)
def s8_T : Nat := 0xacfcacfcacfcacfc
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s8_B s1_B s1_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x001f808a001f808a
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x00000000cccccccc,5,[0,2,3,4]),(0x0000000033333333,4,[4,0,2,3]),(0x00000000f0f0f0f0,6,[0,1,3,4]),(0x0000000000ff00ff,6,[0,1,4,2]),(0x0000000088888888,3,[4,3,2]),(0x000000000000aaaa,3,[3,2,1]),(0x000000000000ffff,4,[0,1,2,3]),(0x00000000aaaaaaaa,4,[4,3,2,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_Y : ∀ q ∈ s9_Z, SliceN true s9_R s9_T q := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s9_B s2_B s2_L rfl,mkSlice (w := 0) s9_B s3_B s3_L rfl,mkSlice (w := 4) s9_B s5_B s5_L rfl,mkSlice (w := 0) s9_B s6_B s6_L rfl,phaseSlice (w := 3) (flip := true) s0_B s0_L rfl,phaseSlice (w := 1) (flip := true) s1_B s1_L rfl,mkSlice (w := 0) s9_B s7_B s7_L rfl,phaseSlice (w := 1) (flip := true) s8_B s8_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (2,[(0,1,3)]))) (RL (3,[(0,0,2)]))) (RN (RL (2,[])) (RL (2,[(1,0,3),(2,4,2)])))) (RN (RN (RL (4,[])) (RL (3,[(1,0,2)]))) (RN (RL (2,[(0,0,3),(3,4,1)])) (RL (3,[(3,0,2)]))))) (RN (RN (RN (RN (RL (2,[(0,0,1)])) (RL (3,[(2,0,1),(1,4,2)]))) (RL (0,[(1,0,3)]))) (RN (RL (6,[])) (RL (0,[(2,0,3)])))) (RN (RN (RL (3,[(3,0,1)])) (RL (2,[(1,0,3),(0,4,1)]))) (RN (RL (3,[(0,0,2),(3,4,1)])) (RL (3,[(0,1,2),(3,4,0)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (3,[(0,1,2)]))) (RL (7,[]))) (RN (RL (3,[])) (RL (2,[(2,0,3)])))) (RN (RN (RL (2,[(3,0,1)])) (RL (3,[(1,0,2),(0,4,1)]))) (RN (RL (7,[(3,0,3)])) (RL (2,[(0,1,3),(3,4,0)]))))) (RN (RN (RN (RN (RL (3,[(0,0,1)])) (RL (2,[(2,1,3)]))) (RL (2,[(1,0,3)]))) (RN (RL (3,[(2,0,2)])) (RL (2,[(3,0,3)])))) (RN (RN (RL (5,[])) (RL (3,[(1,0,2),(0,4,3)]))) (RN (RL (2,[(0,0,3)])) (RL (3,[(2,1,2)])))))))
def s9_t : Tabs := (36,37,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RN (RL (1,5)) (RL (16,21))) (RL (18,2))) (RN (RL (16,24)) (RL (1,2)))) (RN (RN (RN (RL (18,22)) (RL (20,24))) (RL (20,4))) (RN (RL (15,13)) (RL (15,9))))) (RN (RN (RN (RN (RL (20,22)) (RL (18,0))) (RL (3,2))) (RN (RL (7,5)) (RL (7,2)))) (RN (RN (RL (15,11)) (RL (17,0))) (RN (RL (15,14)) (RL (16,4)))))) (RN (RN (RN (RN (RN (RL (16,0)) (RL (17,25))) (RL (7,22))) (RN (RL (1,9)) (RL (3,0)))) (RN (RN (RL (20,21)) (RL (15,6))) (RN (RL (7,23)) (RL (15,30))))) (RN (RN (RN (RN (RL (1,0)) (RL (20,5))) (RL (17,21))) (RN (RL (20,28)) (RL (7,13)))) (RN (RN (RL (3,11)) (RL (18,26))) (RN (RL (15,31)) (RL (16,8))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0 : List StP := [([w49,0xc0c08080c0c08080,w69,w94,w97],[4,9,2,14,11,1,10,3,33,29,28,37])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G4x0_ok : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
noncomputable def s9_D4 : BTree StP := (BL s9_G4x0)
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_G4x0_ok)
noncomputable def s9_G5x0 : List StP := [([0x4444cccc4444cccc,w49,w74,w94,w97],[4,3,1,10,2,13,5,12,15,6,7,8,17,21,50,51,52]),([w49,0xcccc8888cccc8888,w74,w94,w97],[4,3,5,9,2,16,1,8,13,6,12,7,39,59,60]),([w49,w65,w69,w94,w97],[9,2,5,3,7,16,4,13,6,10,12,1,42,61,0]),([0x00ff00aa00ff00aa,w49,w65,w74,w97],[9,3,5,22,6,13,8,1,16,7,14,45,62,42]),([w65,0xeeeeaaaaeeeeaaaa,w74,w94,w97],[4,11,1,10,2,30,15,12,7,8,13,6,20,55,39,56]),([0x2222aaaa2222aaaa,w65,w74,w94,w97],[3,5,9,4,2,1,15,8,12,13,7,18,17,21,45,67,68]),([0xaaaa2222aaaa2222,w49,w65,w74,w94,w97],[3,7,8,2,1,19,10,4,11,14,26,27,22,18,35,31,32,52,72])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G5x0_ok : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
noncomputable def s9_D5 : BTree StP := (BL s9_G5x0)
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_G5x0_ok)
noncomputable def s9_G6x0 : List StP := [([w41,w49,w65,w74,w94,w97],[2,9,1,16,4,3,10,19,11,7,25,5,6,42,40,39,41]),([w27,w49,w65,w74,w94,w97],[5,24,14,12,17,11,4,1,2,3,45,44,38,43]),([0xaaaa0000aaaa0000,w49,w65,w74,w94,w97],[11,1,10,4,2,5,12,15,3,8,20,6,34,14,18,17,48,54,53,38,49,39,55,0]),([w49,w65,w74,w94,w97,w101],[3,5,9,6,1,18,4,2,45,57,42,58,38,0]),([w4,w49,w65,w74,w94,w97],[3,20,9,8,13,7,6,2,5,17,23,63,49,48,55,64,39]),([0x5555000055550000,w49,w65,w74,w94,w97],[9,5,11,7,3,14,4,10,16,6,1,2,23,42,65,66,48]),([w49,0xcccc0000cccc0000,w65,w74,w94,w97],[5,24,4,12,11,2,15,1,36,3,45,71,70,38,0]),([0x0000cccc0000cccc,w49,w65,w74,w94,w97],[4,1,10,15,7,2,3,8,12,5,6,21,11,39,38,69,42,73,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G6x0_ok : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
noncomputable def s9_D6 : BTree StP := (BL s9_G6x0)
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LL s9_B s9_W s9_I5 s9_G6x0_ok)
noncomputable def s9_G7x0 : List StP := [([w49,w65,w74,w94,w97],[4,9,2,8,16,3,13,5,1,19,6,46,47,38,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G7x0_ok : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := rfl
noncomputable def s9_D7 : BTree StP := (BL s9_G7x0)
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LL s9_B s9_W s9_I6 s9_G7x0_ok)
theorem s9_L : LowN true s9_R s9_T 8 := lowSearchT s9_B s9_I7 0 rfl
def s10_T : Nat := 0x003faa2a003faa2a
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,7,15),(4,0,16)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x00000000cccccccc,5,[0,3,2,4]) := mkSlice (w := 2) s10_B s2_B s2_L rfl
theorem s10_L : LowN true s10_R s10_T 6 := lowProjected (k := 5) s10_B s10_slice (by decide)
def s11_T : Nat := 0xeac8eac8eac8eac8
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  intro q h; cases h
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,9,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RL (3,1)) (RL (9,12))) (RL (6,10))) (RN (RL (6,2)) (RL (9,0)))) (RN (RN (RL (3,2)) (RL (6,12))) (RN (RL (6,4)) (RL (9,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0 : List StP := [([w49,w65,w74,w94],[4,2,3,8,1,9,7,6,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G3x0_ok : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
noncomputable def s11_D3 : BTree StP := (BL s11_G3x0)
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_G3x0_ok)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 0 rfl
def s12_T : Nat := 0x02ee02ee02ee02ee
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s12_B s1_B s1_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0x000a32fa000a32fa
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x00000000aaaaaaaa,4,[3,4,2,1]),(0x0000000033333333,4,[0,2,3,4]),(0x00000000cccccccc,4,[0,2,4,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s11_B s11_L rfl,mkSlice (w := 0) s13_B s12_B s12_L rfl,mkSlice (w := 2) s13_B s3_B s3_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s13_t : Tabs := (3,22,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (9,11))) (RL (3,2))) (RN (RN (RL (9,25)) (RL (17,20))) (RL (6,2)))) (RN (RN (RN (RL (4,20)) (RL (12,14))) (RL (4,22))) (RN (RL (1,2)) (RL (6,22))))) (RN (RN (RN (RN (RL (4,0)) (RL (12,8))) (RL (4,2))) (RN (RN (RL (17,25)) (RL (17,21))) (RL (6,20)))) (RN (RN (RN (RL (6,14)) (RL (17,16))) (RL (6,0))) (RN (RL (3,0)) (RL (9,8)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0 : List StP := [([w10,w65,w74,w94,w97],[4,6,3,5,1,2,7,8,21,10,12,14,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G4x0_ok : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
noncomputable def s13_D4 : BTree StP := (BL s13_G4x0)
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_G4x0_ok)
noncomputable def s13_G5x0 : List StP := [([w49,w65,w74,w94,w97],[1,19,2,4,6,3,5,17,22,15,9,16,20,13,18,24,25,23,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x0_ok : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
noncomputable def s13_D5 : BTree StP := (BL s13_G5x0)
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_G5x0_ok)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 0 rfl
def s14_T : Nat := 0xaac0aac0aac0aac0
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s14_B s0_B s0_L rfl
theorem s14_L : LowN true s14_R s14_T 4 := lowProjected (k := 3) s14_B s14_slice (by decide)
def s15_T : Nat := 0x000f808a000f808a
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x00000000cccccccc,5,[0,2,3,4]) := mkSlice (w := 2) s15_B s2_B s2_L rfl
theorem s15_L : LowN true s15_R s15_T 6 := lowProjected (k := 5) s15_B s15_slice (by decide)
def s16_T : Nat := 0x08f808f808f808f8
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s16_B s1_B s1_L rfl
theorem s16_L : LowN true s16_R s16_T 4 := lowProjected (k := 3) s16_B s16_slice (by decide)
def s17_T : Nat := 0xaac0ffc0aac0ffc0
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x0000000055555555,4,[1,2,3,4]) := mkSlice (w := 0) s17_B s16_B s16_L rfl
theorem s17_L : LowN true s17_R s17_T 5 := lowProjected (k := 4) s17_B s17_slice (by decide)
def s18_T : Nat := 0x000a22aa000a22aa
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,17,21),(3,3,11),(4,5,21)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x00000000aaaaaaaa,4,[3,4,2,1]) := phaseSlice (w := 1) (flip := true) s11_B s11_L rfl
theorem s18_L : LowN true s18_R s18_T 5 := lowProjected (k := 4) s18_B s18_slice (by decide)
def s19_T : Nat := 0xeaeaeac8eaeaeac8
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x000000000000ffff,4,[0,1,2,3]) := mkSlice (w := 0) s19_B s11_B s11_L rfl
theorem s19_L : LowN true s19_R s19_T 5 := lowProjected (k := 4) s19_B s19_slice (by decide)
def s20_T : Nat := 0x808a8a8a808a8a8a
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,17,25),(4,9,25)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x00000000aaaaaaaa,4,[3,4,2,1]) := phaseSlice (w := 1) (flip := true) s16_B s16_L rfl
theorem s20_L : LowN true s20_R s20_T 5 := lowProjected (k := 4) s20_B s20_slice (by decide)
def s21_T : Nat := 0x0188ffaa0188ffaa
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,24,28),(3,0,8),(4,1,17)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x000000000f0f0f0f,6,[0,1,3,4]) := mkSlice (w := 0) s21_B s6_B s6_L rfl
theorem s21_L : LowN true s21_R s21_T 7 := lowProjected (k := 6) s21_B s21_slice (by decide)
def stop_T : Nat := 0x0033373780b0b0b0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,20,28),(4,12,28),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xff00ff00ff00ff00,8,[2,0,1,4,5]),(0xaaaaaaaaaaaaaaaa,6,[2,3,4,1,5]),(0x5555555555555555,6,[5,3,2,4,1]),(0xaaaa0000aaaa0000,5,[2,1,3,5]),(0x5555555500000000,4,[1,4,3,2]),(0xa0a0a0a0a0a0a0a0,4,[5,3,4,1]),(0x00cc00cc00cc00cc,6,[0,2,4,5]),(0x000000ff000000ff,6,[2,0,5,1]),(0xffff0000ffff0000,6,[2,0,1,3,5]),(0x000000cc000000cc,5,[0,2,5]),(0x0000005500000055,3,[5,2,1]),(0xf0f0f0f0f0f0f0f0,5,[5,3,4,1,0]),(0x00000000f0f0f0f0,4,[3,4,1,0]),(0x0f0f0f0f0f0f0f0f,5,[5,0,3,1,4]),(0xffffffff00000000,5,[1,4,3,0,2]),(0x00000000ffffffff,5,[2,0,1,3,4]),(0x0f0f0f0f00000000,4,[1,4,3,0]),(0x00ff00ff00ff00ff,7,[2,0,4,5,1]),(0x00000000ffff0000,4,[2,0,1,3]),(0xa0a00000a0a00000,3,[5,3,1]),(0x00000000f0f00000,3,[3,1,0]),(0xaa00aa00aa00aa00,5,[2,1,4,5]),(0xf0f00000f0f00000,4,[5,3,1,0]),(0xf000f000f000f000,4,[5,4,1,0]),(0xa000a000a000a000,3,[5,4,1]),(0x0055005500550055,4,[5,2,4,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 8) stop_B s9_B s9_L rfl,mkSlice (w := 1) stop_B s10_B s10_L rfl,mkSlice (w := 0) stop_B s13_B s13_L rfl,mkSlice (w := 17) stop_B s2_B s2_L rfl,phaseSlice (w := 32) (flip := true) s11_B s11_L rfl,phaseSlice (w := 5) (flip := true) s14_B s14_L rfl,mkSlice (w := 2) stop_B s5_B s5_L rfl,mkSlice (w := 0) stop_B s6_B s6_L rfl,mkSlice (w := 16) stop_B s15_B s15_L rfl,mkSlice (w := 2) stop_B s4_B s4_L rfl,mkSlice (w := 0) stop_B s1_B s1_L rfl,phaseSlice (w := 4) (flip := true) s17_B s17_L rfl,phaseSlice (w := 4) (flip := true) s16_B s16_L rfl,mkSlice (w := 0) stop_B s18_B s18_L rfl,phaseSlice (w := 32) (flip := true) s19_B s19_L rfl,mkSlice (w := 0) stop_B s20_B s20_L rfl,phaseSlice (w := 32) (flip := true) s11_B s11_L rfl,mkSlice (w := 0) stop_B s21_B s21_L rfl,mkSlice (w := 16) stop_B s7_B s7_L rfl,phaseSlice (w := 21) (flip := true) s0_B s0_L rfl,phaseSlice (w := 20) (flip := true) s1_B s1_L rfl,mkSlice (w := 9) stop_B s2_B s2_L rfl,phaseSlice (w := 20) (flip := true) s8_B s8_L rfl,phaseSlice (w := 12) (flip := true) s8_B s8_L rfl,phaseSlice (w := 13) (flip := true) s0_B s0_L rfl,mkSlice (w := 0) stop_B s12_B s12_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[(3,1,2)])) (RL (0,[(1,0,4),(3,5,2)]))) (RL (1,[(0,1,2)]))) (RN (RN (RL (17,[])) (RL (0,[(1,0,4),(2,5,1),(0,5,2)]))) (RL (1,[(0,1,2),(1,0,4)])))) (RN (RN (RN (RL (9,[])) (RL (7,[(3,2,3)]))) (RL (0,[(3,0,1),(3,5,4)]))) (RN (RL (0,[(3,1,2),(1,0,4),(3,5,6)])) (RL (0,[(3,1,4),(1,5,0)]))))) (RN (RN (RN (RN (RL (2,[(1,0,2)])) (RL (0,[(1,0,4),(2,5,2)]))) (RL (9,[(1,0,1)]))) (RN (RL (6,[(0,1,3),(3,4,0)])) (RL (0,[(0,1,4),(1,0,4)])))) (RN (RN (RN (RL (9,[(1,1,2)])) (RL (0,[(0,0,4),(3,5,2),(0,6,1)]))) (RL (7,[(2,0,1),(3,4,2)]))) (RN (RL (0,[(2,0,4)])) (RL (0,[(0,0,4),(0,5,2)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (17,[(1,0,3),(0,5,1)]))) (RL (0,[(2,1,4),(1,0,1),(3,5,6)]))) (RN (RN (RL (0,[(3,1,4),(0,1,2)])) (RL (0,[(2,0,4),(1,0,4)]))) (RL (0,[(1,1,4),(0,1,4),(1,6,0)])))) (RN (RN (RN (RL (0,[(0,1,2),(0,0,4)])) (RL (0,[(0,0,4),(1,5,1),(0,2,6)]))) (RL (0,[(0,1,4),(2,0,1),(1,6,4)]))) (RN (RL (0,[(3,0,1),(3,1,2)])) (RL (0,[(3,0,2),(0,0,2)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(0,2,4)]))) (RL (0,[(2,0,4),(1,0,1)]))) (RN (RL (0,[(3,1,2),(3,5,4),(1,6,0)])) (RL (7,[(2,1,2),(3,4,3)])))) (RN (RN (RN (RL (7,[])) (RL (0,[(1,0,4),(0,5,1),(3,6,2)]))) (RL (9,[(2,0,2)]))) (RN (RL (0,[(3,1,4)])) (RL (0,[(0,0,2),(3,5,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (7,[(0,0,2),(1,4,1)]))) (RL (0,[(3,1,4),(0,0,1)]))) (RN (RN (RL (0,[(0,1,2),(1,0,1)])) (RL (17,[(1,0,3),(2,5,4)]))) (RL (7,[(1,1,2)])))) (RN (RN (RN (RL (6,[(3,0,3)])) (RL (1,[(2,0,4),(0,1,2)]))) (RL (0,[(3,0,1)]))) (RN (RL (0,[(0,0,1)])) (RL (0,[(0,0,2),(1,5,1)]))))) (RN (RN (RN (RN (RL (9,[(3,0,1),(1,3,2)])) (RL (7,[(2,0,2)]))) (RL (0,[(2,0,4),(1,0,1),(0,6,2)]))) (RN (RL (6,[(2,0,3)])) (RL (0,[(1,1,4),(0,5,0)])))) (RN (RN (RN (RL (6,[(3,1,3)])) (RL (0,[(0,0,4),(1,0,4)]))) (RL (17,[(2,0,1)]))) (RN (RL (0,[(0,0,1),(1,5,4)])) (RL (0,[(2,2,4),(0,5,0)])))))) (RN (RN (RN (RN (RN (RL (8,[(0,1,2)])) (RL (3,[(3,1,2)]))) (RL (0,[(2,1,4),(1,0,1)]))) (RN (RN (RL (7,[(0,0,2)])) (RL (0,[(0,3,4)]))) (RL (7,[(0,1,2),(3,4,0)])))) (RN (RN (RN (RL (0,[(3,1,2),(1,0,4)])) (RL (9,[(0,1,2),(3,3,0)]))) (RL (0,[(1,0,4),(2,0,1),(3,6,4)]))) (RN (RL (0,[(3,1,2),(0,1,4)])) (RL (6,[(2,1,3),(1,1,2)]))))) (RN (RN (RN (RN (RL (6,[(1,0,2)])) (RL (0,[(2,2,4),(1,5,0)]))) (RL (0,[(0,0,2),(0,5,1)]))) (RN (RL (8,[(3,1,2)])) (RL (17,[(2,1,3)])))) (RN (RN (RN (RL (0,[(2,0,1),(3,5,2)])) (RL (25,[]))) (RL (6,[(1,0,2),(2,4,1)]))) (RN (RL (0,[(0,0,1),(1,0,1)])) (RL (0,[(0,0,2),(0,2,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (0,[(3,1,2),(0,1,2)])) (RL (0,[(2,0,4),(3,0,2)]))) (RL (12,[(0,0,1)]))) (RN (RN (RL (0,[(1,1,4)])) (RL (0,[(1,0,4),(0,5,2),(0,1,6)]))) (RL (9,[(0,0,2),(1,3,1)])))) (RN (RN (RN (RL (9,[(1,0,2)])) (RL (0,[(0,3,4),(1,5,0)]))) (RL (0,[(3,0,1),(2,0,1)]))) (RN (RL (3,[(2,0,3)])) (RL (0,[(3,1,4),(3,5,0)]))))) (RN (RN (RN (RN (RL (6,[(1,0,2),(3,0,1),(1,5,3)])) (RL (0,[(1,0,4),(2,5,3)]))) (RL (0,[(1,0,4),(1,0,1),(0,6,2)]))) (RN (RL (6,[(0,0,1)])) (RL (17,[(1,1,3)])))) (RN (RN (RN (RL (6,[(2,1,3)])) (RL (0,[(0,0,4),(3,5,2)]))) (RL (0,[(2,0,1),(0,1,4),(1,6,0)]))) (RN (RL (0,[(0,0,1),(3,5,2)])) (RL (0,[(0,0,2),(1,5,4)])))))) (RN (RN (RN (RN (RN (RL (6,[(0,1,3),(1,4,0)])) (RL (17,[(1,0,3),(2,5,1)]))) (RL (8,[(2,1,4),(1,0,4)]))) (RN (RN (RL (0,[(0,0,4)])) (RL (0,[(2,0,4),(3,0,4)]))) (RL (0,[(0,1,4),(1,5,0),(0,2,6)])))) (RN (RN (RN (RL (9,[(0,1,2)])) (RL (0,[(2,0,4),(0,0,4),(1,6,1)]))) (RL (17,[(2,0,1),(1,5,3)]))) (RN (RL (0,[(3,1,2),(0,1,4),(1,6,0)])) (RL (6,[(1,1,2),(1,1,3)]))))) (RN (RN (RN (RN (RL (9,[(3,0,1)])) (RL (0,[(3,0,4),(0,2,4),(3,6,0)]))) (RL (0,[(2,1,4)]))) (RN (RL (0,[(3,1,2),(3,5,4),(3,6,0)])) (RL (0,[(2,1,4),(3,5,0)])))) (RN (RN (RN (RL (13,[])) (RL (0,[(1,0,4),(0,5,1),(0,5,2)]))) (RL (9,[(2,0,1)]))) (RN (RL (0,[(0,0,1),(1,0,1),(3,5,6)])) (RL (0,[(2,0,4),(0,0,2),(3,6,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (7,[(0,0,2),(3,4,1)]))) (RL (7,[(0,0,1)]))) (RN (RN (RL (11,[(3,0,4)])) (RL (0,[(1,0,4),(2,5,3),(0,5,2)]))) (RL (9,[(3,0,2)])))) (RN (RN (RN (RL (0,[(0,1,2),(0,0,4),(1,5,6)])) (RL (6,[(1,1,2),(0,4,3)]))) (RL (8,[(3,2,3)]))) (RN (RL (8,[(0,0,1)])) (RL (0,[(3,0,2)]))))) (RN (RN (RN (RN (RL (0,[(0,1,2),(3,5,0),(3,6,4)])) (RL (0,[(0,2,4),(1,5,1)]))) (RL (0,[(0,1,4),(1,5,0)]))) (RN (RL (1,[(1,0,4)])) (RL (0,[(2,1,4),(3,5,2)])))) (RN (RN (RN (RL (11,[])) (RL (0,[(3,0,4),(0,0,4)]))) (RL (0,[(2,0,1),(1,0,4)]))) (RN (RL (0,[])) (RL (0,[(3,0,4),(3,5,2)])))))) (RN (RN (RN (RN (RN (RL (0,[(0,1,2),(1,5,0)])) (RL (7,[(1,0,2),(0,4,3)]))) (RL (7,[(1,0,1)]))) (RN (RL (7,[(3,0,2)])) (RL (0,[(0,1,4),(1,1,4)])))) (RN (RN (RN (RL (6,[(1,1,3)])) (RL (22,[(3,0,3)]))) (RL (21,[(2,0,3)]))) (RN (RL (0,[(2,1,4),(3,1,2)])) (RL (0,[(0,0,2),(1,5,3)]))))) (RN (RN (RN (RN (RL (6,[(1,0,2),(1,0,3)])) (RL (6,[(3,2,3)]))) (RL (0,[(3,0,1),(1,5,4)]))) (RN (RL (0,[(2,0,4),(3,1,2)])) (RL (0,[(2,1,4),(1,0,4)])))) (RN (RN (RN (RL (15,[])) (RL (0,[(1,0,4),(2,5,1),(3,6,2)]))) (RL (6,[(1,0,2),(0,4,3)]))) (RN (RL (2,[(0,1,3)])) (RL (0,[(2,0,4),(0,0,2)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[(0,1,2)])) (RL (0,[(3,0,2),(1,0,4)]))) (RL (5,[(0,1,2)]))) (RN (RN (RL (18,[])) (RL (0,[(1,0,4),(2,5,2),(2,5,1)]))) (RL (9,[(0,0,2)])))) (RN (RN (RN (RL (6,[(1,0,3)])) (RL (0,[(2,2,4),(3,0,4)]))) (RL (0,[(3,0,1),(2,0,1),(1,6,4)]))) (RN (RL (0,[(3,1,2),(1,0,4),(0,6,2)])) (RL (0,[(1,0,4),(2,5,1)]))))) (RN (RN (RN (RN (RL (6,[(3,0,1),(1,4,3)])) (RL (17,[(1,0,3),(2,5,2)]))) (RL (8,[(1,0,4)]))) (RN (RL (1,[(2,0,4)])) (RL (0,[(3,0,4),(0,1,4)])))) (RN (RN (RN (RL (6,[(1,1,3),(2,4,2)])) (RL (0,[(0,0,4),(3,5,2),(2,6,1)]))) (RL (0,[(0,1,4),(3,5,0)]))) (RN (RL (17,[(2,0,3)])) (RL (0,[(1,0,4),(0,5,2)])))))) (RN (RN (RN (RN (RN (RL (6,[(1,0,1)])) (RL (7,[(1,0,2),(0,4,1)]))) (RL (0,[(2,1,4),(1,0,1),(0,6,2)]))) (RN (RN (RL (0,[(0,0,4),(1,5,1)])) (RL (0,[(3,0,4),(1,0,4)]))) (RL (7,[(0,1,2),(1,4,0)])))) (RN (RN (RN (RL (6,[(0,1,3)])) (RL (0,[(1,0,4),(0,0,4),(1,6,1)]))) (RL (0,[(2,0,1),(1,5,4)]))) (RN (RL (14,[(1,3,4)])) (RL (6,[(1,1,2)]))))) (RN (RN (RN (RN (RL (0,[(0,1,2),(3,5,0),(1,5,3)])) (RL (0,[(2,2,4),(0,2,4)]))) (RL (0,[(1,0,1),(0,5,4)]))) (RN (RL (6,[(0,0,3),(3,4,1)])) (RL (0,[(2,1,4),(1,5,0)])))) (RN (RN (RN (RL (8,[])) (RL (9,[(1,1,2),(0,3,0)]))) (RL (6,[(2,0,3),(1,0,2)]))) (RN (RL (0,[(0,0,1),(3,5,4)])) (RL (6,[(2,1,3),(3,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (17,[(0,0,3),(3,5,1)]))) (RL (17,[(0,0,1)]))) (RN (RN (RL (0,[(3,1,2),(2,0,1),(1,6,4)])) (RL (0,[(1,0,4),(0,5,2),(0,5,3)]))) (RL (7,[(3,1,2)])))) (RN (RN (RN (RL (0,[(3,1,2),(0,0,4)])) (RL (0,[(3,0,3)]))) (RL (7,[(3,0,1)]))) (RN (RL (0,[(0,1,4)])) (RL (7,[(0,0,3)]))))) (RN (RN (RN (RN (RL (6,[(3,0,1),(3,4,3)])) (RL (0,[(0,2,4),(3,5,1)]))) (RL (1,[(2,1,3)]))) (RN (RL (6,[(0,0,3)])) (RL (0,[(1,1,4),(2,5,0)])))) (RN (RN (RN (RL (9,[(3,1,2)])) (RL (0,[(2,0,4),(0,0,4)]))) (RL (7,[(2,0,1)]))) (RN (RL (0,[(1,0,4),(0,5,1)])) (RL (0,[(3,0,2),(0,5,4)])))))) (RN (RN (RN (RN (RN (RL (2,[(2,0,2)])) (RL (23,[]))) (RL (0,[(2,1,4),(1,0,1),(1,0,4)]))) (RN (RL (0,[(3,0,4)])) (RL (0,[(0,1,4),(1,1,4),(3,5,6)])))) (RN (RN (RN (RL (0,[(0,1,2),(1,0,4),(3,5,6)])) (RL (0,[(1,0,4),(0,0,4),(3,6,1)]))) (RL (0,[(1,0,4),(0,1,4),(3,6,0)]))) (RN (RL (8,[(2,1,4)])) (RL (0,[(2,0,4),(0,0,2),(1,6,3)]))))) (RN (RN (RN (RN (RL (0,[(0,1,2),(1,5,3),(1,5,4)])) (RL (0,[(2,2,4),(3,5,0)]))) (RL (0,[(3,0,1),(3,5,2)]))) (RN (RL (0,[(3,1,2),(0,0,4),(1,5,6)])) (RL (7,[(2,1,2)])))) (RN (RN (RN (RL (14,[])) (RL (0,[(1,0,4),(2,5,3),(0,5,1)]))) (RL (15,[(0,3,4)]))) (RN (RL (9,[(0,0,1)])) (RL (0,[(0,0,2),(1,0,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (17,[(0,0,3),(1,5,1)]))) (RL (0,[(3,1,4),(0,0,1),(1,5,6)]))) (RN (RN (RL (0,[(0,1,2),(0,1,4),(1,6,0)])) (RL (0,[(1,0,4),(0,5,2),(3,1,6)]))) (RL (9,[(0,0,2),(3,3,1)])))) (RN (RN (RN (RL (0,[(0,1,2),(3,5,4)])) (RL (0,[(2,0,4),(1,0,3)]))) (RL (0,[(3,0,1),(1,1,4)]))) (RN (RL (0,[(3,0,4),(3,1,2)])) (RL (0,[(0,0,2),(3,5,1)]))))) (RN (RN (RN (RN (RL (0,[(0,1,2),(1,5,3),(3,5,0),(1,7,4)])) (RL (0,[(1,0,4),(0,5,3)]))) (RL (8,[(2,0,4)]))) (RN (RL (6,[(1,1,3),(0,4,0)])) (RL (0,[(1,1,4),(0,5,2)])))) (RN (RN (RN (RL (9,[(2,1,2)])) (RL (0,[(0,0,4),(1,5,2)]))) (RL (0,[(2,0,1),(0,1,4)]))) (RN (RL (0,[(2,0,1)])) (RL (0,[(2,0,4),(3,5,2)])))))) (RN (RN (RN (RN (RN (RL (7,[(0,1,3)])) (RL (7,[(1,0,2),(2,4,1)]))) (RL (0,[(2,1,4),(1,0,4),(1,0,1),(0,7,2)]))) (RN (RN (RL (17,[(0,0,3)])) (RL (6,[(3,2,3),(1,4,1)]))) (RL (22,[])))) (RN (RN (RN (RL (0,[(3,0,4),(0,1,2)])) (RL (0,[(0,0,4),(3,5,1),(3,6,2)]))) (RL (7,[(2,0,1),(1,4,2)]))) (RN (RL (0,[(3,1,2),(0,1,4),(3,6,0)])) (RL (0,[(1,0,4),(0,0,2),(1,6,3)]))))) (RN (RN (RN (RN (RL (6,[(1,1,3),(2,4,0)])) (RL (0,[(3,0,4),(0,2,4)]))) (RL (0,[(1,0,1),(2,5,4)]))) (RN (RL (7,[(3,1,3)])) (RL (0,[(2,1,4),(3,1,4)])))) (RN (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(1,0,4),(2,5,2),(0,5,1)]))) (RL (11,[(0,1,2)]))) (RN (RL (0,[(0,0,1),(1,0,1),(0,6,2)])) (RL (0,[(0,0,2),(0,2,4),(1,0,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (7,[(1,0,2)]))) (RL (2,[(2,1,4)]))) (RN (RN (RL (0,[(0,1,2),(2,0,1),(3,6,4)])) (RL (0,[(1,0,4),(2,5,3),(2,5,2)]))) (RL (0,[(0,1,4),(3,5,2)])))) (RN (RN (RN (RL (9,[(0,1,2),(1,3,0)])) (RL (0,[(2,0,3),(1,0,4)]))) (RL (0,[(0,1,4),(1,5,0),(2,0,1),(1,7,4)]))) (RN (RL (0,[(3,1,2),(0,0,1)])) (RL (0,[(0,0,2)]))))) (RN (RN (RN (RN (RL (6,[(3,0,1),(1,0,2)])) (RL (0,[(2,2,4)]))) (RL (0,[(1,0,1),(1,0,4)]))) (RN (RL (6,[(0,0,3),(1,4,1)])) (RL (2,[(1,1,4)])))) (RN (RN (RN (RL (12,[])) (RL (0,[(0,0,4),(1,0,4),(3,5,6)]))) (RL (0,[(2,0,4),(2,0,1)]))) (RN (RL (19,[])) (RL (0,[(1,0,4)])))))) (RN (RN (RN (RN (RN (RL (6,[(3,0,1)])) (RL (24,[]))) (RL (0,[(1,0,1),(0,5,2)]))) (RN (RL (6,[(2,0,1)])) (RL (7,[(0,1,2)])))) (RN (RN (RN (RL (0,[(0,1,2),(1,0,4),(0,6,2)])) (RL (0,[(3,0,4),(0,0,4),(3,6,1)]))) (RL (0,[(2,0,1),(3,5,4)]))) (RN (RL (0,[(0,0,4),(3,5,1)])) (RL (0,[(0,2,4),(3,5,0)]))))) (RN (RN (RN (RN (RL (0,[(0,1,2),(1,5,3)])) (RL (0,[(2,2,4),(1,5,3)]))) (RL (20,[]))) (RN (RL (3,[(1,0,3)])) (RL (0,[(2,1,4),(3,0,4)])))) (RN (RN (RN (RL (16,[])) (RL (9,[(1,1,2),(2,3,0)]))) (RL (6,[(1,0,2),(0,4,3),(1,1,5)]))) (RN (RL (6,[(0,0,1),(1,0,2)])) (RL (0,[(3,0,2),(1,5,4)]))))))))))
def stop_t : Tabs := (333,197,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (34,50)) (RL (15,46))) (RN (RL (13,28)) (RL (42,3)))) (RN (RN (RL (20,16)) (RL (36,8))) (RL (31,61)))) (RN (RN (RN (RL (7,22)) (RL (34,39))) (RL (41,56))) (RN (RN (RL (32,1)) (RL (15,10))) (RL (37,39))))) (RN (RN (RN (RN (RL (34,38)) (RL (5,29))) (RL (40,0))) (RN (RN (RL (40,8)) (RL (52,56))) (RL (23,29)))) (RN (RN (RN (RL (15,14)) (RL (13,39))) (RL (31,27))) (RN (RN (RL (4,38)) (RL (23,24))) (RL (34,10)))))) (RN (RN (RN (RN (RN (RL (32,0)) (RL (33,57))) (RN (RL (4,22)) (RL (52,54)))) (RN (RN (RL (32,8)) (RL (41,9))) (RL (12,29)))) (RN (RN (RN (RL (5,1)) (RL (5,17))) (RL (32,2))) (RN (RN (RL (15,39)) (RL (21,0))) (RL (15,22))))) (RN (RN (RN (RN (RL (12,6)) (RL (23,19))) (RL (34,43))) (RN (RN (RL (36,0)) (RL (7,19))) (RL (4,2)))) (RN (RN (RN (RL (32,35)) (RL (32,6))) (RL (15,38))) (RN (RN (RL (23,50)) (RL (33,16))) (RL (12,1))))))) (RN (RN (RN (RN (RN (RN (RL (12,28)) (RL (23,51))) (RN (RL (41,35)) (RL (48,24)))) (RN (RN (RL (33,0)) (RL (37,35))) (RL (44,56)))) (RN (RN (RN (RL (7,3)) (RL (5,3))) (RL (13,1))) (RN (RN (RL (12,14)) (RL (20,17))) (RL (7,46))))) (RN (RN (RN (RN (RL (48,56)) (RL (15,30))) (RL (23,39))) (RN (RN (RL (7,38)) (RL (5,28))) (RL (42,38)))) (RN (RN (RN (RL (12,8)) (RL (20,56))) (RL (48,28))) (RN (RN (RL (49,57)) (RL (31,11))) (RL (7,29)))))) (RN (RN (RN (RN (RN (RL (7,6)) (RL (44,38))) (RL (13,0))) (RN (RN (RL (48,16)) (RL (49,51))) (RL (20,6)))) (RN (RN (RN (RL (23,22)) (RL (12,9))) (RL (20,50))) (RN (RN (RL (41,57)) (RL (23,16))) (RL (23,28))))) (RN (RN (RN (RN (RL (31,29)) (RL (32,9))) (RL (7,55))) (RN (RN (RL (52,60)) (RL (12,16))) (RL (5,39)))) (RN (RN (RN (RL (5,0)) (RL (33,56))) (RL (7,51))) (RN (RN (RL (42,43)) (RL (40,57))) (RL (13,9)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (20,28)) (RL (23,6))) (RN (RL (36,39)) (RL (42,6)))) (RN (RN (RL (34,6)) (RL (36,56))) (RL (31,63)))) (RN (RN (RN (RL (7,35)) (RL (4,3))) (RL (42,35))) (RN (RN (RL (7,2)) (RL (15,63))) (RL (48,35))))) (RN (RN (RN (RN (RL (7,39)) (RL (15,2))) (RL (4,8))) (RN (RN (RL (15,6)) (RL (4,11))) (RL (34,46)))) (RN (RN (RN (RL (34,2)) (RL (20,1))) (RL (41,43))) (RN (RN (RL (48,0)) (RL (23,30))) (RL (40,35)))))) (RN (RN (RN (RN (RN (RL (34,35)) (RL (37,1))) (RL (7,47))) (RN (RN (RL (7,14)) (RL (44,0))) (RL (15,28)))) (RN (RN (RN (RL (31,28)) (RL (7,11))) (RL (40,56))) (RN (RN (RL (20,0)) (RL (23,1))) (RL (21,17))))) (RN (RN (RN (RN (RL (13,29)) (RL (23,54))) (RL (4,16))) (RN (RN (RL (44,60)) (RL (12,3))) (RL (4,39)))) (RN (RN (RN (RL (21,28)) (RL (33,9))) (RL (20,29))) (RN (RN (RL (34,0)) (RL (36,16))) (RL (12,38))))))) (RN (RN (RN (RN (RN (RN (RL (4,6)) (RL (32,56))) (RN (RL (42,46)) (RL (48,57)))) (RN (RN (RL (23,55)) (RL (40,38))) (RL (7,30)))) (RN (RN (RN (RL (12,0)) (RL (5,6))) (RL (15,35))) (RN (RN (RL (7,1)) (RL (20,54))) (RL (15,3))))) (RN (RN (RN (RN (RL (33,35)) (RL (21,16))) (RL (34,3))) (RN (RN (RL (4,28)) (RL (7,10))) (RL (49,56)))) (RN (RN (RN (RL (33,1)) (RL (31,19))) (RL (15,29))) (RN (RN (RL (7,0)) (RL (32,3))) (RL (7,43)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (5,16))) (RL (32,38))) (RN (RN (RL (15,47)) (RL (52,28))) (RL (21,1)))) (RN (RN (RN (RL (48,50)) (RL (12,22))) (RL (5,35))) (RN (RN (RL (20,22)) (RL (23,18))) (RL (32,39))))) (RN (RN (RN (RN (RL (21,29)) (RL (33,8))) (RL (31,30))) (RN (RN (RL (4,1)) (RL (12,39))) (RL (15,43)))) (RN (RN (RN (RL (36,38)) (RL (34,14))) (RL (13,8))) (RN (RN (RL (4,14)) (RL (41,8))) (RL (15,11))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0 : List StP := [([w59,w62,w94,w97,w114],[87,2,34,3,8,7,119,102,60,42,62,1,20,54]),([w21,w62,w89,w97,w114],[1,48,3,2,4,5,13,155,91,125,87,157,62,154]),([w21,w65,w88,w97,w109],[31,1,7,3,5,2,13,71,30,4,60,17]),([0x7744774473407340,w64,w74,w97,w106],[2,8,13,1,10,7,5,20,37,60,152,78,79]),([w40,w74,w95,w97,w106],[8,5,10,7,4,185,29,17,130,72,78,54,103,69,75,79]),([0x774477447f407f40,w64,w74,w97,w106],[2,8,13,1,10,7,5,20,37,60,152,78,79])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_D4 : BTree StP := (BL stop_G4x0)
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_G4x0_ok)
noncomputable def stop_G5x0 : List StP := [([w21,w34,w65,w74,w97,w106],[7,8,1,3,43,2,4,32,30,13,20,143,31,5,52,49]),([0x88aa88aa80a080a0,w65,w66,w74,w97,w106],[4,20,3,10,1,7,9,6,2,29,30,17,13,57,5]),([w48,w65,w66,w74,w97,w106],[4,2,7,20,3,10,1,9,6,29,30,17,13,57,5]),([w7,w49,w65,w66,w74,w106],[3,7,4,1,2,12,6,11,18,17,30,13,9,10]),([w40,w64,w74,w92,w97,w106],[8,10,7,4,2,5,11,22,6,186,17,130,72,103,69,78,54,44,75,79,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w17,w27,w65,w94,w97,w106],[8,34,2,3,1,9,7,29,22,20,54,4,42,18,84]),([w21,w65,w74,w81,w97,w106],[8,7,1,3,43,35,2,4,13,20,30,144,72,32,31]),([w21,w49,w50,w65,w97,w114],[7,1,2,4,18,8,30,91,13,44,20,34,29,17,31,88,95,5,69,52,54]),([w21,w65,w88,w97,w106,w113],[8,1,3,18,7,2,4,12,13,20,143,30,52,49,31,5]),([w21,w32,w62,w74,w97,w106],[1,3,8,9,2,11,4,32,13,5]),([w21,w65,w87,w97,w106,w114],[7,1,2,4,18,8,13,30,44,91,20,29,69,88,52,17,34,31,95,54,5]),([w17,w21,w49,w65,w97,w106],[8,18,7,1,2,4,20,31,52,54,5,30,13,44,161,29,17,34,69,88,95]),([w57,w65,w94,w97,w106,w114],[3,7,4,18,8,1,19,22,38,42,17,34,13,64,87,84,124,74,20,54,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w53,w65,w70,w94,w97,w106],[8,22,2,3,1,9,18,29,60,20,5,120,107,99,10,84,284]),([w49,w65,w92,w105,w106],[4,44,5,7,8,133,15,12,89,9,389,390,385,387]),([w21,w33,w64,w74,w97,w106],[7,31,1,10,2,4,6,35,30,13,71,44,144,29,17,60,69,136,79]),([w22,w33,w64,w74,w97,w106],[7,31,1,10,2,4,6,35,30,13,71,44,144,29,17,60,69,136,79])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w39,w65,w70,w74,w94,w97],[7,4,3,50,10,1,22,8,42,38,17,57,87,13,64,9,53,70,75,172,138,214]),([w17,w41,w65,w74,w94,w97],[5,34,3,7,4,1,10,70,53,75,22,18,38,42,17,87,13,64,124,84]),([w21,w65,w74,w86,w97,w106],[31,7,1,3,5,2,4,24,6,13,71,30,37,61]),([w21,w47,w65,w74,w97,w109],[31,1,2,4,7,6,12,5,108,13,71,44,30,81,10,69,136,17,0]),([w21,w30,w65,w88,w97,w106],[1,3,18,7,31,2,12,4,30,13,71,37,8,60,5,0]),([w63,w65,w88,w94,w97,w106],[8,3,1,18,5,19,7,4,22,38,42,13,64,74,20,84,124]),([w15,w21,w49,w62,w74,w97],[3,1,2,4,12,5,8,37,49,35,34,30,94,13,20,48,31,65,101]),([w17,w21,w49,w65,w74,w97],[10,7,18,1,2,5,4,73,75,30,13,166,44,29,34,17,88,69,95]),([w7,w21,w48,w65,w74,w106],[3,7,1,54,10,2,4,11,6,9,17,30,13,29,57]),([w15,w55,w65,w74,w94,w97],[2,3,1,7,29,6,26,8,5,18,37,4,42,146,119,20])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w65,w90,w94,w97,w106,w108],[8,2,29,3,1,22,6,20,26,121,42,7,18]),([w0,w59,w65,w94,w97,w114],[7,3,8,2,19,34,87,1,61,17,4,54,337,336,0]),([w0,w21,w65,w89,w97,w114],[3,21,7,1,2,4,5,30,61,17,13,155,91,83,87,157,52,104,0]),([w42,w65,w88,w94,w97,w106],[8,3,1,18,5,50,7,4,22,38,42,13,64,74,20,84,124]),([w65,w88,w94,w97,w109],[31,24,2,3,5,51,25,1,34,11,14,15,96,140,16,23,365,293,0]),([0x4455445540504050,w65,w66,w74,w97,w106],[20,4,10,1,9,7,30,29,2,6,17,119,69,57,171,35,175,79]),([w33,w65,w66,w74,w97,w106],[7,2,71,3,4,10,1,9,29,30,17,6,13,57,35]),([w21,w48,w64,w74,w97,w106],[7,8,1,10,2,4,5,30,13,20,44,37,29,31,17,72,69,78,79]),([w22,w48,w64,w74,w97,w106],[7,8,1,10,2,4,5,30,13,20,44,37,29,31,17,72,69,78,79])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w65,w74,w84,w94,w97,w110],[4,7,2,3,1,5,24,19,13,50,116,6,77,38,17]),([w65,w72,w84,w94,w97,w106],[146,43,3,1,19,8,5,22,29,174,170,50,150,116,173,74,20,93,115]),([w65,w74,w77,w94,w97,w108],[8,22,32,2,3,1,26,5,60,34,20,50,121,43,42]),([0x8484848484848484,w65,w74,w94,w97,w106],[8,3,1,5,10,50,7,4,22,38,42,13,64,74,20,53,70]),([w21,w35,w65,w74,w97,w106],[7,48,1,3,10,2,4,5,30,13,125,37,66,31,49,60]),([0xc8c8c8c840404040,w65,w74,w94,w97,w106],[8,2,3,5,1,7,24,22,6,4,42,130,20,61,37]),([w59,w62,w74,w94,w97,w106],[22,6,7,8,2,24,5,1,3,42,20,37,0]),([w21,w62,w74,w89,w97,w106],[1,3,5,48,6,2,11,4,24,13,8,35,0]),([w62,w65,w89,w94,w97,w114],[34,48,2,3,1,26,7,22,4,61,42,160,125,154,0]),([0x040404048c8c8c8c,w65,w74,w94,w97,w106],[8,3,1,5,2,50,7,4,22,38,43,13,29,20,61,37]),([w42,w56,w74,w94,w97,w106],[4,7,8,3,1,5,10,50,22,38,42,13,64,74,20,53,70]),([w56,w65,w74,w94,w97,w109],[31,2,1,5,3,7,50,4,77,6,122,29,71,38,17]),([w10,w21,w65,w74,w97,w109],[3,7,2,4,6,31,1,5,108,29,21,81,35,13,71,30,60,17]),([w28,w42,w74,w94,w97,w106],[4,7,8,3,1,5,2,50,22,13,10,38,43,20,61,37]),([w28,w65,w74,w94,w97,w109],[31,2,1,7,3,5,50,4,77,6,176,110,71,38,17]),([w21,w31,w49,w50,w65,w97],[7,1,3,8,5,2,4,20,30,37,13,31,18,52,49,29,17,85]),([w21,w31,w49,w65,w97,w114],[7,1,18,5,2,4,91,30,13,44,73,34,88,95,8,29,17,35,69,62,58]),([w21,w49,w62,w74,w97,w114],[1,6,2,4,5,34,3,30,13,91,73,110,65,35,88,62,8,58,0]),([w2,w21,w65,w87,w97,w106],[7,1,3,8,5,2,4,20,52,31,18,13,30,37,29,85,17,49]),([w11,w21,w65,w74,w97,w114],[7,3,2,4,34,5,1,30,29,18,17,35,13,91,73,88,62,8,58]),([w11,w15,w21,w65,w74,w97],[7,3,1,5,8,2,4,49,30,29,31,17,37,85,18,13,20,52]),([w21,w26,w64,w74,w97,w106],[8,1,3,10,9,2,5,119,20,37,4,7,6,0]),([w7,w21,w49,w64,w74,w106],[3,7,1,54,10,2,4,11,6,9,17,30,13,29,57]),([w2,w57,w65,w94,w97,w106],[3,2,1,7,4,8,5,19,20,18,22,38,17,76,13,85,37]),([w13,w57,w74,w94,w97,w106],[4,7,8,5,3,1,2,19,22,13,43,38,17,76,20,18,37]),([w55,w65,w74,w94,w97,w114],[2,1,18,5,7,22,29,26,4,34,42,17,84,95,8,44,73,58]),([w13,w55,w74,w94,w97,w106],[22,7,8,2,29,26,1,3,4,72,42,57,20,18,37]),([w22,w26,w64,w74,w97,w106],[8,1,3,10,9,2,5,119,20,37,4,7,6,0]),([w7,w22,w49,w64,w74,w106],[3,7,1,54,10,2,4,11,6,9,17,30,13,29,57])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([0xc4c4c4c480808080,w65,w74,w94,w97,w106],[8,3,1,43,5,7,29,22,50,38,42,109,13,64,74,20,93,115]),([w56,w63,w74,w94,w97,w106],[4,7,8,43,3,1,5,22,19,13,64,50,38,42,74,20,93,115]),([w21,w49,w61,w74,w97,w109],[21,1,14,34,2,16,4,12,5,13,83,49,35,111]),([w21,w49,w61,w74,w97,w106],[8,1,5,3,2,4,12,30,94,13,20,37,48,31,65,101,49,35,34]),([0x4444444488888888,w65,w74,w94,w97,w106],[8,3,1,43,5,19,7,4,22,38,42,13,64,74,20,93,115]),([w28,w63,w74,w94,w97,w106],[4,7,8,43,3,1,5,19,22,13,64,38,42,74,20,93,115]),([w21,w40,w64,w74,w97,w106],[8,1,10,3,5,2,7,13,20,37,29,6,17,4,72,469]),([w22,w40,w64,w74,w97,w106],[8,1,10,3,5,2,7,13,20,37,29,6,17,4,72,469])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_G5x7 : List StP := [([w65,w74,w94,w99,w110],[3,5,139,128,114,51,34,2,6,11,216,204,217]),([w37,w65,w74,w94,w99,w110],[114,11,6,3,5,4,2,10,34,17,13,70]),([w37,w43,w65,w74,w94,w99],[4,3,6,114,10,19,17,8,117,100,5,53,70,13,64,150,116,214]),([w65,w70,w74,w94,w99,w111],[4,46,76,17,8,10,32,19,13,64,9,53,70,74,20,100,117,3,211]),([w65,w72,w74,w94,w99,w106],[4,3,10,5,6,17,8,102,114,13,64,19,100,117,7,74,20,53,70]),([w65,w74,w83,w94,w99,w106],[8,4,17,10,3,1,5,19,102,13,64,74,20,100,117,7,53,70]),([w44,w65,w74,w94,w99,w106],[4,17,8,3,6,10,19,102,100,117,5,13,64,57,74,20,45,53,70]),([w49,w64,w74,w95,w97,w106],[7,8,5,1,10,9,2,105,31,94,17,4,123,78,79,439,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BL stop_G5x2))) (BN (BN (BL stop_G5x3) (BL stop_G5x4)) (BN (BL stop_G5x5) (BL stop_G5x6)))) (BL [])) (BL [])) (BL stop_G5x7))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x1_ok) (LL stop_B stop_W stop_I4 stop_G5x2_ok))) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x3_ok) (LL stop_B stop_W stop_I4 stop_G5x4_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x5_ok) (LL stop_B stop_W stop_I4 stop_G5x6_ok)))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I4 stop_G5x7_ok))
noncomputable def stop_G6x0 : List StP := [([0x0707070700000000,w41,w65,w74,w94,w97,w106],[2,3,1,4,24,11,7,8,6,9,5,22,19,38,17,43,13,18,45,211]),([0x0f0f0f0f08080808,w41,w65,w74,w94,w97,w106],[2,3,10,1,7,4,6,24,11,19,5,22,38,17,13,8,45,202]),([w27,w65,w74,w94,w97,w106,w107],[8,2,1,3,9,6,22,29,11,7,4,42,10]),([w27,w65,w74,w80,w94,w97,w106],[8,2,3,1,9,7,22,66,11,4,42,10,261]),([w45,w65,w74,w92,w101,w106],[5,159,4,8,2,6,15,17,21,7,12,9,48,44,327,325,324,328]),([w65,w74,w81,w94,w97,w106],[8,4,2,3,1,7,15,35,129,12,11,9,27,25,204,203,329,0]),([w21,w32,w45,w65,w74,w97,w106],[1,3,2,4,11,7,8,9,32,30,13,5,113,31,17,10,35,0]),([w56,w65,w74,w94,w97,w106,w113],[8,2,1,3,9,6,29,49,7,43,4,77,122,20,93,38,5,0]),([w21,w49,w65,w74,w97,w106,w107],[7,8,1,3,2,4,12,11,6,9,30,13,17,10]),([w10,w21,w65,w74,w97,w106,w113],[3,1,2,4,12,43,28,8,6,7,108,21,81,13,20,158,30,31,5,0]),([w49,w50,w65,w94,w97,w114],[4,2,3,8,7,1,19,34,17,5,293,261,370,204,260,0]),([w21,w49,w50,w65,w74,w97,w106],[7,1,8,3,2,4,12,11,6,30,13,17,9,10,45,375,0]),([w28,w65,w74,w94,w97,w106,w113],[8,2,1,3,19,43,7,49,6,29,4,77,122,20,93,38,5,0]),([w31,w49,w65,w92,w97,w106],[6,12,11,8,5,4,18,105,44,357,287,296]),([w49,w65,w71,w74,w92,w97,w106],[4,6,5,15,21,16,1,2,52,85,8,156,149,18,44,195,58,357,254,367]),([w0,w21,w32,w65,w74,w97,w106],[8,3,1,2,4,11,9,7,32,30,31,17,10,13,5,0]),([w49,w54,w65,w82,w94,w97,w106],[7,3,2,28,24,8,9,12,10,1,145,31,38,17,35,4,19,107,67,20,54,53,203]),([w21,w48,w65,w74,w97,w106,w114],[1,7,2,4,3,12,11,6,30,13,9,17,18,10,8,5,281,423,463,0]),([w11,w65,w74,w92,w97,w106],[80,6,4,1,89,9,5,15,2,12,11,39,28,16,44,278,328,324,500,309]),([w33,w65,w74,w93,w97,w106],[6,12,1,11,14,31,35,15,4,16,23,9,140,36,225,253,259,465]),([w7,w23,w49,w74,w94,w106],[1,14,12,6,11,182,56,9,23,36,16,10,15,247,253,525,259])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w25,w27,w52,w65,w94,w97,w106],[2,3,1,8,9,22,29,11,7,86,6,4,42,26,43,5,284]),([w23,w48,w74,w94,w97,w106],[3,25,4,15,2,62,14,36,9,23,16,281,261,252,513]),([w48,w65,w74,w94,w96,w106],[4,2,3,25,15,8,14,5,16,10,1,511,261,252]),([w33,w64,w74,w94,w97,w106],[1,11,4,35,14,7,31,40,15,9,6,96,205,204,401,518,0]),([w49,w64,w74,w92,w97,w106],[5,4,11,8,7,98,1,15,12,6,9,2,80,78,44,317,468,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w65,w74,w84,w94,w97,w106,w111],[4,2,24,3,1,19,6,7,43,13,116,77,76,5,204,208,0]),([w41,w43,w65,w74,w94,w97,w106],[3,8,2,1,7,4,6,24,11,22,38,17,10,13,204]),([w37,w38,w65,w74,w94,w97,w106],[4,3,1,2,24,7,50,38,5,13,138,204]),([w39,w65,w74,w94,w97,w106],[3,177,4,25,2,6,24,1,23,10,184,22,13,11,36,225,204,243,0]),([w41,w44,w65,w74,w94,w97,w106],[8,2,3,10,1,19,4,11,6,24,7,29,82,76,5,13,45,211,0]),([w41,w50,w65,w74,w94,w97,w106],[3,8,2,1,7,4,6,24,11,22,38,17,10,13,204]),([w16,w41,w65,w74,w94,w97,w106],[2,3,10,1,49,7,4,11,6,24,48,22,38,17,13]),([w27,w65,w70,w94,w97,w106,w114],[2,3,7,22,1,9,8,34,29,4,42,18,120,60,107,99,10,84,20,54,5,284,0]),([w2,w15,w27,w65,w94,w97,w106],[2,1,3,6,22,29,7,8,20,10,106,9,5,4,42,161,45,0]),([w21,w49,w65,w74,w97,w106,w112],[8,1,6,3,2,4,12,11,9,16,13,48,14,43,10,7,5,315]),([w21,w36,w49,w65,w74,w97,w106],[7,1,8,3,2,4,12,11,6,9,30,13,5,17]),([w49,w59,w65,w94,w97,w106,w114],[7,3,2,9,24,18,8,19,1,34,54,5,284,344,343,253,0]),([w21,w49,w65,w89,w97,w106,w114],[1,7,9,2,4,21,18,3,11,12,30,13,83,6,17,48,24,52,34,104,5,348,0]),([w21,w49,w65,w74,w80,w97,w106],[7,8,1,3,2,4,11,9,32,30,13,12,31,6,17,28,35,10,309]),([w42,w49,w65,w94,w97,w106,w114],[6,2,1,9,4,3,8,18,19,106,61,13,57,84,20,54,5,284,260]),([w21,w49,w65,w74,w97,w106,w109],[21,1,14,6,9,2,4,16,11,12,13,7,10,347,206,0]),([w21,w30,w49,w65,w97,w106,w114],[1,16,12,18,6,3,21,4,2,13,11,83,7,34,8,14,61,52,104,5,333,0]),([w34,w65,w74,w94,w97,w106],[4,8,2,3,1,7,15,35,129,12,11,19,27,33,6,25,204,203,403,0]),([w21,w47,w65,w74,w97,w106,w113],[8,1,3,2,4,12,6,43,7,108,13,20,143,30,81,10,49,31,5,0]),([w16,w21,w49,w65,w74,w97,w106],[7,3,1,10,2,4,12,11,6,28,21,30,13,17]),([w32,w62,w65,w74,w94,w97,w106],[9,2,1,3,8,7,22,5,42,20,204,0]),([w21,w49,w65,w74,w82,w97,w106],[7,1,28,2,4,59,12,3,10,55,13,9,145,6,35,8,423]),([w21,w49,w65,w70,w97,w106,w114],[7,1,2,4,9,18,8,30,13,169,44,91,20,29,17,34,31,72,69,88,52,99,10,95,54,5,0]),([w49,w65,w66,w74,w97,w106],[3,7,20,73,1,2,4,6,36,12,16,14,83,9,11,244,461,439,0]),([w21,w33,w65,w74,w97,w106],[96,3,192,7,1,6,16,12,56,11,9,14,36,23,140,13,225,347,465]),([w2,w15,w21,w49,w65,w97,w106],[7,3,1,2,4,12,11,6,10,5,30,13,17,0]),([w65,w87,w94,w97,w106,w114],[4,2,3,8,7,1,19,18,17,5,293,303,495,260,0]),([w13,w49,w65,w94,w97,w106,w114],[7,2,1,9,72,3,8,18,19,4,106,10,120,38,17,34,164,84,20,54,5,284,260]),([w17,w49,w65,w94,w97,w106],[32,47,46,6,15,8,1,19,25,23,27,33,253,204,509,263,0]),([w49,w64,w74,w94,w96,w106],[15,21,16,14,5,1,9,10,11,468,204,205,523])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w65,w74,w79,w94,w97,w106,w108],[29,22,2,3,86,9,6,26,7,8,106,1,50,82,121,42,43,205,278,0]),([w51,w52,w65,w74,w94,w97,w106],[22,29,2,86,3,7,9,6,26,8,42,82,106,1,121,205]),([w27,w65,w90,w94,w97,w106],[3,1,27,2,9,22,29,26,25,11,131,4,23,33,285,205,286,0]),([w53,w65,w74,w94,w97,w106],[1,3,25,29,22,26,11,6,9,2,36,4,23,281,205,293,294,0]),([w49,w65,w90,w94,w97,w106],[3,27,112,25,4,1,2,26,15,72,33,131,23,9,11,285,284,252,260,286]),([w0,w65,w74,w92,w101,w106],[8,159,4,21,5,15,137,189,7,10,34,44,357,383,324]),([w65,w88,w94,w97,w106,w113],[4,2,8,49,3,1,24,11,112,51,7,6,27,25,5,293,253,398,0]),([w49,w65,w88,w92,w97,w106],[4,2,1,5,8,11,7,24,15,80,9,44,293,285,324,399]),([w21,w49,w64,w74,w97,w106,w114],[7,1,2,3,9,10,4,12,11,6,30,13,17,18,8,5,468,439,470,0]),([w7,w21,w49,w65,w74,w106,w114],[7,3,1,2,4,12,11,6,17,30,13,9,18,10,54,58,247,473,466,0]),([w48,w65,w74,w92,w97,w106],[15,80,33,98,5,6,2,12,1,4,9,11,44,463,324,281,328]),([w33,w64,w65,w74,w94,w97,w106],[7,31,3,2,1,9,35,10,6,205,518,204,464,0]),([w22,w49,w64,w74,w97,w106,w114],[7,1,2,3,9,10,4,12,11,6,30,13,17,18,8,5,468,439,522,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w2,w15,w41,w65,w74,w94,w97],[2,3,1,6,4,7,24,10,8,53,5,9,37,22,38,17,45,13,166,0]),([w43,w49,w65,w74,w94,w97],[3,27,5,25,36,4,2,1,12,6,11,14,23,33,21,16,13,56,219,260,220]),([w0,w59,w65,w74,w94,w97,w106],[8,3,2,6,24,7,5,1,19,17,43,4,62,335,307,260,0]),([w0,w21,w65,w74,w89,w97,w106],[3,1,2,4,21,11,24,7,5,30,48,17,43,13,6,8,35,0]),([w21,w49,w65,w74,w85,w97,w106],[7,8,1,2,4,59,12,55,5,3,13,31,6,49,9,34,10,271,348]),([w3,w21,w49,w65,w74,w97,w106],[6,9,1,3,21,11,2,12,4,7,10,30,13,17]),([w31,w49,w50,w65,w94,w97],[4,1,3,8,5,6,12,11,16,23,19,26,18,372,296,371,370,211,0]),([w21,w49,w50,w65,w74,w97],[41,27,3,36,7,2,1,4,12,6,14,16,11,23,33,13,21,56,219,374,0]),([w21,w30,w47,w65,w74,w97,w106],[1,3,2,12,4,31,5,6,7,30,108,13,71,37,8,81,10,61,0]),([w49,w65,w94,w97,w105,w106],[27,3,112,4,2,5,25,15,55,21,9,16,33,392,252,260,0]),([w21,w49,w65,w88,w97,w106],[27,3,41,131,7,2,1,4,12,21,14,16,11,23,24,33,9,13,285,333,399,0]),([w21,w49,w65,w74,w88,w97,w106],[7,1,5,3,10,2,11,4,24,30,13,12,6,17,8,333,0]),([w49,w65,0xeaeaeaeac0c0c0c0,w74,w94,w97,w106],[7,12,8,3,5,2,10,59,55,24,6,31,109,67,19,1,202]),([w47,w49,w54,w65,w94,w97,w114],[3,2,87,7,10,34,8,12,6,53,75,28,61,38,17,31,4,194,19,67,62,1,20,54,256,293]),([w15,w21,w47,w49,w65,w74,w97],[3,2,4,59,12,1,10,7,5,8,49,34,13,6,134,75,31,17,373]),([w21,w49,w65,w74,w75,w97,w106],[7,1,10,3,5,2,11,4,12,6,30,13,17,8]),([0x0c0c0c0caeaeaeae,w49,w65,w74,w94,w97,w106],[6,4,8,2,3,5,1,15,21,16,26,7,14,35,52,20,18,37,202]),([w0,w21,w49,w65,w74,w97,w114],[3,10,6,16,4,34,5,1,2,12,14,7,18,13,91,73,35,62,8,58,367,0]),([w21,w48,w65,w74,w97,w106],[27,3,41,7,36,2,1,4,6,12,14,16,11,23,33,13,9,56,281,333,463]),([w2,w15,w21,w49,w65,w74,w97],[6,3,1,2,4,12,11,7,8,9,30,13,17,0]),([w15,w20,w49,w65,w94,w97],[3,25,41,27,4,6,1,2,12,14,28,11,39,21,33,23,18,16,13,56,447,260,256,480]),([w13,w15,w49,w65,w74,w94,w97],[7,3,2,1,10,57,26,8,19,5,4,70,49,18,37,110,38,17,126,20,211]),([w17,w49,w65,w74,w94,w97],[32,47,46,6,45,15,112,1,5,40,16,14,25,23,253,401,205,509,0]),([w48,w64,w74,w94,w97,w106],[12,5,6,8,10,1,3,2,9,204,401,512,205,0]),([w33,w65,w74,w94,w96,w106],[12,1,11,31,14,6,4,9,16,15,10,517,253,259])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w41,w65,w74,w85,w94,w97,w106],[8,3,2,7,4,5,1,32,19,22,6,38,17,76,13,9,20,34,108,196,81,191,10,37,208,265]),([w52,w65,w74,w94,w97,w106,w108],[22,29,8,2,86,3,9,6,82,20,26,1,121,42,7,43,201,0]),([w27,w65,w88,w94,w97,w106],[3,1,27,2,5,9,22,12,25,11,131,4,23,26,33,285,205,303,304]),([w65,w74,w86,w94,w97,w106],[31,12,15,7,2,3,1,5,11,6,50,26,61,203,334,303,268,202,0]),([w0,w65,w89,w94,w97,w114],[4,5,11,7,3,15,34,1,19,61,87,293,339,214,268,0]),([w42,w47,w65,w74,w94,w97,w106],[8,3,2,1,6,5,7,4,50,26,22,38,82,81,10,13,20,61,37,0]),([w47,w65,w74,w94,w97,w109],[4,31,2,3,6,5,1,25,15,12,59,34,63,96,16,14,203,214,268,366,0]),([w30,w65,w88,w94,w97,w106],[4,2,5,6,14,24,11,7,1,96,112,15,8,25,3,293,202,303,376,0]),([w14,w49,w65,w74,w92,w106],[12,133,10,28,1,4,44,8,5,123,328,386,326]),([w49,w58,w65,w88,w94,w97,w106],[7,3,18,2,5,1,24,8,31,19,205,400,399,202,293]),([w49,w54,w65,w88,w94,w97,w106],[7,3,5,2,10,1,24,12,8,31,38,17,4,19,67,20,53,293,399,202,348]),([w47,w63,w65,w74,w94,w97,w106],[8,2,3,1,6,43,5,19,7,4,82,81,10,22,38,13,20,93,0]),([w21,w47,w49,w65,w74,w97,w114],[1,59,4,34,7,10,5,2,12,3,13,73,6,75,28,61,17,62,8,58,347,0]),([w49,w65,w66,w74,w97,w106,w114],[4,7,3,2,1,12,6,11,30,17,13,18,9,10,20,73,244,439,461,0]),([w21,w33,w65,w74,w97,w106,w114],[1,7,2,4,3,12,11,6,30,13,9,17,18,10,31,35,225,315,465,466,0]),([w15,w21,w49,w65,w97,w106,w114],[7,3,2,4,1,12,11,6,8,18,30,13,20,17,31,52,54,45,316]),([w48,w64,w65,w74,w94,w97,w106],[7,8,3,5,2,1,10,9,31,205,512,204,462,0]),([w48,w65,w74,w93,w97,w106],[3,8,25,5,2,36,4,6,1,15,11,14,23,12,33,16,9,281,514,463]),([w7,w48,w65,w74,w94,w106],[12,14,16,58,1,40,54,15,6,68,25,401,204,515,205,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w27,w41,w70,w74,w94,w97,w106],[2,3,4,22,66,1,32,8,47,46,7,24,13,60,9,10,20,18,5]),([w37,w65,w74,w84,w94,w97,w106],[4,3,1,5,2,24,10,7,38,13,50,19,116,6,77,53,202,0]),([w41,w65,w74,0xf8f8f8f800000000,w94,w97,w106],[8,3,2,7,4,5,1,32,47,19,46,22,6,38,17,76,13,9,20,34,10,208,202]),([0x7070707000000000,w41,w65,w74,w94,w97,w106],[2,3,4,8,10,7,1,32,47,46,19,5,9,22,38,17,13,20,208,211]),([w41,w65,w74,w94,w97,w110],[2,3,5,1,40,24,51,11,110,19,82,36,218,204,0]),([w37,w41,w65,w74,w94,w97,w110],[11,1,24,5,3,10,4,2,6,34,29,19,50,82,13,70,79,211,0]),([w41,w43,w65,w74,w94,w97],[3,27,5,25,36,2,1,4,6,23,24,11,33,22,13,219,211,204,220]),([w37,w41,w43,w65,w74,w94,w97],[11,1,3,24,4,2,6,5,10,7,8,29,19,50,82,13,214,0]),([w41,w65,w70,w74,w94,w97,w111],[2,3,8,4,10,19,1,76,32,188,193,7,13,9,53,75,20,37,5,211,0]),([w41,w65,w72,w74,w94,w97,w106],[2,3,10,5,6,4,1,8,47,32,46,29,7,82,24,13,19,20,208,0]),([w38,w41,w65,w70,w74,w94,w97],[2,3,4,5,10,8,7,1,32,19,76,34,37,22,38,17,13,9,53,75,20,202]),([w65,w74,w83,w94,w97,w106],[3,27,25,129,24,51,1,6,2,5,46,19,32,11,33,23,142,47,208,204,236]),([w41,w65,w74,w83,w94,w97,w106],[8,2,3,5,10,19,1,4,47,32,46,66,7,13,20,237,236,0]),([w65,w70,w74,w83,w94,w97,w106],[4,2,3,7,1,32,47,8,46,19,5,13,43,20,18,76,204]),([w9,w65,w70,w74,w94,w97,w106],[3,2,4,8,5,7,1,32,47,19,46,22,38,17,76,13,9,20,18,208,211]),([w15,w41,w65,w70,w74,w94,w97],[2,3,7,4,1,10,5,8,19,76,85,18,37,22,38,17,57,13,45,53,75,20,211]),([w41,w65,w70,w74,w94,w97,w114],[3,2,7,4,34,5,10,1,22,18,38,17,57,87,13,62,9,53,75,84,8,73,58,214,0]),([w49,w65,w74,w94,w97,w110],[111,16,14,40,1,128,12,5,13,11,36,218,214,259,256]),([w41,w65,w74,w94,w97,w109],[96,14,63,16,5,10,24,51,19,1,11,215,204,203,268]),([w41,w50,w65,w74,w94,w97],[3,27,5,25,36,2,1,4,6,23,24,11,33,22,13,219,211,204,269]),([w41,w65,w73,w74,w94,w97,w106],[2,3,10,5,6,4,1,8,32,7,82,24,13,30,94,101,20,53,203,253]),([w49,w65,w74,w83,w94,w97,w106],[4,8,2,3,5,10,19,1,47,7,32,46,148,66,30,94,65,101,13,20,202,271]),([w27,w65,w70,w79,w94,w97,w106],[2,46,26,22,1,5,9,8,50,66,109,6,138,60,107,3,10,20,54,37,279]),([w27,0xb0b0b0b000000000,w65,w74,w94,w97,w106],[2,3,1,8,22,66,6,47,7,46,4,42,10,60,20,18,5,278,279]),([0x00000000b0b0b0b0,w27,w65,w74,w94,w97,w106],[11,1,3,29,22,2,6,9,5,7,8,10,32,77,26,45,279]),([w27,w51,w65,w70,w94,w97,w106],[2,1,3,9,5,8,26,22,6,66,50,24,77,60,20,18,107,46,10,37,201]),([w27,w65,0xf0f0f0f040404040,w74,w94,w97,w106],[2,1,5,46,6,22,8,66,47,32,7,50,77,3,26,60,9,10,20,18,278,201]),([w27,w52,w65,w90,w94,w97,w106],[2,3,1,8,9,22,29,11,7,86,4,42,26,43,18,20,279,0]),([w25,w27,w65,w94,w97,w106],[27,3,41,1,6,11,9,23,29,22,2,33,39,4,42,287,279,205,288]),([w25,w27,w65,w74,w94,w97,w106],[11,1,3,5,6,29,22,7,2,8,4,42,205]),([w65,w74,w78,w94,w97,w106],[3,27,41,25,1,29,6,22,9,2,32,26,11,33,23,39,47,278,205,291]),([w27,w65,w74,w78,w94,w97,w106],[8,2,3,1,9,5,26,22,66,47,32,7,20,291,278]),([w65,w70,w74,w78,w94,w97,w106],[22,2,3,32,1,47,8,6,7,46,60,9,20,18,5,205]),([w8,w65,w70,w74,w94,w97,w106],[2,3,1,22,8,32,6,47,7,46,4,42,60,43,20,18,5,278,279]),([w2,w27,w65,w70,w94,w97,w106],[2,3,1,6,22,29,9,7,8,20,18,4,42,120,107,99,45,37,5,279]),([w27,0x44444444f4f4f4f4,w65,w74,w94,w97,w106],[9,26,11,86,1,5,29,22,2,7,3,6,4,50,42,8,45,279]),([w25,w49,w65,w94,w97,w106],[27,3,28,6,11,23,12,1,16,51,9,39,21,33,14,56,287,256,288]),([w27,w31,w65,w94,w97,w106],[3,27,41,1,6,2,9,23,29,22,11,33,39,4,42,287,279,305,205]),([w27,w31,w65,w74,w94,w97,w106],[11,1,3,5,6,29,22,7,2,4,42,8,205]),([w27,w65,w71,w74,w94,w97,w106],[2,1,3,5,6,66,31,15,4,7,50,77,26,60,8,94,30,10,71,18,37,278,267]),([w49,w65,w74,w78,w94,w97,w106],[32,8,15,2,3,5,1,9,47,7,26,48,31,30,94,65,101,49,35,20,309,201]),([w35,w65,w74,w94,w97,w106],[28,12,2,3,1,15,31,7,40,11,145,6,25,151,205,203,320,0]),([w45,w59,w65,w74,w94,w97,w106],[3,5,2,10,6,24,1,31,8,205,321,300]),([w21,w45,w65,w74,w89,w97,w106],[1,5,3,10,2,4,11,24,7,30,13,66,21,17,8,0]),([w62,w65,w74,w89,w94,w97,w106],[26,2,3,1,48,6,7,22,5,4,42,52,8,125,77,35,37,256,0]),([w2,w49,w59,w65,w94,w97,w106],[7,3,2,8,5,19,1,9,24,18,62,279,346,345,260]),([w2,w21,w49,w65,w89,w97,w106],[1,3,7,4,2,11,24,28,5,21,48,8,18,30,13,12,6,17]),([w49,w65,w74,0xfafafafa32323232,w94,w97,w106],[32,7,21,3,28,2,1,11,5,24,19,12,48,6,38,17,67,57,34,201]),([0x04040404cccccccc,w49,w65,w74,w94,w97,w106],[7,8,2,3,1,5,19,26,32,6,4,29,38,17,49,67,20,34,37,201,316,262]),([w30,w56,w65,w74,w94,w97,w106],[3,1,2,5,6,29,7,50,10,31,8,38,4,77,122,71,53,0]),([w10,w42,w65,w74,w94,w97,w106],[2,3,10,1,6,8,5,50,7,4,48,82,81,35,22,38,13,20,53,0]),([w10,w65,w74,w94,w97,w109],[15,16,14,12,6,7,28,1,59,63,31,55,50,96,25,261,203,214,359,0]),([w10,w21,w30,w65,w74,w97,w106],[3,10,1,2,4,12,6,7,31,108,21,81,35,30,13,71,37,8,5,0]),([w2,w42,w49,w65,w94,w97,w106],[6,2,1,3,8,5,19,26,9,4,20,18,106,13,37,279]),([w21,w49,w65,w74,w97,w109],[3,41,127,36,6,2,4,34,14,16,1,12,118,13,11,215,369,347,0]),([w28,w30,w65,w74,w94,w97,w106],[2,1,3,26,6,29,7,50,31,5,4,77,8,38,122,71,61,37,0]),([w2,w21,w30,w49,w65,w97,w106],[1,3,6,9,21,5,4,16,12,2,83,31,18,13,37,7,45,14,35,375]),([w28,w49,w65,w74,w94,w97,w114],[7,3,2,10,111,5,34,1,26,6,4,70,61,38,17,35,88,153,160,8,73,58,256,214]),([w15,w28,w49,w65,w74,w94,w97],[7,2,3,1,10,111,26,8,19,5,49,34,37,6,4,70,38,17,153,20,211]),([w49,w58,w65,w74,w94,w97,w106],[7,8,3,5,2,10,1,24,31,19,205,400,254,202,255]),([w31,w49,w65,w94,w97,w114],[6,12,11,1,5,14,51,34,16,112,25,28,26,41,8,39,357,256,214,205,371,0]),([w21,w31,w49,w65,w97,w106],[27,3,41,6,23,1,11,12,56,16,9,21,33,14,28,39,13,287,402,0]),([w21,w31,w49,w65,w74,w97,w106],[7,1,3,5,11,12,4,2,6,30,13,8,10,17,134,373,0]),([w21,w49,w65,w73,w74,w97,w106],[1,14,10,6,5,2,4,16,8,12,32,13,20,37,7,48,21,271]),([w21,w49,w62,w74,w97,w106],[27,56,12,1,41,14,6,9,2,21,28,16,11,26,13,414,333,413,282,0]),([w49,w62,w65,w74,w94,w97,w114],[6,2,3,10,15,34,5,1,26,7,30,65,35,53,8,73,58,261,214,0]),([w15,w49,w62,w65,w74,w94,w97],[2,3,6,1,5,8,26,10,35,34,37,7,22,48,30,65,4,53,147,52,105,20,211,256,0]),([0x0c0c0c0c8c8c8c8c,w49,w65,w74,w94,w97,w106],[6,8,2,3,1,5,19,26,4,7,15,66,30,65,35,13,20,18,37,202,316,262]),([w21,w49,w65,w71,w74,w97,w106],[1,6,5,3,2,4,12,16,21,13,83,37,7,31,14,35,8,10,18,309,367]),([w21,w46,w49,w65,w74,w97,w106],[7,1,3,5,10,11,2,12,4,6,30,13,8,17]),([w2,w24,w49,w65,w94,w97],[3,25,27,41,12,6,1,51,11,16,14,21,33,28,39,23,18,56,447,256,260,448]),([w21,w65,w74,w87,w97,w106],[3,27,41,142,7,11,1,12,56,6,16,14,19,33,23,13,208,458,0]),([w21,w65,w70,w74,w87,w97,w106],[1,46,2,4,47,32,8,5,7,13,20,52,43,31,18,49,3,309,0]),([w11,w21,w65,w74,w97,w106],[3,27,41,7,6,1,2,4,12,14,9,16,21,28,11,13,278,460,0]),([w11,w21,w65,w70,w74,w97,w106],[3,7,2,4,1,8,5,47,32,46,30,29,31,17,49,13,20,52,9,18,271,0]),([w2,w21,w49,w65,w70,w97,w106],[7,1,2,4,3,9,8,5,20,31,52,18,30,13,169,37,29,17,49,72,85,99,45,316,0]),([w15,w21,w49,w65,w70,w74,w97],[7,3,2,4,1,10,5,8,37,49,85,18,30,13,168,20,29,31,17,57,52,45,75,316,0]),([w21,w49,w65,w70,w74,w97,w114],[7,1,2,4,10,18,5,30,13,168,91,44,73,29,34,17,35,57,88,69,62,9,75,95,8,58,0]),([w2,w21,w49,w65,w74,w97,w114],[6,1,2,4,3,12,11,7,5,18,30,13,73,17,35,62,45,58,316]),([w57,w65,w74,w94,w97,w106],[2,23,33,142,5,3,6,1,11,24,51,19,22,38,237,203,494,0]),([w2,w65,w87,w94,w97,w106],[4,11,8,5,1,14,12,2,6,51,25,19,27,26,41,18,296,256,495,496,0]),([w13,w65,w74,w87,w94,w97,w106],[8,7,2,3,1,5,19,26,32,4,135,20,18,38,17,49,37,202,201,271,457,0]),([w57,w65,w70,w74,w94,w97,w106],[3,2,7,4,1,8,5,47,19,46,22,38,17,76,13,85,43,20,18,208,202,0]),([w11,w65,w74,w87,w94,w97,w106],[4,8,2,3,5,15,21,16,14,28,1,7,52,85,20,18,37]),([w55,w65,w74,w94,w97,w106],[3,25,27,41,1,6,2,9,29,22,23,26,11,33,39,4,278,497,202,0]),([w11,w65,w74,w94,w97,w114],[6,12,3,11,5,1,4,34,28,26,8,39,500,499,214,256,0]),([w11,w15,w65,w74,w94,w97],[6,12,8,11,3,4,16,1,25,19,5,15,27,28,14,26,18,41,263,211,499,501,0]),([w55,w65,w70,w74,w94,w97,w106],[2,3,1,7,22,29,6,47,8,46,4,42,9,20,18,5,278,201,0]),([w11,w13,w65,w74,w94,w97,w106],[7,8,3,5,2,1,19,26,32,38,17,49,4,135,20,18,37,202,201,309,459,0]),([w9,w13,w65,w74,w94,w97,w106],[8,3,5,2,1,19,26,7,17,76,4,32,18,502,201,278,0]),([w8,w13,w65,w74,w94,w97,w106],[8,2,3,1,5,26,19,6,50,22,32,18,503,202,208,0]),([w13,w49,w65,w74,w94,w97,w114],[7,3,2,10,57,18,5,1,26,70,110,38,17,35,126,8,73,58,256,214]),([w2,w13,w49,w65,w94,w97,w106],[7,2,1,3,8,5,19,26,9,72,20,18,4,106,120,38,17,49,164,37,279]),([0x444444444c4c4c4c,w65,w74,w94,w97,w106],[3,27,25,5,1,2,6,29,22,9,11,36,23,26,33,4,281,510,202]),([w26,w64,w74,w94,w97,w106],[29,5,8,6,22,3,1,11,25,40,9,2,4,27,317,204,521,0]),([w26,w64,w65,w74,w94,w97,w106],[8,2,3,1,9,5,10,7,6,22,521,204,225,0]),([w7,w49,w64,w74,w94,w106],[12,14,16,104,36,1,15,23,68,58,25,40,401,204,524,205,0]),([w7,w49,w64,w65,w74,w94,w106],[3,7,1,54,2,58,10,9,181,205,524,204,471,0]),([0x00ffffff00f0f0f0,w49,w65,w74,w97,w106],[6,12,11,1,156,9,98,80,16,4,15,44,10,357,244,317,472])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w41,w64,w74,w94,w97,w106],[3,25,27,1,2,6,51,23,5,24,33,36,22,11,204,244,245,205]),([w7,w41,w65,w74,w94,w106],[3,187,56,25,2,1,36,6,24,22,58,13,11,247,204,210]),([w27,w65,w74,w77,w94,w97,w106],[8,2,3,1,9,7,22,66,47,4,6,42,5,20,10,278,0]),([0x00000000f4f4f4f4,w27,w65,w74,w94,w97,w106],[9,11,1,3,6,29,22,7,2,8,10,4,42,5,45,201]),([w27,w64,w74,w94,w97,w106],[1,29,5,11,22,7,3,8,40,6,9,2,25,36,4,23,27,33,205,295,244,204]),([w49,w60,w65,w74,w94,w97,w112],[6,8,16,14,1,5,9,4,15,10,2,43,48,3,7,111,53,26,20]),([w49,0xcccccccc80808080,w65,w74,w94,w97,w106],[6,8,2,3,10,1,5,9,4,48,13,20,53,205,202,316,262]),([w10,w63,w65,w74,w94,w97,w106],[2,3,43,1,6,8,5,9,7,4,48,82,81,35,22,38,13,20,93,0]),([w49,w61,w65,w74,w94,w97,w109],[6,21,16,14,1,34,15,2,5,35,10,83,204,201,367,368,0]),([w49,w60,w65,w74,w94,w97,w109],[6,21,16,14,1,9,4,15,2,7,35,57,10,83,214,201,367,368]),([w49,w61,w65,w74,w94,w97,w106],[6,8,2,3,5,1,9,15,48,30,65,35,10,20,204,201,316,262,0]),([w49,w65,0xdcdcdcdc50505050,w74,w94,w97,w106],[4,6,21,16,14,1,5,9,15,2,7,35,97,10,83,37,201]),([w30,w49,w60,w65,w94,w97,w114],[16,14,15,6,18,4,5,2,3,1,7,34,8,61,31,57,84,26,52,83,104,260]),([w0,w15,w21,w49,w65,w74,w97],[3,16,4,8,6,1,10,5,2,21,14,28,7,37,35,85,34,13,20,110,52,0]),([w49,0xc4c4c4c4c0c0c0c0,w65,w74,w94,w97,w106],[7,8,3,5,2,1,10,9,12,31,38,17,67,20,204,201,316,262]),([w49,w54,w60,w94,w97,w114],[6,2,3,4,87,15,8,25,10,14,1,23,21,33,16,52,62,253,449,261,244]),([w21,w49,w64,w74,w97,w106],[27,41,23,56,12,1,14,10,6,2,9,16,11,21,13,468,467,0]),([w7,w21,w49,w65,w74,w106],[3,54,58,23,6,2,1,56,10,12,11,9,14,16,104,13,247,364]),([0x888888888c8c8c8c,w65,w74,w94,w97,w106],[27,3,25,5,1,6,2,40,24,51,50,11,9,517,203,516]),([w23,w33,w74,w94,w97,w106],[12,1,6,11,14,60,15,4,10,9,16,23,183,36,225,253,259,519]),([w40,w64,w74,w94,w97,w106],[8,2,3,4,1,6,25,24,5,36,23,9,33,22,11,204,520,205,0]),([w22,w49,w64,w74,w97,w106],[27,41,23,56,12,1,14,10,6,2,9,16,11,21,13,468,439,0]),([w40,w64,w65,w74,w94,w97,w106],[8,3,2,5,1,10,9,7,6,17,4,520,205,281,0]),([w49,w64,w74,w93,w97,w106],[15,21,16,14,5,1,68,10,468,204,205,439]),([w7,w49,w65,w74,w93,w106],[3,54,25,58,40,56,2,1,6,12,68,23,14,104,11,15,16,247,472])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w49,w65,w74,w92,w100,w106],[12,133,8,1,5,4,15,44,34,328,388,326,0]),([0x00005050f0f0f0f0,w49,w65,w94,w97,w106],[27,1,14,28,11,6,12,16,51,7,9,21,5,393,256]),([w18,w49,w65,w74,w94,w102,w106],[103,8,2,12,3,10,21,16,14,28,5,1,6,67,20,53]),([w49,w65,w94,w102,w106,w114],[3,103,27,2,7,92,6,5,432,293,261]),([w2,w49,w65,w94,w102,w106],[3,25,6,12,41,92,11,27,9,16,21,103,14,28,39,10,434,256,433,435])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w37,w65,w74,w94,w99,w106],[3,5,6,11,114,51,40,139,128,2,221,204,222,223,0]),([w65,w74,w94,w99,w106,w111],[3,27,4,2,19,114,6,10,17,13,11,5,228,204,222,227,0]),([w41,w65,w70,w74,w94,w99,w106],[2,4,3,17,1,8,5,32,47,19,46,102,100,7,13,9,10,20,18,202,0]),([w15,w41,w65,w74,w94,w99,w106],[2,4,24,17,3,1,11,8,10,9,5,102,19,100,7,13,45,211,0]),([w49,w65,w92,w104,w106,w114],[4,80,44,9,6,12,78,162,15,132,89,18,5,432,293,385,387,488,489]),([w2,w49,w65,w92,w104,w106],[6,12,162,9,4,137,5,78,149,8,10,28,123,132,190,328,434,490]),([w49,w65,w74,w92,w103,w106],[32,11,6,80,1,12,137,5,8,21,15,28,18,10,492,387,326,488,385]),([w49,w65,w74,w76,w92,w106],[58,11,24,15,6,1,44,7,9,529,385,203,387])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BL [])) (BL stop_G6x8)) (BL stop_G6x9))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok)))) levelEmpty) (LL stop_B stop_W stop_I5 stop_G6x8_ok)) (LL stop_B stop_W stop_I5 stop_G6x9_ok))
noncomputable def stop_G7x0 : List StP := [([w38,w41,w65,w74,w94,w97,w106],[3,27,4,25,2,1,10,23,24,33,6,11,5,22,19,13,36,204,234,233,209,210,202,0]),([w15,w41,w65,w74,w94,w97,w106],[25,6,3,2,1,4,24,11,8,10,19,5,22,17,13,45,251,204,211,238,205,241,0]),([w38,w49,w65,w74,w94,w97,w106],[1,11,8,32,14,9,15,25,10,6,21,23,33,36,253,234,202,233,255,254]),([w41,w65,w74,w94,w97,w106,w113],[3,27,49,2,63,40,4,1,19,24,11,9,7,13,231,203,202,253,0]),([w15,w27,w65,w74,w94,w97,w106],[1,29,25,11,6,3,22,8,40,36,9,2,5,4,23,33,45,205,250,290,289,235,297,0]),([w36,w49,w65,w74,w94,w97,w106],[7,4,9,3,2,1,51,5,25,261,263,205,202,319,0]),([w45,w49,w65,w74,w92,w97,w106],[5,1,11,4,8,6,2,7,15,21,48,12,9,78,44,317,280,324,332,255,0]),([w49,w65,w74,w94,w97,w106,w107],[6,12,11,3,1,8,15,25,9,27,357,259,202,356,0]),([w49,w65,w74,w80,w94,w97,w106],[12,21,16,14,1,15,7,27,6,25,28,35,19,10,253,204,263,202,358,0]),([w10,w65,w74,w94,w97,w106,w113],[4,2,43,8,6,12,59,3,28,1,9,7,203,361,202,260,256,0]),([w10,w49,w65,w74,w92,w97,w106],[12,59,1,10,28,6,21,7,8,31,105,78,44,98,357,277,324,255,254]),([w49,w65,w74,w92,w101,w106],[8,5,2,4,133,10,17,12,1,9,15,7,44,226,326,357,0]),([w21,w49,w65,w74,w97,w106,w113],[27,3,165,1,2,4,36,6,11,12,9,13,43,7,5,231,347,394,352,0]),([w49,w65,w74,w82,w94,w97,w106],[4,9,2,14,10,12,28,59,1,15,7,68,6,35,55,204,203,422,252,206,0]),([w32,w49,w54,w65,w74,w94,w97,w106],[2,3,12,8,1,7,10,11,28,24,6,5,31,38,17,35,4,19,109,67,203,204,395,256,318,0]),([w21,w32,w49,w65,w74,w97,w106],[27,3,165,1,11,32,9,7,36,2,13,6,4,5,12,35,234,347,395,299,0]),([w24,w49,w65,w74,w94,w97,w106],[3,25,4,2,8,14,10,12,23,9,5,21,16,13,56,33,261,250,260,446,0]),([w15,w21,w49,w65,w74,w97,w106],[3,7,6,1,27,2,4,12,10,11,16,21,14,9,5,13,45,250,276,333,347,445,272,0]),([w49,w65,w70,w74,w92,w97,w106],[32,6,1,47,8,80,5,15,89,16,28,12,9,10,11,18,44,39,263,239,203,274,324,310,401,0]),([w33,w65,w74,w94,w97,w106],[4,9,35,7,31,14,10,16,1,6,203,423,261,253,0]),([w2,w49,w65,w74,w92,w97,w106],[6,12,11,1,9,5,4,16,8,10,28,105,45,44,39,357,248,474,296,324,255,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w49,w60,w65,w74,w94,w97,w106,w113],[21,16,14,1,9,6,4,15,2,28,8,3,49,7,12,10,97,20,158,5,202,201,264,408,282]),([0x00000000fffff0f0,w49,w65,w74,w94,w97,w106],[33,25,4,2,3,89,12,1,6,14,5,11,10,16,28,13,249,259,202,201,272,252]),([w48,w65,w74,w94,w97,w106,w114],[4,7,2,3,15,1,10,9,18,8,5,261,205,315,401,204,423,253,281,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w41,w65,w74,w94,w97,w106,w111],[2,33,3,4,63,1,10,11,29,19,43,7,24,13,5,232,204,0]),([w41,w65,w74,w94,w97,w106,w114],[2,25,3,4,6,1,10,24,11,22,17,13,18,8,5,246,204,241,202,0]),([w49,w65,w74,w94,w97,w106,w111],[4,2,3,8,19,10,1,12,30,65,7,13,9,232,261,202]),([w32,w41,w65,w74,w94,w97,w106],[3,27,4,25,2,1,35,36,23,24,33,6,11,5,19,13,204,234,201,261,270]),([w15,w41,w49,w65,w74,w94,w97,w106],[2,3,4,1,8,10,19,11,24,9,5,7,13,45,205,211,201,276,261,275,263]),([w27,w65,w74,w94,w97,w106,w114],[25,3,1,29,22,68,40,6,2,36,4,23,11,18,8,5,205,244,203,242,289,293,292,0]),([w49,w65,w74,w94,w97,w106,w112],[4,8,2,3,6,1,9,48,14,10,7,317,259,314,202,206,0]),([w32,w45,w65,w74,w94,w97,w106],[4,8,2,3,1,15,35,9,27,40,5,204,205,203,330,0]),([w49,w65,w89,w94,w97,w106,w114],[14,4,21,9,1,7,2,19,6,18,48,24,34,5,293,204,349,253,348,0]),([w49,w65,w74,w94,w97,w106,w109],[15,21,16,14,12,1,9,7,204,203,261,367,215,0]),([w49,w50,w65,w74,w94,w97,w106],[4,2,8,3,7,1,17,9,19,45,261,203,373,260,375,0]),([w30,w49,w65,w94,w97,w106,w114],[4,14,2,21,9,6,1,19,7,3,18,8,61,5,293,204,380,202,0]),([w49,w65,w69,w74,w94,w97,w106],[80,5,40,4,1,14,2,15,11,6,8,12,9,323,201,260,259]),([w14,w49,w65,w74,w94,w97,w106],[12,11,55,10,28,51,6,3,8,5,92,384,253,201,0]),([w47,w49,w65,w74,w92,w97,w106],[12,59,8,1,5,89,6,10,7,43,105,34,44,39,357,283,324,255,254,0]),([w16,w49,w65,w74,w94,w97,w106],[4,2,3,7,10,28,1,17,261,203,411,252,0]),([w0,w49,w65,w74,w92,w97,w106],[15,89,39,16,12,11,9,7,44,419,324,203,282,317,0]),([w49,w65,w74,w94,w97,w106,0xffffffffc0c0c0c0],[14,21,16,7,12,6,1,10,11,33,32,23,67,24,97,36,5,204,244,202,201,439,256,275,440,254,255]),([w49,w54,w65,w94,w97,w106,w114],[25,3,27,24,68,90,40,14,2,23,21,33,16,4,18,19,36,5,261,244,284,343,451,0]),([w12,w49,w65,w94,w97,w106,w114],[6,3,27,72,68,15,40,2,1,33,12,18,23,21,36,5,253,244,205,343,455]),([w21,w49,w65,w74,w97,w106,w114],[3,7,2,4,9,10,1,12,6,11,16,14,13,18,8,5,244,461,333,347,275,310,0]),([w49,w65,w70,w94,w97,w106,w114],[14,6,32,8,15,9,16,1,19,68,27,25,99,10,5,204,263,506,0]),([w49,w65,w74,w93,w97,w106,w114],[3,25,4,15,2,17,10,18,8,5,261,244,204,461,445,0]),([w2,w15,w49,w65,w94,w97,w106],[7,4,3,2,12,8,19,1,10,5,16,14,261,263,528,204,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w27,w65,w74,w94,w97,w106,w108],[27,9,3,2,1,29,22,11,26,63,32,7,282,203,205,0]),([w27,w52,w65,w74,w94,w97,w106],[27,3,2,9,22,29,1,11,26,25,86,6,4,283,203,205,0]),([w49,w65,w74,w94,w97,w106,w108],[3,27,2,9,15,32,14,26,7,261,282,203]),([w49,w52,w65,w74,w94,w97,w106],[86,27,11,12,14,26,6,4,15,34,253,283,203,0]),([w47,w65,w74,w94,w97,w106,w113],[12,8,59,55,51,7,6,1,49,129,25,63,3,19,27,5,253,203,404,0]),([w0,w32,w65,w74,w94,w97,w106],[21,15,16,14,1,12,7,27,25,9,5,204,253,203,417,0]),([w49,w65,w74,w94,w97,w106,0xffffffff0c0c0c0c],[6,12,1,11,8,14,4,15,16,23,21,33,10,253,248,259,453]),([w49,w65,w74,0xf3f3f3f300000000,w94,w97,w106],[11,86,32,15,8,6,16,14,26,21,1,9,18,10,240,253,202,201,205]),([w49,w64,w74,w94,w97,w106,w114],[4,7,2,3,15,1,10,9,18,8,5,261,205,439,401,244,204,253,0]),([w49,w64,w65,w74,w94,w97,w106,w114],[7,3,2,1,9,10,18,8,5,261,205,246,439,204,253,0]),([w7,w49,w65,w74,w94,w106,w114],[3,23,56,2,1,9,36,18,54,58,261,205,472,401,473,204,203,253,247,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w0,w27,w65,w74,w94,w97,w106],[3,27,41,1,2,9,29,15,63,21,14,11,33,39,7,30,26,282,202,201,205,253,290,289,307,308,0]),([w0,w65,w74,w89,w94,w97,w106],[4,21,11,5,7,16,3,24,1,15,6,19,26,203,202,338,268,303,256,260,0]),([w3,w49,w65,w74,w94,w97,w106],[12,6,21,11,1,14,51,9,127,253,204,203,353,0]),([w0,w65,w74,w94,w97,w101,w106],[33,4,39,11,15,9,21,16,81,7,10,5,63,3,357,382,202,0]),([w47,w49,w65,w74,w94,w97,w114],[12,59,3,55,5,10,1,26,6,34,28,7,61,8,39,357,214,406,205,201,0]),([w15,w47,w49,w65,w74,w94,w97],[12,11,1,7,55,5,51,10,8,40,19,49,26,34,6,134,205,263,407,373,211,0]),([w0,w21,w49,w65,w74,w97,w106],[3,27,41,6,1,16,12,21,9,4,14,11,7,10,13,35,282,333,419,264,0]),([w0,w49,w60,w65,w74,w94,w97,w106],[8,2,3,4,6,1,9,15,21,16,14,5,7,28,35,12,26,85,20,37,231,202,201,352,418]),([w0,w49,w65,w74,w94,w97,w114],[14,12,15,5,1,16,34,6,26,7,10,18,35,8,39,317,214,420,367,261,0]),([w23,w49,w74,w94,w97,w106,w114],[4,2,3,25,15,1,10,17,18,52,62,246,261,204,439,470,0]),([w49,w65,w74,w94,w96,w106,w114],[4,2,3,25,15,17,10,1,18,8,5,246,261,204,473,472,0]),([w2,w15,w49,w65,w74,w94,w97],[6,12,11,1,14,51,5,16,25,8,28,26,9,41,253,256,401,205,528,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w27,w47,w65,w74,w94,w97,w106],[3,27,41,1,2,9,25,22,12,59,55,33,39,6,23,26,283,202,201,205,261,290,289,306,0]),([w49,w65,w74,w85,w94,w97,w106],[12,8,11,55,1,5,4,7,6,19,26,9,34,59,253,203,351,206,348,0]),([w30,w47,w65,w74,w94,w97,w106],[12,59,55,31,7,5,6,1,4,8,3,50,26,61,253,203,377,0]),([w49,w65,w88,w94,w97,w106],[4,8,18,1,14,7,5,19,2,23,24,15,11,348,293,204,399,202,285,260,252,0]),([w49,w65,w74,w88,w94,w97,w106],[5,24,1,11,3,7,15,40,6,205,401,348,253,202,285,0]),([w47,w49,w54,w65,w74,w94,w97,w106],[2,3,24,8,59,55,12,5,7,6,10,31,43,4,19,109,67,62,1,204,256,203,405,299,260,0]),([w21,w47,w49,w65,w74,w97,w106],[27,3,55,41,59,7,12,56,9,2,13,6,10,21,43,283,333,405,318,0]),([w49,w65,w74,w75,w94,w97,w106],[4,2,3,7,5,15,1,40,36,205,261,202,415,401,0]),([w0,w12,w49,w65,w74,w94,w97,w106],[2,3,4,8,6,1,5,15,21,16,14,26,7,12,19,52,20,37,205,202,201,352,418,0]),([w1,w15,w49,w65,w74,w94,w97],[3,25,57,2,40,8,14,19,36,5,12,23,26,4,28,9,39,16,126,180,33,261,250,211,487]),([w48,w65,w74,w94,w97,w106],[4,7,8,5,1,14,12,36,2,15,33,6,23,9,315,202,261,511,253,0]),([w15,w49,w65,w94,w97,w106,w114],[7,4,3,8,2,19,12,1,18,16,14,45,261,263,527,204,205,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w27,w41,w74,w94,w97,w106],[9,26,29,1,10,19,24,4,2,3,22,11,203,200,202,204,205,0]),([w41,w65,w74,w84,w94,w97,w106],[3,5,36,2,1,25,24,51,128,11,23,141,22,6,207,202,204,209,210,212,0]),([w37,w41,w65,w74,w94,w97,w106],[5,11,1,3,40,24,51,2,19,63,7,29,224,202,204,0]),([w41,w65,w70,w74,w94,w97,w106],[25,3,2,6,4,1,27,41,32,47,19,46,22,17,24,13,10,11,18,240,204,202,238,241,0]),([w2,w41,w65,w74,w94,w97,w106],[4,2,25,6,3,1,11,5,24,8,10,22,17,13,45,249,204,238,0]),([w49,w65,w74,w84,w94,w97,w106],[1,24,11,5,36,14,15,19,25,23,4,6,141,253,207,202,212,254,255]),([w37,w49,w65,w74,w94,w97,w106],[4,2,3,10,5,1,7,12,19,30,65,13,224,261,202,0]),([w41,w65,w74,w89,w94,w97,w106],[3,5,36,151,2,1,25,24,51,11,23,179,19,6,207,202,201,204,261,209,210,266,0]),([w30,w41,w65,w74,w94,w97,w106],[14,5,96,40,2,63,4,24,3,1,11,7,19,13,213,203,202,204,253,0]),([w41,w49,w65,w70,w74,w94,w97,w106],[2,3,8,5,4,19,1,32,47,46,7,15,148,30,94,65,101,49,35,13,9,10,20,18,202,263,274,201,272,261,0]),([w27,w65,w74,w79,w94,w97,w106],[86,5,11,25,29,9,2,22,4,6,3,130,26,205,277,203,0]),([w27,w51,w65,w74,w94,w97,w106],[1,26,29,11,22,9,2,63,3,7,24,205,280,203,0]),([w27,w65,w70,w74,w94,w97,w106],[3,25,27,41,1,2,6,22,66,46,47,23,26,33,39,4,29,9,11,18,239,205,235,289,290,201,292,0]),([w2,w27,w65,w74,w94,w97,w106],[3,25,1,6,11,41,29,22,68,2,23,26,8,4,45,248,296,205,289,292,235,204,0]),([w49,w65,w74,w79,w94,w97,w106],[86,5,11,10,12,14,4,15,9,6,253,277,203]),([w49,w51,w65,w74,w94,w97,w106],[3,2,5,10,15,24,14,7,9,261,280,203]),([w27,w45,w65,w74,w94,w97,w106],[3,26,1,29,11,8,15,63,9,2,36,7,31,33,205,280,202,300,253,301]),([w10,w27,w65,w74,w94,w97,w106],[3,28,27,2,55,36,25,22,12,59,9,23,33,6,26,277,201,202,261,290,289,302,0]),([w27,w49,w65,w70,w74,w94,w97,w106],[2,3,8,5,1,15,113,47,26,46,7,4,22,48,31,30,94,65,101,49,35,52,9,10,20,18,201,253,202,256,272,273,0]),([w2,w27,w49,w65,w74,w94,w97,w106],[11,1,3,12,15,2,9,26,8,10,7,45,279,204,202,253,310,311]),([w29,w49,w65,w74,w94,w97,w106],[3,26,1,11,21,15,113,2,36,9,33,205,280,202,312,254,255,260,259]),([w45,w65,w74,w89,w94,w97,w106],[5,24,1,11,3,15,40,6,2,8,63,205,256,203,322,253,0]),([w45,w65,w74,w94,w97,w101,w106],[4,81,5,11,33,15,2,14,9,63,23,21,7,12,3,323,205,202,253,0]),([w21,w45,w49,w65,w74,w97,w106],[3,41,36,27,16,6,1,113,14,11,9,13,7,4,21,48,12,280,333,332,313,0]),([w49,w54,w65,w74,w89,w94,w97,w106],[3,5,2,10,1,7,24,11,12,21,48,6,38,17,4,19,147,67,8,203,340,202,277,257]),([w49,w59,w65,w74,w94,w97,w106],[5,40,3,27,2,24,23,1,11,342,203,253,341,259,0]),([w21,w49,w65,w74,w89,w97,w106],[3,41,36,127,1,11,24,7,4,2,118,13,48,6,8,207,347,340,333,0]),([w2,w49,w65,w89,w94,w97,w106],[4,14,2,1,5,9,51,68,48,8,18,6,24,296,204,253,350,0]),([w49,w56,w65,w74,w94,w97,w106],[3,5,36,21,2,1,25,12,11,23,9,33,167,277,202,253,355,254,255,259,0]),([w10,w30,w65,w74,w94,w97,w106],[12,59,55,10,28,7,51,1,6,3,8,31,50,253,203,360,0]),([w10,w49,w54,w65,w74,w94,w97,w106],[2,3,10,24,59,55,28,12,7,8,6,21,31,5,4,9,109,67,1,203,363,207,202,362]),([w10,w21,w49,w65,w74,w97,w106],[3,41,55,27,36,59,12,7,56,2,28,9,33,6,21,13,31,277,333,363,257,0]),([w42,w49,w65,w74,w94,w97,w106],[5,27,40,3,2,1,4,6,11,65,13,32,213,203,354,260,259,258,256,0]),([w49,w65,w74,w94,w97,w109],[4,34,5,6,21,10,1,14,2,15,16,203,367,256,205,215,259,0]),([w49,w50,w65,w74,w94,w97],[5,4,8,7,10,3,2,19,1,17,203,373,261,253,0]),([w21,w30,w49,w65,w74,w97,w106],[3,41,127,1,2,4,36,6,11,12,13,7,8,31,213,347,379,298,0]),([w2,w30,w49,w65,w94,w97,w106],[4,2,14,5,9,1,21,6,31,19,3,18,7,45,26,296,204,381,375,0]),([w28,w49,w65,w74,w94,w97,w106],[3,27,28,2,1,19,25,12,11,9,23,33,39,113,167,283,202,397,256,252,254,255,260,0]),([w31,w49,w65,w94,w97,w106],[8,6,12,1,28,14,56,23,9,2,26,375,296,261,253,202,402,0]),([w31,w49,w65,w74,w94,w97,w106],[6,12,11,1,14,5,51,16,25,8,10,28,26,134,41,357,256,373,202,375,0]),([w49,w65,w73,w74,w94,w97,w106],[5,1,11,4,3,6,8,40,15,2,12,7,63,205,256,203,253,410,0]),([w49,w62,w65,w74,w94,w97,w106],[27,3,28,2,1,9,15,63,11,48,65,382,202,261,252,412,0]),([w49,w65,w71,w74,w94,w97,w106],[4,2,3,6,5,15,1,21,12,26,39,14,28,19,10,11,118,18,256,202,416,357,367,206,254,259,0]),([w46,w49,w65,w74,w94,w97,w106],[12,11,6,1,5,40,14,51,25,253,203,256,204,424,0]),([w49,w54,w65,w67,w74,w94,w97,w106],[3,5,2,10,7,24,8,12,21,16,14,1,15,67,53,256,342,425,426,203]),([w18,w49,w54,w65,w74,w94,w97,w106],[2,3,10,24,8,28,7,12,21,16,14,1,5,4,67,53,256,384,426,425,0]),([w12,w49,w54,w74,w94,w97,w106],[6,1,11,32,15,10,26,14,23,90,24,16,36,253,206,256,430]),([w49,0xc0c0c0c000000000,w65,w74,w94,w97,w106],[3,25,41,4,15,27,14,2,23,28,39,21,16,32,9,10,33,18,239,256,260,202,201,255,254,438]),([0x00000000c0c0c0c0,w49,w65,w74,w94,w97,w106],[3,25,27,2,32,14,5,90,23,4,19,10,21,16,28,24,33,39,248,259,256,255,254,442,202,201]),([w2,w49,w54,w65,w94,w97,w106],[3,25,41,12,68,2,8,6,1,24,14,23,28,39,21,33,10,4,248,256,452,253,451,279,345,0]),([w2,w12,w49,w65,w94,w97,w106],[6,1,72,11,15,68,14,5,8,16,23,19,21,33,10,12,26,28,39,253,248,279,345,456]),([w21,w49,w65,w70,w74,w97,w106],[3,7,27,41,2,4,46,6,12,47,16,1,21,14,28,32,13,11,9,10,18,239,274,333,347,310,275,0]),([w2,w21,w49,w65,w74,w97,w106],[3,6,23,1,41,11,12,56,16,9,28,8,10,13,14,45,248,474,333,347,272,445,0]),([w49,w60,w65,0xeeeeeeeeaaaaaaaa,w74,w94,w97,w106],[21,16,14,1,9,6,4,5,15,2,28,8,3,7,12,10,97,20,37,260,475,476,231]),([w1,w49,w60,w74,w94,w97,w106],[6,1,11,4,15,8,14,32,90,16,19,23,24,33,253,259,206,479]),([w20,w49,w65,w74,w94,w97,w106],[6,12,1,11,14,5,9,51,16,23,8,10,28,56,39,253,248,256,437,0]),([w49,w65,0xf0f0f0f030303030,w74,w94,w97,w106],[3,25,41,32,2,19,6,14,90,1,23,28,39,16,24,10,141,18,239,256,204,201,253,202,255,254,483]),([w65,w74,w87,w94,w97,w106],[8,4,5,12,7,1,43,14,2,19,203,271,261,253,0]),([w65,w70,w74,w87,w94,w97,w106],[32,47,6,8,3,19,51,1,11,5,25,46,12,27,26,43,18,28,263,271,256,208,309,0]),([w49,w65,w70,w74,w87,w94,w97,w106],[4,2,3,8,5,15,47,46,21,28,32,16,14,1,7,52,10,20,18,260,279,309,0]),([w11,w65,w74,w94,w97,w106],[4,7,1,9,14,5,12,33,2,15,6,39,23,309,202,261,498,253,0]),([w11,w65,w70,w74,w94,w97,w106],[32,6,47,8,3,15,25,5,19,1,11,12,46,16,14,28,26,9,18,263,309,256,271,278,0]),([w11,w49,w65,w70,w74,w94,w97,w106],[4,2,3,8,5,15,21,16,14,28,32,47,46,1,7,52,9,20,18,260,271,211,0]),([w13,w49,w65,w74,w94,w97,w106],[3,25,27,41,1,2,32,6,14,19,113,23,28,33,39,197,18,239,504,260,202,201,254,255,256,0]),([w13,w49,w65,w70,w74,w94,w97,w106],[7,2,3,1,8,5,19,26,32,47,46,4,66,38,17,49,135,20,18,505,260,273,0]),([w2,w49,w65,w70,w94,w97,w106],[14,6,4,16,9,8,19,1,12,18,32,99,45,204,263,507,0]),([w15,w49,w65,w70,w74,w94,w97],[12,6,11,1,10,7,32,46,5,26,18,8,19,45,205,263,508,0]),([w49,w65,w70,w74,w94,w97,w114],[1,11,4,46,7,10,5,15,26,39,23,28,32,9,36,8,205,256,506,401,0]),([w33,w65,w74,w94,w97,w106,w114],[15,7,16,14,4,1,10,9,18,31,35,261,205,423,401,204,315,253,225,203,0]),([w2,w49,w65,w74,w94,w97,w114],[6,12,11,1,14,5,26,18,9,28,45,39,253,204,526,401,256,205,0]),([w49,w65,w74,w92,w97,w106,w114],[1,12,6,11,9,4,15,10,18,8,44,5,357,244,317,203,254,0]),([w49,0xcccccccc0c0c0c0c,w65,w74,w94,w97,w106],[6,1,11,8,14,4,15,5,16,23,21,28,12,9,33,39,253,248,441,202,201,254,255]),([w15,w49,w65,w74,w92,w97,w106],[80,6,12,1,11,4,9,5,8,10,105,45,44,317,250,263,254,255])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w45,w49,w60,w65,w74,w94,w97,w106],[2,3,4,5,6,8,1,15,9,16,14,7,21,48,35,12,10,97,20,37,202,205,260,298,331,0]),([w1,w49,w65,w74,w89,w94,w97,w106],[2,3,7,21,1,32,28,11,19,5,24,4,10,12,6,38,17,67,57,204,203,340,202,257,0]),([w30,w49,w60,w65,w74,w94,w97,w106],[16,14,1,15,5,6,21,4,2,3,7,8,31,35,12,10,52,97,83,37,205,260,202,256,313,378,0]),([w49,w63,w65,w74,w94,w97,w106],[27,5,2,3,9,4,1,6,11,10,65,13,231,203,261,252,409,0]),([w0,w15,w49,w65,w74,w94,w97],[14,4,15,1,2,10,21,40,28,7,35,34,317,261,211,421,0]),([0x88888888cccccccc,w49,w65,w74,w94,w97,w106],[16,14,19,5,1,32,24,11,10,135,396,204,203,199,256,252]),([w49,w54,w60,w74,w94,w97,w106],[6,1,14,4,15,2,24,90,8,16,25,23,5,52,97,163,10,261,253,439,206,450,0]),([0x0c0c0c0c00000000,w49,w65,w74,w94,w97,w106],[3,25,6,1,2,5,27,4,36,15,14,23,11,12,9,26,21,16,32,33,250,252,260,443,202,201,255,254]),([0x000000000c0c0c0c,w49,w65,w74,w94,w97,w106],[3,25,27,5,2,36,4,15,6,14,1,23,11,19,26,21,16,12,9,33,244,252,202,201,439,255,254,453,454]),([0x22222222aaaaaaaa,w49,w60,w65,w74,w94,w97,w106],[8,2,3,4,5,15,6,1,9,21,16,14,28,7,32,26,97,20,37,260,476,475,282]),([w49,w65,w74,0xfcfcfcfcf0f0f0f0,w94,w97,w106],[11,86,5,7,4,6,15,2,3,9,163,1,32,8,246,205,202,201,439,260,310]),([w49,w60,w65,w74,w94,w97,w114],[1,14,11,6,41,4,15,40,9,16,28,57,18,26,8,39,246,253,214,0]),([w15,w49,w60,w65,w74,w94,w97],[6,1,11,14,5,4,15,8,40,16,23,28,9,39,21,57,36,33,253,250,211,481,0]),([w49,w65,w74,0xf0f0f0f0fcfcfcfc,w94,w97,w106],[3,25,4,2,5,15,14,36,23,16,8,261,250,252,482]),([w1,w49,w65,w74,w94,w97,w114],[111,25,14,1,6,41,2,40,12,11,4,18,79,28,126,8,39,246,204,256,487]),([w49,w64,w74,w94,w97,w106],[4,7,8,5,1,14,12,36,21,2,9,33,439,261,401,204,205,468,253,0]),([w49,w64,w65,w74,w94,w97,w106],[25,27,3,5,1,2,6,40,21,17,246,204,205,439,202,201,261,253,0]),([w7,w49,w65,w74,w94,w106],[4,9,58,1,14,54,12,23,2,36,203,472,261,253,0]),([w49,0xc0c0c0c0cccccccc,w65,w74,w94,w97,w106],[25,3,2,5,24,8,90,14,36,23,21,16,4,33,261,250,444,254,255,202,201]),([0x0f0f0f0f0f0f0000,w49,w65,w74,w94,w97,w106],[39,25,6,4,2,3,12,1,11,10,8,21,14,33,16,13,251,252,202,201,272,259])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w49,w65,w74,w94,w97,w100,w106],[12,11,55,8,15,5,4,3,6,34,391,253,201,0]),([0x00000000ffffaaaa,w49,w65,w74,w94,w97,w106],[12,27,11,6,80,4,1,14,21,16,10,15,382,263,259]),([w49,w65,w74,w94,w102,w106],[27,5,2,3,103,40,7,92,6,431,203,261,0]),([w49,w54,w65,w74,w94,w102,w106],[25,3,5,40,24,90,27,6,2,14,21,16,92,261,431,436,427,203,0]),([w49,w65,w74,w94,w98,w106],[27,5,2,3,103,178,7,6,12,11,9,92,1,484,203,263,259]),([w1,w49,w65,w74,w94,w98,w106],[14,19,16,7,32,5,90,6,92,8,24,204,484,261,485,486]),([w49,w65,w74,w94,w97,0xffff0f0f00000000,w106],[4,2,23,6,12,11,8,10,15,3,1,9,45,251,203,260,445,256]),([w49,w65,0xf0f00000f0f0f0f0,w74,w94,w97,w106],[4,2,23,98,6,12,11,5,15,9,3,1,249,203,260,445])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w49,w65,0xf0f05050f0f05050,w74,w94,w97,w106],[4,80,2,3,5,36,15,1,224,261,202]),([w49,w65,w74,w94,w97,w106,0xffffffff0000aaaa],[27,4,9,2,23,12,11,6,10,28,15,3,1,232,203,256,252]),([w49,w65,w94,w97,w104,w106,w114],[4,23,2,6,12,68,33,11,15,3,89,1,18,5,246,293,252,260,489,0]),([w5,w49,w65,w94,w97,w106,w114],[4,25,23,2,33,107,3,10,8,15,1,55,89,5,246,261,293]),([w6,w49,w65,w74,w92,w106],[8,44,58,9,7,6,4,11,12,79,1,132,10,123,484,203,328,530,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w49,w65,w74,0xf0f0fafaf0f0fafa,w94,w97,w106],[24,1,11,5,10,14,15,48,342,253,203]),([w2,w49,w65,w94,w97,w104,w106],[12,11,6,99,51,68,16,14,5,33,118,8,10,28,92,1,39,249,253,279,0]),([w49,w65,w74,w92,w104,w106],[5,78,44,4,7,6,11,10,12,15,1,8,132,431,203,328,491,0]),([w49,w65,w74,w94,w97,w103,w106],[25,4,3,2,6,12,11,5,33,21,15,16,28,32,9,18,240,260,255,202,201,310,252,0]),([w2,w5,w49,w65,w94,w97,w106],[25,4,6,12,11,16,68,33,118,5,28,1,10,3,45,55,13,249,345,256,493,279,260]),([w49,w65,w74,w76,w94,w97,w106],[4,39,2,23,11,24,6,10,15,9,3,246,203,252,202,260,310,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w41,w65,w74,w94,w99,w106],[27,5,40,3,19,2,24,51,1,139,102,7,11,226,202,204,222,210,209,229,0]),([w49,w65,w74,w94,w99,w106],[27,5,4,2,14,40,17,92,24,1,11,226,203,204,202,263]),([w49,w65,w74,w94,w97,0xffff555500000000,w106],[27,4,9,2,23,11,32,10,28,15,3,35,12,1,396,203,260,202,252,256]),([w49,w65,w74,w94,w97,w106,0xffffffff0000f0f0],[4,33,2,23,11,6,15,12,9,1,55,10,246,203,256,275]),([w49,w65,0xf0f0f0f0f0f00000,w74,w94,w97,w106],[23,98,4,6,2,1,15,5,11,46,8,21,16,12,240,255,202,201,259,275])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BN (BL stop_G7x6) (BL stop_G7x7)))) (BL [])) (BL stop_G7x8)) (BN (BL stop_G7x9) (BN (BL stop_G7x10) (BL stop_G7x11))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)))) levelEmpty) (LL stop_B stop_W stop_I6 stop_G7x8_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x9_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x10_ok) (LL stop_B stop_W stop_I6 stop_G7x11_ok))))
noncomputable def stop_G8x0 : List StP := [([w49,w65,w74,w94,w97,w106,w113],[4,8,2,10,1,12,6,3,28,9,14,43,7,5,203,264,261,231,202,205,0]),([w32,w49,w65,w74,w94,w97,w106],[32,9,11,10,1,14,8,28,7,12,6,5,35,203,318,253,234,299,204,0]),([w49,w65,w74,w94,w97,w106,w114],[4,7,1,14,9,10,12,2,6,16,18,8,5,445,261,401,246,204,202,201,206,255,205,253,275,254,310,0]),([w15,w49,w65,w74,w94,w97,w106],[7,4,1,14,12,6,10,8,2,19,36,9,11,5,45,275,263,261,205,276,250,202,201,255,445,272,0]),([w49,w65,w74,w92,w97,w106],[15,80,89,98,5,6,9,2,1,12,4,11,44,254,206,203,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w47,w49,w65,w74,w94,w97,w106],[12,59,55,21,5,56,9,7,1,3,26,6,23,43,202,299,253,203,405,283,204,0]),([w0,w49,w65,w74,w94,w97,w106],[15,21,16,14,12,1,5,9,6,26,7,35,202,352,261,203,419,282,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w41,w65,w74,w94,w97,w106],[27,3,25,5,1,40,6,2,24,51,19,11,9,22,17,230,202,199,0]),([w41,w49,w65,w74,w94,w97,w106],[40,14,1,19,4,16,5,24,11,9,15,13,230,202,204,198,0]),([w27,w65,w74,w94,w97,w106],[3,27,25,5,1,2,6,9,29,22,11,23,10,26,4,206,203,289,198,0]),([w27,w49,w65,w74,w94,w97,w106],[27,3,26,2,9,1,15,12,11,10,14,4,203,206,205,199,0]),([w45,w49,w65,w74,w94,w97,w106],[15,16,14,10,12,1,8,5,9,6,7,48,202,298,261,203,332,280,205,0]),([w49,w65,w74,w89,w94,w97,w106],[5,4,11,21,24,1,14,10,7,19,48,6,8,203,257,253,207,202,0]),([w10,w49,w65,w74,w94,w97,w106],[12,59,55,28,8,56,36,9,7,1,33,6,31,23,202,362,253,203,363,277,204,0]),([w30,w49,w65,w74,w94,w97,w106],[4,2,5,21,1,10,14,19,3,6,7,8,31,203,313,261,213,298,205,0]),([w49,w65,w74,w94,w97,w101,w106],[27,4,5,2,14,55,40,23,15,12,11,9,3,230,201,357,316,0]),([w4,w49,w65,w74,w94,w97,w106],[27,4,40,5,2,12,23,21,11,9,14,3,13,1,230,203,202,263,204,316,0]),([w49,w54,w65,w74,w94,w97,w106],[25,5,40,3,6,2,1,27,24,90,21,14,16,4,230,261,202,201,429,0]),([w12,w49,w65,w74,w94,w97,w106],[25,5,3,6,2,1,27,26,4,11,15,21,12,10,17,32,230,205,253,202,201,428,0]),([w21,w49,w65,w74,w97,w106],[27,3,41,36,23,6,2,4,12,1,16,11,21,9,13,14,206,254,0]),([w49,w65,w70,w74,w94,w97,w106],[4,7,1,14,8,5,19,32,47,46,15,28,16,39,9,10,18,272,261,263,239,274,253,202,201,255,310,275,0]),([w2,w49,w65,w74,w94,w97,w106],[6,12,1,14,9,5,4,11,7,16,28,39,8,10,45,310,357,204,248,474,202,256,201,255,272,445,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w49,w60,w65,w74,w94,w97,w106],[27,25,3,6,1,2,9,41,4,15,21,14,28,11,16,12,230,253,202,201,478,0]),([w1,w49,w65,w74,w94,w97,w106],[27,25,3,6,2,1,41,19,12,32,14,28,4,9,230,204,261,477,202,201,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w49,w65,w74,w94,w97,w104,w106],[5,4,23,2,33,6,11,10,12,15,3,1,230,203,253,316,0]),([w5,w49,w65,w74,w94,w97,w106],[4,23,40,5,2,33,7,3,15,1,55,11,230,203,261,316,0]),([w49,w65,w74,w94,w97,w106,0xffffffffffff0000],[27,4,23,2,39,98,7,15,6,1,55,12,11,3,230,203,259,263,316,0]),([w6,w49,w65,w74,w94,w97,w106],[27,4,23,9,6,2,12,11,39,36,1,3,13,230,203,253,316,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BN (BL stop_G8x2) (BL stop_G8x3)))) (BL [])) (BL [])) (BL stop_G8x4))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x1_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x3_ok)))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I7 stop_G8x4_ok))
noncomputable def stop_G9x0 : List StP := [([w49,w65,w74,w94,w97,w106],[4,7,8,5,1,14,36,12,6,2,15,21,23,11,33,9,16,316,230,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (18432328138375515983 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xffccc8c87f4f4f4f
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨0, by decide⟩
    let r1 : Row := ⟨4, by decide⟩
    let r2 : Row := ⟨6, by decide⟩
    let r3 : Row := ⟨7, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.or, [1,3]⟩,⟨.and, [6,4]⟩,⟨.or, [0,2]⟩,⟨.and, [1,8]⟩,⟨.or, [9,7]⟩,⟨.and, [0,1]⟩,⟨.not, [11]⟩,⟨.or, [12,5]⟩,⟨.and, [13,10]⟩,⟨.or, [2,5]⟩,⟨.not, [15]⟩,⟨.or, [14,16]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_129656__k12

theorem PEqualNP.Outside.V_meta_129656__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432328138375515983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432328138375515983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129656__k12.LB.upper, PEqualNP.Outside.V_meta_129656__k12.LB.lower⟩
