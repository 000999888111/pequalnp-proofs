import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95972__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x77737775777ffff077737775777ffff077737775777ffff077737775777ffff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x7770fff07770fff5777ffff5777ffff07770fff07770fff5777ffff5777ffff
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x77707770fff0fff37773777ffffffff077707770fff0fff37773777ffffffff
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x777077707770fff077737775777ffff0777077707770fff077737775777ffff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(19, 3), (35, 3), (23, 7), (39, 7), (27, 11), (43, 11), (29, 13), (46, 14), (31, 15), (47, 15), (19, 17), (19, 18), (23, 21), (29, 21), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (60, 28), (31, 30), (62, 30), (35, 33), (35, 34), (39, 37), (39, 38), (46, 38), (43, 41), (43, 42), (46, 42), (46, 44), (60, 44), (47, 45), (61, 45), (51, 49), (51, 50), (60, 52), (55, 53), (61, 53), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58)]
def r1sG : List Nat := [19, 35, 23, 39, 27, 43, 29, 46, 31, 47, 19, 19, 23, 29, 23, 27, 29, 27, 29, 60, 31, 62, 35, 35, 39, 39, 46, 43, 43, 46, 46, 60, 47, 61, 51, 51, 60, 55, 61, 55, 62, 60, 59, 61, 59, 62]
def r2sG : List Nat := [3, 3, 7, 7, 11, 11, 13, 14, 15, 15, 17, 18, 21, 21, 22, 25, 25, 26, 28, 28, 30, 30, 33, 34, 37, 38, 38, 41, 42, 42, 44, 44, 45, 45, 49, 50, 52, 53, 53, 54, 54, 56, 57, 57, 58, 58]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 4
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb8beb173a27aa65a773c55cc26fd1cde
  | 6, 0 => 0xd43a869fb03b1c5fa27aa65a69904ec93e51fe3b0b486ca2
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0fff0fffffffffff000000005555555555555555ffff0000ffff0000f000f000f000f000ccccccccccccccccaaaaaaaaaaaaaaaa00000000ffffffff
  | 0, 1 => 0xf0f0f0f0f0f0f0f0000ffff0000ffffff00ff00ff00ff00f0f0f0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x642175643215643255432105
  | 6, 0, 0 => 0x64921b669821a60643215649821664982566483216
  | 7, 0, 0 => 0x6498216
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x52b06f0b70fffffffe802aa8c4390a00203ffe803ffd55ad4f90f48f035ad7ff2dfbf73bc6f5ffdfc0000017fd55
  | 0, 1 => 0x5030630a30cc0017fc002aafd4ff0fe8fc2bf3e73d73cc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0ff0ff0fffffffc00000ce63daf92203ffc003ffc00000f00f00f0318836b24bbf319c2506ddfc000003fffff
  | 0, 1 => 0xf830e30e30cc003ffc003fff80fe0fe0fc01f3c73c73cc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(19, 3), (23, 7), (27, 11), (76, 12), (29, 13), (77, 13), (78, 14), (31, 15), (79, 15), (19, 17), (19, 18), (23, 21), (29, 21), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (92, 28), (31, 30), (94, 30), (83, 67), (76, 68), (77, 69), (78, 70), (79, 71), (87, 71), (76, 72), (77, 73), (78, 74), (79, 75), (91, 75), (83, 81), (83, 82), (92, 84), (87, 85), (93, 85), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90)]
def r1sG : List Nat := [19, 23, 27, 76, 29, 77, 78, 31, 79, 19, 19, 23, 29, 23, 27, 29, 27, 29, 92, 31, 94, 83, 76, 77, 78, 79, 87, 76, 77, 78, 79, 91, 83, 83, 92, 87, 93, 87, 94, 92, 91, 93, 91, 94]
def r2sG : List Nat := [3, 7, 11, 12, 13, 13, 14, 15, 15, 17, 18, 21, 21, 22, 25, 25, 26, 28, 28, 30, 30, 67, 68, 69, 70, 71, 71, 72, 73, 74, 75, 75, 81, 82, 84, 85, 85, 86, 86, 88, 89, 89, 90, 90]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4da5c96a
  | 5, 0 => 0x2f1837e6
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000aaaaaaaa00000000aaaaaaaaff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0f000f00000000000f000f000cccccccc00000000ccccccccaaaa000000000000aaaa0000ffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | 6, 0, 0 => 0x3d8b06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff843ffe9773bd6abffb7fd4fbdfd1fcafc7fdeb9faad47bde91f8d6be7396fc773b842bfe97ffffff40168
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff001ffe00319d6a0dbb7f80f81fc1fc07c07de39fa000001e01f8c62e73925c73190000da00fffffe00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

def isoMv_111 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95

namespace S_127
def pairsG : List (Nat × Nat) := [(19, 3), (35, 3), (23, 7), (39, 7), (27, 11), (43, 11), (76, 12), (29, 13), (77, 13), (46, 14), (78, 14), (31, 15), (47, 15), (79, 15), (19, 17), (19, 18), (23, 21), (29, 21), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (60, 28), (92, 28), (31, 30), (62, 30), (94, 30), (35, 33), (35, 34), (39, 37), (39, 38), (46, 38), (43, 41), (43, 42), (46, 42), (46, 44), (60, 44), (108, 44), (47, 45), (61, 45), (109, 45), (51, 49), (51, 50), (60, 52), (55, 53), (61, 53), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58), (83, 67), (99, 67), (76, 68), (77, 69), (78, 70), (79, 71), (87, 71), (103, 71), (76, 72), (77, 73), (78, 74), (79, 75), (91, 75), (107, 75), (83, 81), (83, 82), (92, 84), (87, 85), (93, 85), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90), (99, 97), (99, 98), (108, 100), (103, 101), (109, 101), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (107, 106), (110, 106), (115, 113), (115, 114), (124, 116), (119, 117), (125, 117), (119, 118), (126, 118), (124, 120), (123, 121), (125, 121), (123, 122), (126, 122)]
def r1sG : List Nat := [19, 35, 23, 39, 27, 43, 76, 29, 77, 46, 78, 31, 47, 79, 19, 19, 23, 29, 23, 27, 29, 27, 29, 60, 92, 31, 62, 94, 35, 35, 39, 39, 46, 43, 43, 46, 46, 60, 108, 47, 61, 109, 51, 51, 60, 55, 61, 55, 62, 60, 59, 61, 59, 62, 83, 99, 76, 77, 78, 79, 87, 103, 76, 77, 78, 79, 91, 107, 83, 83, 92, 87, 93, 87, 94, 92, 91, 93, 91, 94, 99, 99, 108, 103, 109, 103, 110, 108, 107, 109, 107, 110, 115, 115, 124, 119, 125, 119, 126, 124, 123, 125, 123, 126]
def r2sG : List Nat := [3, 3, 7, 7, 11, 11, 12, 13, 13, 14, 14, 15, 15, 15, 17, 18, 21, 21, 22, 25, 25, 26, 28, 28, 28, 30, 30, 30, 33, 34, 37, 38, 38, 41, 42, 42, 44, 44, 44, 45, 45, 45, 49, 50, 52, 53, 53, 54, 54, 56, 57, 57, 58, 58, 67, 67, 68, 69, 70, 71, 71, 71, 72, 73, 74, 75, 75, 75, 81, 82, 84, 85, 85, 86, 86, 88, 89, 89, 90, 90, 97, 98, 100, 101, 101, 102, 102, 104, 105, 105, 106, 106, 113, 114, 116, 117, 117, 118, 118, 120, 121, 121, 122, 122]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [131354981499651]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 4
  | 5 => 41
  | 6 => 471
  | 7 => 858
  | 8 => 392
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x70123a896cb80c8166820d1b4b666261
  | 5, 0 => 0xf1cb2f78ef88eb78d000c7d0cc726243cbc5f8aecb4cc5adc852f3d7c7f297a5b86fb505afa61846a6a0ed859ae589ac92d0107f8fbdde578635a71c832bbebd828cc98778e2f6156f2a88dc6c69269a68cb596564c678396339ba09626e51b15e30e1e95c74daae5b6a91a35b03bfd054b5a6d04bb5fead4b177c7a44ce6dfb44bbc2ac39995598389d7b63387672c731a112f51aa427b518fd8ac109a749b402d244fa
  | 6, 0 => 0x116ce6b910f652b0104363fb103355eb101ffac7101bb9b80fe5860e0f582fee0f274cd00ef751700ef103520ec7c4160dfcbf890dcb21cf0da33ecb0cd5ae3b0cb2307e0c3666700c25f5300c25f4590b7f9f4d0ae0a36a0a09f73709ad49a108b8ca3608abf2b108a64f7f089c8d5807ef447507bebb470747a33506c9ff6a06c01957068a3ee5065fbd250643d669060b1a2f05b21b4005a407d905874af90557f08404c304d704b034fc0494baf50450831b0437a3e703eb20ac038a6d45037b8d870269b0600250c5710236904a022f5be101f2f46e018eb852010dff5300e190d900c6b2de00c2c56d00b94486009ab064009515ba005bcbc5002babd1
  | 6, 1 => 0x222acb7b2211a36621d0028f21c2bc2721bd6684219466c320fb7101206c267c2013c403200494ee1f7287f81f5e04d61f0084251ebc45601eacf8aa1e7cde5f1e1f0d161e050b1e1e010bdc1de69bcb1dad4b041d9c2ffb1cdd2d0f1c97eb3c1c6518641c5704de1bd4265c1aaeb3e419c5355819836fb518cc19de18bec49618ba402218b0d48118a1a56c189a69f41868d6c417f6bf5a17b332421775d52f176329e016c761b616bea761160f513b15f538b314f5b0cb14dc0516149df1e914966b3f148c51b41471549f1441c7451402cead1368782a133958aa12f4561a12eed39512e73b9d12d78ed512bbf5b312465b951209e069119ff85f1179cb68
  | 6, 2 => 0x34d742e334b9034d345addd8340f2e8d33c7d360339ff9e83388a1ce330c47eb324c344631f7206531a1fcf530fdbf123033a525301e3ab02f7679ed2f61052a2f31dc8f2eaf01742e6a66262d5c3b9d2d3faf3e2d3b48482ce511d92ce30cbc2c0d84702bf878ee2b5ab2f42b3b52f42a98a2ef2a8aea052a7951c529fcd8a929f7d36229ea2d5a29a727ed295c57fa2925bac728d42da228c89d7c287b7000287544ae27eca92d275e69d92719d15f270776a426bf0ef225db24ae253b92dc2524581a250ea2dc24f295d524ea201a24cf98ac24becdcc23cab69e23afab3b23adc59b23a992f623a16c6a22a5035e22a2bd322294e3e022571a1022330d8c
  | 6, 3 => 0x4f60605c4f4847e94d5003e74d22e2da4d19ba004d1861db4d05ba9c4d00e0914be0d4e04b9beae04ac3769c4a7c81644a72c32a4962f3cb47fe7c84471d3dab46a3685245e72fed45b24eeb43baf636438ef7d54384c28c437edf1c41a185cf40c2f75d40a078223f3658c03f1aa18a3ecbd2203ebd81ab3eadeb773e6ee3d23e12482a3d96b7633d7722883d4fbd873d13ef4e3cf7db963ccaab5f3c72328d3c5806b43c171bbb3bf89ef03bd7385f3b7683233b231f653afea0c63af3920b3aeb91503ad553163a94bdc43a8b5f783a795d033a00cb58387a67f237c1cf48379694a7378053da3677c24135f8d7a935d91796356d91d9350546cb34e4521e
  | 6, 4 => 0x6fc221946d635fb36d3989946d2342c66b39d4156b0d4a246afd9b3c6a6f719c6a5b533569fee33569fd2df369cf1c476956b5ae687e710768767f61677d8b1e672082c9654fbdde64752e80645c6d79642120bd63f4098f63f1869d63c2f6116266a9fa620e917462004ffd61b9ae3260c98be560ae0d7b60a3d5b1608dd9a8606c24f65ee8d6275e4c99265e0cd01e5dcb75dc5d9bc9335d5fc0b15d298d075d28cb625c99288e5c737d7e5c1f10f05b1a8c265ac8fa4d5940e62f591270ca58c90cbc585e0a4a57a3c41956e9a9a455fcd12f55ef7be755d732535536390c54b1441a53dab0645262709e51bfabe350c5e34d5071203b505c6f8b5001a899
  | 6, 5 => 0x939c15389322cc5092d0107f90bfbd1f906b9a358f4c30b98f0088688e92b4808df0dea08d0105638ce4fb638cdb9e198b183d598b171c398a81fe40896a600c895207e18908aab387e94137879d98e687729f76862de9b6858eab16852f33d5850be41c84f4150084403c8683f4cb8283b00cac83a0e51782947940821b49dc810e62f7803225127f5529a87f0f30067ee603ee7cfded1d7cbb08277c8949757c87615d7c6710117c561fc17bf9adb37bac3a3f79b44780793b799a79045bb078f1673e78b438417888e49f7876b4177485ea8f743815e573e56ecb730a660d724ddfa97202d4c571e9657d71d8605371be42b77141e0677119e19d6fe6c42b
  | 6, 6 => 0xcb98ddc5c92f566dc70ecabdc6f84e79c405e489c3a51dccc0e0c3fdc001035dbe74452dbda8dcd5bd6ee8dcbcabef3cbc78e023bc52c3c1ba523c6cb96b6d0db80aded9b7df7904b742ea2eb71875bcb6d2841ab1a73fe8b136aa8bb09ef3ddb062cb94aff031f4af6f9498af57325faf1cee2caf0917a4aea3f73bad5383feaacfdf1baa44d2a0a981ed15a9335237a6f089d1a6e79ba2a5a32186a582de59a558758aa299aeb2a13327e4a11eedaea0db7731a094c6c7a075b999a071696f9fc88af99dee37e29d9881fd9d45af929cf3f6389b3980a99b2a770f9acc80849a9c93cc9a09301a985e910297e41d14967c947c958ec19b954b40ae93d80687
  | 6, 7 => 0xfeeb46e1fd387a6bfa94871cf62014d0f56d57d8f3d34eb3f1d69a91f1837d1ceec7c19ded0c91f2eca04be9ea4951d6e11ffc1edfca6603ddbf3cd2dbac6e03db34e599da9999fdda451dded8dc0bdcd2bd4cc2cf9404d5cd6efac8
  | 7, 0 => 0x83baf11083246210814f90d07aa1d00072f7f9a0702ce9706e68293068a3ee50679547206702c4b0662cd5a065e0f15064302cb0625404d060a6a3f06088b0005e4c17105af99e505adbcb605a7f84e05a4cc0905874af9056a15c805382aab04bc7839048d32430484cc9b046f84240468213b04264fdc04107b1404086b460406de2a0403415803c5e4de038a59fe037f1b6a037872b2033c68e9030e14e4030c38690307533202b88940025e5c68025d31940258885f02451e7e022dee690220a7520217769f01e6522601db182601c0a2e701bea0ad019f49720195f83c015f1c8c0135b6110114c1ea00ef0bbb00e190d900ddacaa00d482a5002bd691
  | 7, 1 => 0xe150fb00dcb66ba0dba4b770db22c3a0dac49500d903e330d77f2e00cd142340ccb350e0cc30c690cba61280c88f8110c7135af0c51f0e90c50b1400bfe21200bf902b20bf769be0bd97f010bcb10bd0b9bf46f0b7efc6a0b65848b0b5bab720b4b99890b3918cf0b1ecf380b059e580af3449f0adc7d3b0a91bd830a6f5a300a5779500a52c2c80a4850980a43b18d0a43a2c80a35e04f0a21bcd40a0a9beb0a04f85209ec861709e9875309d4292b09d2766109a23626098f4acd098bc15f097f3202097a66210975d7d209620c7d0950a6a30941860209380fd40932ec6308f275e108ec678308ec05ad08b4e1c608b33f4708a64f7f086627850863fbfc
  | 7, 2 => 0x17f3691517b5f96717b36b471771e381173e0bcc164c7bca162cf8f715ff901315f453af1590fb7615897ea815649ebc1556814514c0bcb214c0460a14bdb7ae14a8a985146ac20b1423d81713a6280e1399e5af13915be71364e40d134569fd12e2719812c994d31298d1a81289b62a127d7552125300e0124f85dd12373fbc12344f221217d2181216c99f1212276e1202fb4011b81b0611b65e7d11335027110525a810ffd79210fd3fa710f06e5410e7383810d2e99710c44df210a4267f105dd1e81019c3b40fccd50c0fbda5f70fba4e5f0f728f910f4e2c5a0f34b9810f204cb10f068b140f0613ce0ea52b100e86e98a0e6fa2b50e697f050e6595c5
  | 7, 3 => 0x20fb710120e5525020dc0ae720b904b820ac8b1a20a9d5a320a3afea2086e9f02066c5f1202f096020246c7d201b7f3d2014f6c61ffa26c21fcbfdee1f5e04d61f384a711ed7b4ba1eb44d181e3357a31e21b4831d8166bb1d677c5a1d3c2d0e1d2f111f1cd9d5571cbc460c1c463f541c26b5681c1b4f211c0afee41bf5e1041be51b771bda33fb1bba94e71bad90161b591b101b4de8f41ae869901ab9499b1a68ad201a64ce491a4e321119dea58d19cc541719b0e46b19a372361954f9f8194acf86193520121931313f1923043019011df918cc19de18bec49618bb34c618b84a5018a974001897374018602f2918520fad182e9291182bcf8318001cf3
  | 7, 4 => 0x2b3d2ea52adaf80b2aaf75172a9d14172a994cca2a8aea052a7c64b42a1843f329cee35129a875a92983d35f295c31792948b30a2942d9d12916d13e29121a1b28e7344628c02a9c28ba906128ab0abf28a985ec287b3a16286a00d028640827283efa692809075c27db5c06279a93582766bed82738bc4926e62afd26ccbca026bde4b6267a268c267858ab266d12892632174b25bddc1f25b8ea7e2584a405254d36b02547761d2546011d253b92dc252bac0a2522547d251f172e24cf98ac24b24da024a7126b249ed5922413eee123daaaca23cd403d237771ce22eee82a22be133422b6e41b22a5035e221fe48121fdaa3a21ecbba92195525020fd0416
  | 7, 5 => 0x367e9fd2366f70bd364414c635fff72035f8095335eabe0035afe23d3599ab3435836c2e3580d3d63539ee0d35001e8d34fde58b34fbbb38347febe23473bf23345e14163443fa9334374d6834169700341521d833e92a4c33ae2f243378ed793374073f335a973e3326e93032f7a62632daff5e328181fc327e91ab325301683242a05c31d099fe316603be316384fa311bbefb3109978c30e893b330c0c03f30bf20fb309b92523075099d300a2b2a2f7941e12f2ce4cc2f0fa6db2efc0c8a2e50538c2e4583f12df7d7e62de3004f2d03516c2d0125432cfc46522c9e64f62c5edd722c5170532c0bc31d2bb7946e2ba14e5f2b9001252b8f32ee2b5e959f
  | 7, 6 => 0x4131d7c840f32d2440d7e2fa40c5aa754078f83c4062af3140383abf401f812b401c95e13ff26ea83ff1c1783fdd1e233fda6e2d3f53da343f4ed69f3edb87b03ed636573eab7ab93e06d4c33dfef4a93d8996e83d79f0be3d60f8bc3d4283243d148c6c3d00d7a03cc509673cabcc2d3c9cdd8f3c73051e3c6fcc513c5a87423c26095c3c1db8d93c0edef13c0adfaf3be0edd63bdb4f3c3bb6beb33b9e4f393b0067963ae5c9823adb61c03a9514863a841f123a6b58de3a3aec3a39900e23390c942a3901ac9c38f011fe38cdecb338b4c60638b2ae0a387a67f23841fa8b3816df6337aeaffa37a61aa8378655d43784c68b375336a03724bca636e85c4c
  | 7, 7 => 0x5016b89d501468924f7074f24f3dc68f4eab5d3f4e18899e4de664e84cea0c044cbe08404cafc42b4c68c7284c0dd5124bf7cbe34bd794d14bcd57714b6418664b34d0164b04ed424af02cde4ad8a16b4abd17144a6df3f04a5d0efc4a07da004991c11b497e7129495c6791491384b748d1af47485c989248471d16483dd3214831d79c47fe7c8447ee5d5047a1cc1a477f8563473f3634473d2f1646d8366846516fa545d706d04594a292459366d14561fc954537fad14516dcd344f49c9a44ade36944a572a6449cab7f44904b14446036eb4435f7fc442bd23f44046dfa43fad1e243c39038438de5084330ac104303319742db84d741e9cf8041e127b1
  | 7, 8 => 0x60927ba8604d1754603b449c600f77535fe8db155eb618ab5e3ead795e0501665dfc1d035ddd426b5da43b845d9edc225d9bc9335d8b3e225d81b6995d1ecaff5ccfcc485cb8db565b8c6b285b8875b95b79bd235b72c7095a90a5b85a25d2055a206e635a06d84359b50b985939146858b55bdc587ea0455874e94458349362581f726857eebc4c57b88cd65795859a575b7286568b71745685b149560888f455e8acb955cf124055819ba8556cdcc6548979ee547641b154357bce5428944e53e7f17453a490b0533f520a533ed83d5300da9952c2d6f052bede4351f0fd5b519952235155cf1151526c5a514ae52350d1a3e050b9aea4506eadc55027b431
  | 7, 9 => 0x75a260a67516a26274f6661474921b127409a9b373e56ecb73d10b237318b35072b0605372a04c45726aa55e722e46e571f0a60171d8605371cdf22771cad3e970be17bd703d20ac7012419c6fa7c9f76f6e1e206e295eb96dbbe2b16dbb98e16d6e4d5e6d3989946ca771dd6c782e536bdbbe3f6acb82e96a33fa8e6a1c8914698f564a69891e1f68c73c98688183f66827be3968219be26809bf0f67ecbba267daed8f679e922067607f7d6748fb44670327e966ea5593669ead42668ed67f65a3f96a6585266964e4a61b63f8ad6963b720a7637010c96356c69d62d8f10d629b34aa6284f4e46220231a61f3953a61ef851d61c4ca0961ab994b617e618d
  | 7, 10 => 0x8c79e4278c54985a8b8549718a9b904e8a6c67b38a09106089b70c1789a4f14a896a600c8916932e88d0d839887a3a62881f9cfd881d97e0880cee8687a8c8a6877c3ed886953e18864c78db853763cd85325e86852074098510e66d8496e31e848f919483ef2f8283d622be83b6b3ff83b00cac8327345182e876a98292ec608112bd1980a9af2980492e00803e318b7fe80b8f7ef16f5a7e48a8c87e09bf007d6d98b07d65569f7c1ccc6d7be4db9f7bcb9ec77ba6b1a07b72af877b3f20127a52398b7a3dcc357a33903979cd94e079b75a6f79a807f8799316cc793f9642793b9700790c87ae78ac543d786df12277b4d663779190027791103577322ee8
  | 7, 11 => 0xad5696edac14d649aafa63baaa99f221a88a8f0ba84eb3eaa8391c05a7b02b46a78b9317a764b1dfa7240142a6d67604a5f962d5a5b70c88a4ee5bc2a4925af7a3db75a1a33907a8a299aeb2a1c2e9a3a11191f4a0708637a026d3b2a009a85e9f00e7a19ef5815a9eab6aad9e9673539d4c3fb29d1992669bdba5659b53d81d9b264c8e9b1fd6049acf93739a552cae9a3057959982f66d98cb9e4498bd2279987b468797df17629797e9e79751a6df96793e0b96564a82961a947895e2170c95c5ea9c958ec19b95100f3094e94427940b710d9400899192e838f391b24d659189250d8ff1716e8f025e848ebd54238eb7a4f68e70a8f48e1b17ed8d31ab89
  | 7, 12 => 0xd3b0be5dd3907fd4d3864cacd2eb0267d2d0efcdd22174a7d11a29b7cf08f8d6ced8bfb5ce4fd9a5cdc8d5f9cd23f0a1cd12eb77cc7c6b8bcc357653cba16045cb8812e5cb214f4fcabc15fac945605bc775d033c723cbeac537b917c3920e1cc1ef4465c19b1954c115121cbf798c53bf301777beaeeb6fbe1065d6bd3adb21bd2a1041bc80db1fbbe8989fbb3418a8ba523c6cb995f93ab89a4bd5b875425cb7ae08a2b76e8386b6d2841ab6b87180b63d3effb5c83170b594bcd3b458c049b40397e0b23a907eb1cee371b119fa19b111bd77afcb7e0dafb30629af6f9498af40f685af338c16af153b88aef8a42daea397adae770f11adc0bf04adb8cfce
  | 7, 13 => 0xfe81d1effe5b5278fdd439d6fc5978d2fc160255f6650233f0c94cbfeec7c19dee0a9ba3eca04be9ec0d5c84e7d6ba80e39a517be2690cf4e16874dae11ffc1edf87b530deea97d0dcfae8e2da451ddeda208f12d9dd2421d72631afd6e06a74d5be1c44d3efed34
  | 8, 0 => 0xe0815b50dcb36fc0dadfa5a0d82bce40c773f860c5d09e50c54853d0c51f0e90c0d30c80bec28f30b0609310ab35a530a7b81a90a7263da0a6e173a0a39349c0a332f510a1fa6d609de22d109d68ccf09a77f1708f35af208a64f7f089092cb085d45d50833f0810819403208132e7707fc0dbd07db97c8078c2302074f616d072f7f9a06d3b6a9069910f806932413068a022605dedabf05a2ea15053879fc04d9263804c06354046acab20449746d03b7b653039fa6b50373a72903175a59030b9f2e02c99fc802c61e3b02aad2c5029f3d03012c9525011ae94c0114c1ea00e490f200e34df100ddf2a300cfb35b00be36b10028e6e600274461000825aa
  | 8, 1 => 0x2629e4ba2617efd525b8ea7e254a64ef24ebbc0224becdcc24582c842417f12f2406283b23c8f7f12337f35b224ab559211ed87820d44a1520b83af520ac8b1a20783204205a86d11f7a0c981f3951a11dedaf2f1d29cf891cefb7121cd5a4781c4f9d401c4397801c429a3b1b23c1681afe2ed51ac0a6871a69146e1a64ce491a512f1a194af0fa19056fde1796d8b6173498bd168f19c115ecdf7b15d5932114e4c63813b9b2991388f753137f559c13741cbf136fccfe13172ba712f6841612d340b4127e084312413e11120d0f3e120c5b7312034bf411f56dd811f2fca411aa665d10cf47f7102591bf0fd78a7a0fccaf800fc3b1df0fb337cb0f0eb80d
  | 8, 2 => 0x3c5a87423c1a0eb13c0edef13ac240543a93fdb63a2319be3991ba143958a0f3392c4c5d38e13390375cae673758d8c136e85c4c36b8da2f36b7a757366502913580d3d6357fa902356cfdb3353ad8eb3539ee0d3517af4535099d5034fd8f94346df122345e83af33c660013320e7c332f7a626321af598320ae77e31a90883316461b030f8a76830f503c12fd2b83c2f2a78582ee480802ecb0af82eaf12402e4d59812d85324f2d5bffcb2d0125432c54b4db2b7606152b745f432b1fd4852adb030f2a92cbe42a709c152a4383fa2a134ad929d9da5e29cf964b29c14690298a64c9292cd5a028e43b1e281f543527b71d742770017726404a90263c19f4
  | 8, 3 => 0x586cdc5d57b88cd657071c3855cccda355ca6f1f55802c5953c3176a52f4ce40526dcb4f51b693ab5155cf1150cbe8454fb656414f492cd64f47666b4f3dc68f4f23b3f54f0792e54efcab694ef8d9b44ee79c974ea4dd984e0b92d54c976bcf4b8bd0864b68370a4ac7908d4a46c8134a3e1242493fdda9488128734824c61847e02f1c47aeab8247aa86504747e7a84729fcca4719203d466ebc01460f732745d706d0455186bb454ab35b44bce07c4328eb01431145a44273a13c416b83fa4127055141063c8740fbaa5140c7e70740bb737440656172404bf1993fa2db913dfef4a93dd5d1c13d79f0be3d5b38783d4653de3d421e443c9cdd8f3c82caf5
  | 8, 4 => 0x80bf2f298059a252800a23d07fecd8c47f07cb617e29b6107d7af2fe7be7163e7b6994847b4f81ea7a72d5957a3dcc357a12c5ce79eed83c790c87ae7761408c775fe21d77586f6a76104223748f851c739aba4d72f0848b7202d4c571cdf22770c409cc709f29e06ffad12e6ff842d26fe334a96e9f6f316dd35ccc6dc9ac696db8b9526ce1db266c3fb0cc6bdfc9916bc50eb06a865dcd6a33fa8e67d1ec9567bda4716731f4e266d67f9365a3f96a6589e6d0657e3cb1650d0185649c97a162d8f10d6256236e61c4ca09611f4c955fe8db155f0070025ec4e5225e46c38d5d9edc225d9313835ccd19515b104e755a3189ca58d9d41758afec95586e33b0
  | 8, 5 => 0xd8a058a1d5785759d2ef6187cd12eb77cba16045cb4cccc0caa8a944c56e85b2c4c3a943c01f313fbe137c31bdd5bfceb917cd8fb8c5c946b6d2841ab6b87180b458c049b3c7609fb36f1e86b3294770b2f317fab295fdaab1c03c6dafb0ccd5af6f9498aea397adac857047abf439c8ab623f55ab5143c1aaab0016aa892741aa085ec7a920f00ca676e48fa624e046a6132c8fa11191f49f7083209e6b37349bdba56599afb323995350c8980b9786971b78fa96793e0b95beaa3695a5e40292e93b1e92e0a5cc8e70a8f48e158a828d7d2b808c564a1f898adeb086df1b5f86c9be12869920c38677b9c98552cf178379858d8292ec608248d5028245fc6c
  | 8, 6 => 0xf4062968f0c94cbfe5439b84deea97d0dd836026dd82e64bdcdb46dbd909a4cb
  | 9, 0 => 0xf4ea3e47cd3d5fe9c56e85b2c2f82f95be137c31b2f317faa31aba40a11191f48e70a8f47be7163e7b9511f56ec3827763e0daa3586cdc5d4328eb013dd5d1c13d421e442efa42272eaf12402a92cbe415d59321120d0f3e11f2fca40ebf39420c51f0e90a79ceff08a64f7f0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffff0000000000000000ffffffffffffffffffff000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000cccccccc88880000cccccccc88880000ffffffffffffffffffff0000aaaa0000f000f000f000f000f000f000f000f000cccccccccccc0000cccccccccccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xaaaa8888aaaa8888aaaa8888aaaa8888ffffffff00000000ffffffff00000000c333c333c333c333c333c333c333c333ffff0000ffff0000ffff0000ffff0000ccccccccccccccccccccccccccccccccaaaaaaaa55555555aaaaaaaa55555555ffffccccaaaa0000ffffccccaaaa000088888888888888888888888888888888
  | 0, 2 => 0xaaaa0000aaaa0000aaaa0000aaaa0000ffffffffffff0000ffffffffaaaa0000ffffffffffffffffffff0000ffff0000ffff00000000ffffffff00000000ffffffff0000aaaa0000ffff0000aaaa0000faaafaaa00000000faaafaaa00000000ffffcccc00000000ffffcccc00000000cccc0000cccc0000cccc0000cccc0000
  | 0, 3 => 0xf000f000f000f000a0000000a0000000ff00ff00ff00ff00ff00000000000000fffff0f0f0f0f0f0ffff000000000000ffffffffffffffffaaaa0000aaaa0000ffffffffaaaa0000ffffffffaaaa0000c888c888c888c888c888c888c888c888ffffffffffff0000ffffffffffff00000fff0fff0fff0fff0fff0fff0fff0fff
  | 0, 4 => 0xcccccccc33333333cccccccc333333339999999999999999999999999999999966666666666666666666666666666666ffffffffffffffffffffffff00000000000000000000ffff000000000000fffffaaa0000aaaa0000faaa0000aaaa0000c888c88888888888c888c88888888888faaafaaafaaafaaafaaafaaafaaafaaa
  | 0, 5 => 0xfffffffffffff000f000f000f000f000000000000000f000f0000fff0ffff000f0000fff0fffffffffffccccccccffffffffccccccccfcccfcccf000f000cccccccc00000000fffff000f000f000ffff0000000000003ccc3ccc3ccc3ccc3ccc3ccc3ccc3cccfaaafaaaaaaa0000faaafaaaaaaa0000
  | 0, 6 => 0xfcccfccc00000000fcccfccc00000000ffffccccffffccccffffccccffffcccc55555555555555555555555555555555fffff000faaaf000ffff0000aaaa0000fcccccccfcccccccfcccccccfcccccccffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 7 => 0xffffffff00000000fffffffffcccfcccfcccfccc0000000000000000ffff0055ffff0055ffff0055ffff0055fcccfcccfcccfcccfcccfcccfcccfcccf000f000f000f000c000c000c000c0000303ffff0303ffff0303ffff0303ffffffccffcc00000000ffccffcc000000000000000000000000ffffffffffffffff
  | 0, 8 => 0xa888a888a888a888a888a888a888a88833333333333333333333333333333333f000f000f000f000f000f000f0000000f888f888f000f000f888f888f000f0003fff3fff3fff3fff3fff3fff3fff3fff0000000000000000ff00ff00ff00ff00fffff000fffff000fffff000fffff000f0000000f0000000f0000000f0000000
  | 0, 9 => 0xcccccccc0ccc0ccccccccccc0ccc0cccffff0fffffff0000ffff0fffffff0000fffff0f0fffff0f00000000000000000cc33cc33cc33cc33cc33cc33cc33cc33faaafaaafaaafaaa0000000000000000f0f0f0f0f0f0f0f000f000f000f000f0cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd333333333333ffff333333333333ffff
  | 0, 10 => 0x55775577557755775577557755775577fcfcfcfcfcfcfcfc0000000000000000ffffffffffffffff00f000f000f000f0ffff0000ffff0000faaa0000faaa0000ffffffffffffffff00ff00ff00ff00ffffffffffff00ff000000000000000000fcfc0000fcfc0000fcfc0000fcfc0000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 0, 11 => 0xff00ff00ff00ff000000000000000000ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffff00000000ffccffcc00000000faaafaaaaaaaaaaafaaafaaaaaaaaaaaffffffffffffffff0f0f00000f0f0000f000f000f000f00000000000000000000000ffff0000ffff0000ffff0000ffff
  | 0, 12 => 0xfaaa0000faaa0000faaa0000faaa0000fffff0f0f0f0f0f00000000000000000f888f888f888f888f888f888f888f888ffff0000eeee0000ffff0000eeee0000ff0fff0fff0fff0f0f0f0f0f0f0f0f0fcccccccccccccc00cccccccccccccc00ffaaffaa00000000ffaaffaa00000000ffff0000ffff0000fccc0000fccc0000
  | 0, 13 => 0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa0055ffff0055ffff0055ffff0055ffffa000a000a000a000a000a000a000a000ffffffffffffffff0ccc0ccc0ccc0cccffaa0000ffaa0000ffaa0000ffaa0000ff55ff55ff55ff550000000000000000f0f0f0f0f0f0f0f00000000000000000cc88cc88cc88cc88cc88cc88cc88cc88
  | 0, 14 => 0xffff0333ffff0333ffff0333ffff03330ff00ff00ff00ff00ff00ff00ff00ff0faf0faf0faf0faf00000000000000000fffafffa00000000fffafffa00000000ffffffff00000000ffff000000000000f8f8f8f8f8f8f8f8000000000000000005550555ffffffff05550555ffffffffffffffffffffffff00cc00cc00cc00cc
  | 0, 15 => 0xcccccccc88888888cccccccc88888888ff00ff0000ff00ffff00ff0000ff00ff0000000000000000ffaaffaaffaaffaaffffffff0fff0000ffffffff0fff0000ffcc0000ffcc0000ffcc0000ffcc0000ffffffffffffffff0fff0fff0fff0ffff000f000a000a000f000f000a000a000ffffccccffff0000ffffccccffff0000
  | 1, 0 => 0xcccccccc00000000cccccccc00000000ffffffffffffffff0000000000ff00fffafafafafafafafa000000000000000055555555555500005555555555550000ffff0f0fffff0000ffff0f0fffff0000fccc0000fccc0000fccc0000fccc0000fcfcfcfc00000000fcfcfcfc00000000aa88aa88aa88aa88aa88aa88aa88aa88
  | 1, 1 => 0x57775777577757775777577757775777ffffffffffffffff0505050505050505ffffffffffffffff0f0f0f0f0f0f0f0fffff4444ffff4444ffff4444ffff4444ccccc888ccccc888ccccc888ccccc888aaaaaaaaaaaaa000aaaaaaaaaaaaa000f555f555f555f5550000000000000000ffccffccff00ff00cccccccc00000000
  | 1, 2 => 0x77777777777777777777777777777777ffff0303ffff0303ffff0303ffff0303fffafffafffafffa0000000000000000f000f000f000f000f000f000a000a000ffffaaaaffffaaaaffffaaaaffffaaaac000c000c000c000c000c000c000c000ffffffff33333333ffffffff3333333333333333000000003333333300000000
  | 1, 3 => 0xffffffffffffffffcccccccc00000000ffffff00ffffff000000000000000000fafafafaf0f0f0f00000000000000000f8f80000f8f80000f8f80000f8f80000aaaaa888aaaaa888aaaaa888aaaaa888ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 1, 4 => 0xffffff00ff00ff00ffff00000000000055aa55aa55aa55aa55aa55aa55aa55aafffffffff000f000fffffffff000f000f000f00000000000f000f00000000000fffffffff000f0000000000000000000fff0fff0fff0fff000000000000000000000ffff0000aaaa0000ffff0000aaaaaa00aa00aa00aa00aa00aa00aa00aa00
  | 1, 5 => 0x33330000ffff000033330000ffffeecceecceecceecceecceecceecceeccf0f0f0f0f0f0f0f0f0f000000000000033223322332233223322332233223322aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8cc00cc00cc00cc00cc00cc00cc00cc00ffffffccffffffcc0000000000000000ccccc8c8ccccc8c8ccccc8c8ccccc8c8
  | 1, 6 => 0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaffff0fffffff0fffffff0fffffff0fff0fff00000fff00000fff00000fff000000000fff00000fff00000fff00000fffffaa0000aaaa0000ffaa0000aaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 1, 7 => 0x3333ffffffff00003333ffffffffffffffffffffffffffffcccc00000000ccccccccfcccfcccccccccccfcccfcccf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffff0000fcfc0000ffff0000fcfc0000ffffffffcccc0000ffffffffcccc0000ffccffccffccffcc0000000000000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | 1, 8 => 0xe000e000e000e000e000e000e000e000f0f0f0f000000000f0f0f0f000000000ccccffff0000ffffccccffff0000ffffffeeffeeffeeffee0000000000000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fffa0000fffa0000fffa0000fffa00000555055505550555055505550555055554445444544454445444544454445444
  | 1, 9 => 0xf000f000f000f00033333333777777773333333377777777fffff000f000f000000000000000000000000000fafafafa00000000fafafafa00ff00ff00ff00ff00ff00ff00ff00ffdddddddd00000000dddddddd00000000a8a88888a8a88888a8a88888a8a88888fffffffffff0fff00000000000000000
  | 1, 10 => 0xffffffff88880000ffffffff88880000cfffcfffcfffcfffcfffcfffcfffcfff0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cccffffffffffffffffeeeeeeeeeeeeeeee0000000000000000fffffffff000f000fccccccc00000000fccccccc000000000000fccc0000fccc0000fccc0000fcccffffffff22222222ffffffff22222222
  | 1, 11 => 0xffff0000ffff0000aaaa0000aaaa0000f00ff00ff00ff00ff00ff00ff00ff00ff3333333f3333333f3333333f3333333000000005555555500000000555555550000000000000000f0f0f0f0f0f0f0f00000000000000000fff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffffffffffffff8888000088880000
  | 1, 12 => 0xffff0000faaa0000ffff0000faaa0000faaaf000faaaf0000000000000000000f888f888f888f8880000000000000000ffffffff00000000ffffcccc00000000f0f0f0f0f0f0f0f0a0a00000a0a00000aaaaaaaaaaaaaaaaaa88aa88aa88aa88ffffffffffffffffcccccccccccccccccccccccccccccccccccccccc00000000
  | 1, 13 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaafffffffff000fffff000000000000000000088880000888800008888000088880000fff0f0f0fff0f0f00000000000000000ffffffff00000000ffaaffaa00000000fefe0000fefe0000fefe0000fefe0000f555f555f555f555f555f555f555f55550005000500050005000500050005000
  | 1, 14 => 0xccccccccccccccccc888c888c888c888f080f080f080f080f080f080f080f080ffffffffffccffcc000000000000000003333333033333330333333303333333fcfcfcfcf0f0f0f00000000000000000ff33ff33ff33ff330000000000000000ffffffffffffffff0555055505550555fffffffffffff0000000000000000000
  | 1, 15 => 0xffff0000ffff0000ffff000000000000abbbabbbabbbabbbabbbabbbabbbabbb0000000000000000ffffff00ffffff00fffffcccfffffccc000000000000000000000000000000005555ffff5555ffff33333333222222223333333322222222ffffffffffffff0000000000000000000000000000000000fcccfcccfcccfccc
  | 2, 0 => 0xf333f333f333f33300000000000000000000faaa0000faaa0000faaa0000faaaf000f000f0000000f000f000f0000000faaafaaafaaafaaafaaafaaaaaaaaaaaf888f88800000000f888f88800000000f0fff0fff0fff0ff0000000000000000ffff0000ffff5555ffff0000ffff555500000000333333330000000033333333
  | 2, 1 => 0xdddddddddddddddddddddddddddddddd44444444444444444444444444444444aaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaaaaaa8888aaaaaaaaaaaa8888aaaabbbbaaaabbbbaaaabbbbaaaabbbbfeeefeeefeeefeee0000000000000000feeefeee00000000feeefeee00000000ffffffffffffffff0fff00000fff0000
  | 2, 2 => 0xfffffaaafffffaaa00000000000000000555ffff0555ffff0555ffff0555ffffffff0000fccc0000ffff0000fccc0000ffffffcc00000000ffffffcc00000000ff00ff0000000000ff00ff000000000000000000ffccffcc00000000ffccffccffff0000cccc0000ffff0000cccc0000ffffffff03330333ffffffff03330333
  | 2, 3 => 0x555555555555ffff555555555555fffff000c000f000c000f000c000f000c000ffffffffffffffff000f000f000f000fffffffffffffffff00000fff00000ffff000f000f000f000f000f00000000000fcccf000fcccf0000000000000000000ffffffff88888888ffffffff8888888811111111111111111111111111111111
  | 2, 4 => 0xfcccf000fcccf000fcccf000fcccf000ff00ff00ff00ff00f000f000f000f000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000000000000000000033333333333333330000ffff000000000000ffff00000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaafafafafafafafafafafafafafafafafa
  | 2, 5 => 0xffffffffffffaaaaffffffffffffaaaafffffffffffffffff0f0f0f0f0f0f0f0ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaa00000000000000000303030303030303030303030303030300000000aaaaaaaa00000000aaaaaaaaf0c0f0c0f000f000f0c0f0c0f000f000fafa0000fafa0000fafa0000fafa0000
  | 2, 6 => 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc80000aaaa0000aaaa0000aaaa0000aaaa0f000f000f000f000f000f000f000f000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f00000f0f00000f0f00000f0f00000fcfcfcfcccccccccfcfcfcfcccccccccffccffccffccffccffccffccffccffcca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 2, 7 => 0xfffff0f0ffff0000fffff0f0ffff0000ffff0000ffff0000f0000000f0000000ff88ff88ff88ff88ff88ff88ff88ff88ff000000ff000000ff000000ff000000fff0fff0fff0fff0fff0fff0fff0fff0ffffffff00000000f0f0f0f000000000fc00fc00fc00fc00fc00fc00fc00fc00ee00ee00ee00ee00ee00ee00ee00ee00
  | 2, 8 => 0xf0f0f0f0f000f000f0f0f0f0f000f000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0fff0fff0fff0fff0fff0fff0fff0ffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c033333333333300003333333333330000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffff00330033ffffffff00330033f0f0f0f0f0f0f000f0f0f0f0f0f0f000
  | 2, 9 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffff00ffffff00ffffff00ffffff00000000ff000000ff000000ff000000ffffffffffff00ff00ffffffffff00ff00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ff0fff0fff0fff0fff0fff0fff0fff0fff00ff00ff00ff00cc00cc00cc00cc0000f000f000f000f000f000f000f000f0
  | 2, 10 => 0xfffff00000000000fffff00000000000fffffffff0f0f0f0fffffffff0f0f0f0fffffcfcfffffcfcfffffcfcfffffcfcf0f0f000f0f0f000f0f0f000f0f0f000fffff0f0fffff0f0fffff0f0fffff0f00000ff000000ff000000ff000000ff00ffffaaaa00000000ffffaaaa00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 2, 11 => 0xff55ff55ff55ff55ff55ff55ff55ff55aaaa8888aaaa0000aaaa8888aaaa0000f0f0f000f000f000f0f0f000f000f000f0f0f0f0f0f00000f0f0f0f0f0f00000aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00ff00f000ff00f000ff00f000ff00f000fafafafa00000000fafafafa00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 2, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000fc00f000fc00f000fc00f000fc00f000cccc8888cccc8888cccc8888cccc8888fffffffffaaafaaafffffffffaaafaaaff00ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffcccc0000cccc0000f500f500f500f500f500f500f500f500fff0fff000000000fff0fff000000000
  | 2, 13 => 0xfffffffff0f0f0f000ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffffffaaffaaffaaffaafa00fa00fa00fa00fa00fa00fa00fa00ff00ff00aa00aa00ff00ff00aa00aa00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffff5555ffff5555ffff5555ffff5555
  | 2, 14 => 0xffccffccffccffccaaaaaaaaaa88aa88aaaaaaaaaa88aa88ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00cc00ff00cc00fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffffffffaaaaaaaaaaaaaaaaffffffff00000000cccccccc00000000ff0fff0fff0fff0f0000000000000000
  | 2, 15 => 0xf000f00000000000f000f00055554444555544445555444455554444000000000000000033333333ffffffff0000cccc0000cccc0000cccc0000ccccff00ff00f000f000ff00ff00f000f00005050505050505050505050505050505fffffffffffffffff0f00000f0f00000ffffffffffffffff5555555555555555
  | 3, 0 => 0xccccccccddddddddccccccccddddddddffffffff55555555ffffffff55555555fafaf0f0fafaf0f0fafaf0f0fafaf0f0aaaaaaaaaaaaaaaaaaaaaaaa00000000fffffffffffffffff000f000f000f0000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fff00ff00f000f0000000000000000000fffff000ffff0000fffff000ffff0000
  | 3, 1 => 0xff00ff00ff00ff000f000f000f000f00fffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00fe00fe00fe00fe00fe00fe00fe00fe0000cc00cc00cc00cc00cc00cc00cc00cc5555000055550000555500005555000033ff33ff33ff33ff33ff33ff33ff33ffffffffffffffffffffffccccffffcccc
  | 3, 2 => 0x2222222222222222222222222222222200005555000055550000555500005555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffaaaaffff0000ffffaaaaffff0000fffff0f000000000fffff0f000000000bbbb0000bbbb0000bbbb0000bbbb0000
  | 3, 3 => 0xaaffaaffaaffaaffaaffaaffaaffaafff0faf0faf0faf0faf0faf0faf0faf0faaaaaaaaaaaaaaaaaaaaa0000aaaa000080808080808080808080808080808080ff00ff00ff00ff00aa000000aa000000aaaaaaaaaaaaaaaaa000a000a000a000ffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffffffffffffcccfcccfcccfccc
  | 3, 4 => 0x8000800080008000800080008000800000ff00f000ff00f000ff00f000ff00f0ffffffffffffff00ffffffffffffff00fffffffffffffffff000f00000000000fcccfcccccccccccfcccfcccccccccccffffa000ffffa000ffffa000ffffa0008888888800000000888888880000000055005500550055005500550055005500
  | 3, 5 => 0xffffffffffffffff0033003300330033ccccccccccccccccc0c0c0c0c0c0c0c0afffafffafffafffafffafffafffafffaaaaaaaaa000a000aaaaaaaaa000a000fafaf0f0fafaf0f0aaaa0000aaaa0000fffffffffffffffffffffffff000f000ff0cff0cff0cff0cff0cff0cff0cff0cccccccccccccccccc8c8c8c8c8c8c8c8
  | 3, 6 => 0xf0000000f0000000f0000000f0000000fcfc0000fcfc0000fcfc0000fcfcaaaaaa88aaaaaa88aaaaaa88aaaaaa88c8c8c8c888888888c8c8c8c88888888800ff00ff00ff00ff0fff0fff0fff0fffffffffffffffffff0c0c0c0c0c0c0c0c0000f0f00000f0f00000f0f00000f0f0eccceccceccceccceccceccceccceccc
  | 3, 7 => 0x33330000333300003333000033330fff0fff000000000fff0fff00000000ffffffffffffffffcc00cc00cc00cc00f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffffffffffffffff0f000f000f000f00fffffff0fffffff0fffffff0fffffff0f800f800f800f800f800f800f800f800ffccff00ffccff00ffccff00ffccff00
  | 3, 8 => 0xffffff00ff00ff00ffffff00ff00ff005555777755557777555577775555777700000000ffffcccc00000000ffffcccc00fc00fc00fc00fc00fc00fc00fc00fceeeeeeeecccccccceeeeeeeeccccccccfffffaaafffffaaafffffaaafffffaaa000000000000000000ff00ff00ff00ffffffffffffffffff8888888888888888
  | 3, 9 => 0xfffff000f000f000fffff000f000f000fcccfcccf000f000fcccfcccf000f000aaaaa000aaaaa000aaaaa000aaaaa000fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff0055555555000000005555555500000000ffffc000ffffc000ffffc000ffffc000ff00ff00ff00ff00ff000000ff000000
  | 3, 10 => 0xffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeef0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffffffffffffff3333333333333333f300f300f300f300f300f300f300f300000000000fff0fff000000000fff0fffaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffffffffffff000fffffffffffff000
  | 3, 11 => 0xff00ff00ff00ff00fc00fc00fc00fc00f333f333f333f333f333f333f333f333ffffffffffffffff0a0a0a0a0a0a0a0a00000f0f00000f0f00000f0f00000f0fcccccccccccccccc88888888888888880f0f0f0f0f0f0f0f0f000f000f000f00fffffffffffffffffff0fff0fff0fff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0
  | 3, 12 => 0xfeeefeeefeeefeeefeeefeeefeeefeeefffafffafffafffafffafffafffafffaf0f0f0f0f0f0f0f0f0fff0fff0fff0ff55ff55ff55ff55ff55ff55ff55ff55ffffffffff00000000aaaaaaaa00000000ff00cc00ff00cc00ff00cc00ff00cc0000000000000000000fff0fff0fff0fff00000000cccccccc00000000cccccccc
  | 3, 13 => 0xff0fff0fff00ff00ff0fff0fff00ff0000000000000000000000ffff0000fffff0c0f0c0f0c0f0c00000000000000000eeeeeeee00000000eeeeeeee00000000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffffffffffffffffffffffffccccccccffffffff0fff0fffffffffff0fff0fffffffffffffffffffa000a000a000a000
  | 3, 14 => 0xaa00aa00aa00aa00aa00aa00aa00aaffffaa00ffffaa00ffffaa00ffffaa00ffeeffeeffeeffeeffeeffeeffeeffeef000a000f000a000f000a000f000a000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0000f000f000f000f000f000f000f000ff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f000f000f000f000
  | 3, 15 => 0xcccccccccc00cc00cccccccccc00cc00ff33ff33ff33ff33ff33ff33ff33ff33f0f0f0f0f0f0f0f0f0f00000f0f00000aaaaaaaaaaaaaaaa8888888888888888ccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafaaaaaaaaafafafafaaaaaaaaa
  | 4, 0 => 0xf0f0f0f000000000f0f0f0f00000000000000005555555555555555fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fafafafafafafafafafafafafafafafaffffcfffcfffcfffcfffcfffcfffcfffc
  | 4, 1 => 0xffffffffffffffffffffaaaaffffaaaaffffccccccccccccffffccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaa88888888aaaaaaaa88888888ffffffffff000000ffffffffff000000ffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffccffccff00ff00ffccffccff00ff00
  | 4, 2 => 0xfffffffffff0fff0fffffffffff0fff0cccccccccccccccccccc0000cccc0000ff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f0aaaaaaaaaaaaaaaaaa00aa00aa00aa0000000000000000000f0f0f0f0f0f0f0feeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffaaffffffaaffffffaaffffffaa
  | 4, 3 => 0xff00ff0000000000ff00ff00000000ffffffffffffffffff00ff0000000000ffffffffffffffffffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x24020200740180200405400c0201000400c02004004
  | 5, 0, 0 => 0x38220082101d40e0302002c1f50641e0080b0014110080b0140750641d0080b00141900c0202c0050380c0081a07141b030020680750640602c0006141100817020075058150080b0014140080b00007504c120080b01d4110081003c0750380c0340001d40c0080b028075
  | 5, 0, 1 => 0xc8020040501d4030c4300040050640202c000bd4190180202c005064020b80b00140c0b40b0000750b00c0082b0014190a80202c0050380c0002901d40c0a00202c075064060080b01540c008270000750380c0082601d40e03002094075090150080b0154060080b000235
  | 5, 0, 2 => 0x90080b00007506c360080801d4190180202c355038340080b00141b00c0202c005024310c00801d40e0cc02014075018310c00101540e04c02068075
  | 6, 0, 0 => 0x380c0080b0004a60380c008490000760380c008001200760380c0080b0ac0060380c008471180760380c1140b0000760380c1100b0000760380c0f00010c0760380c1080202c0061044002c000fc0760380c0080b0d43e60383d0080b0000760380c0f03b0000760380202c000e80760303902c000600760e00c0dc0202c006
  | 6, 0, 1 => 0x640e0cc020000760380200046160076064060c4300040060380c0080b15c0760380c008001185660380c02c00060556038540080b0000760380c0080b0005360300202c000fc5260440c02c00060076038510080b1400760380c13c000600760384e02c000600760380c0080b0d44d60380c0c04c0000760380c0080b0d44b6
  | 6, 0, 2 => 0x380c0080b0006360380c00862000076030610080b0d40760440202c00160076038600080b0000760c8310c0010140760380c000460605f603836008100d40760380c02c350605960385e008001740760380c0080b0000760305c0080b0000760385b0880202c0760e40202c001600760380c0080b0005a6038510080b000596
  | 6, 0, 3 => 0x3802000461605f60380c0080b1bc0760380202c001b80760380c0081a1b40760380c02c000606c60380202c351605960386b0080b0005960380c0080b0d46a603836008100006960380c008680d40760386702c000600760380c0cc020d40760380c0080b0006660380c1940b00059606c0c00804000076038640080b000076
  | 6, 0, 4 => 0x380c1e40b0005960380c0a80202c0060380c008680006960380c0cc020006960387802c00060076038770080b0000760380c02c001d8076038360300211c076064320080b0d40760380c0080b000756030740080b0000760900c1cc0202c0060380c0080b0007260300202c001c4076030610080b0006960380c0080b000706
  | 6, 0, 5 => 0x30810080b0005660380c02c800600760380c1fc00060076064060c40202c006064320080b0006960307e0c00b0000760380c1f40202c0060380c0080b07035606c0c0080b0d40761f00c0080b0000760380c008001184d60380c16c02084076038021000b0140760e00e1ec0202c0060300202c001e83f6030120080b05c076
  | 6, 0, 6 => 0x380c0080b0008e60380c0080b0d48d60388c0080b0d40760380c0088b0000760380c0080b2280760380c0080b0d489606c0c0080b0006960380c0080b22000604c0202c870000760380c0080b0008660e00e0300202c4760380c02c000608560380c0080b210076038830080b0000760e00e0300b000186038820080b000076
  | 6, 0, 7 => 0x38960080b0000760380202c001608560d811008100000760380c0080b0009560380c0082e02c0060380c2500b0000760380c00801000076038930080b05c5f60380202c80160076038021fc0016007606c130080b0000760380c0f0920000760380c0800b1b46962440c0080024007603061008001180760380c0080b23c076
  | 6, 0, 8 => 0x380c0081a2800760380c0089f0000860300202c000fc9e60380c0080b0146960380c0180202c0060380c0080b0001f60380c008980206960380c0080b0009d60389c0080b0000760380c0080b26c076038820080b0005f60380c0080b14007603802000461605962680c02c990600760380304c0202c0060380c0089825c076
  | 6, 0, 9 => 0x2680202c9916007606c0c00800118076064310c0ad02c0060380c008002b00760380c0080b2ac0760380c008aa2000760380c0080b000a960380c008a80000760380c29c0202c0060380202c0f1600760380c0c00b2980762940c2900b000a360380c02c00060a260380202c00284076038670080b0004b603002000460fc076
  | 6, 0, 10 => 0x380c0080b2c80760380c0088711c0760380202c00160a26038510080b0006960380c008b10200760380c194920000760380c0080b0002f60380c008b00200760380c0806d1180760380c02c351e81860380202c002bc076064060c43002c3560380c008ae0200760380c0081a00007602c00060580fc0760380c00800070466
  | 6, 0, 11 => 0x38820080b0005960380c0080b0d4b96038022e0001600760380c008b70200762680c00801000076038b602c002d40760301202c000600760384002c002d0076038b30080b0000760380c00805118076038930080b05c5960386b0080b0d40760380c16c0b06007603002000460fc5f60383c208920000762680c00887020076
  | 6, 0, 12 => 0x480202c001600760380c0080b3000760300202c002fc07606c0c0080b264076038be0300202c006030022f4000fc0760380c0080b0005260580c0080b0000760385b0080b1600760380c2f0aa2000760386b0080b000696038bb0080b0000760e00e0d8020400060380c0081a0005f619c0202c000fc0762e80c00887000076
  | 6, 0, 13 => 0x380c1080202c356038360081003c0760380c008c7020076030c6008010000760380c00801000596038023140b0000760380c0080b000c460380c0080b30c0760380c0d4460600760380c00804000076038c20080b0000760382019c0b1b40760380c0f0920005960e00e030021a00060380c02c6d3040760e00e03033008006
  | 6, 0, 14 => 0x380c0081a0005960380c0080b000cd60e00e0302002c6d6038020d4461600760e01b0300202c0060386b008001180760300202c00330076064060c00b000cb60300202c000fc856030370080b11c076030023280b0000760e0190c80202c006038411000b0005f60380c0080b1405960380c0080b3240760380c0080b000c86
  | 6, 0, 15 => 0x38130800202c0760380c358003540760380c008d402007634c0e0300202c006030d20080b000076204510080b000076024310c00b0000760380202c003440763400c0080b0000760e00e0300202c05606c360c4300200760e00e03002260086030120080b0004b60380c33c0b0001860380c0080b0007a60380c00800338076
  | 6, 1, 0 => 0x38130080b0005f60380c374020000760300202c993700760380c02c00060a360e00e0300b0d4186038820080b0d4076064060080b0000760380c36c0b00018603802100010000760380c3680202c0060387b02c000600760380c02c00060d960380233c0b0005860380c0080b000d8635c0c0080b000076038411000b000596
  | 6, 1, 1 => 0x380c2b40202c0060380c0080b0005560380202c00160a36030310c00b0280760380c0084f0000760380b000181600760e00e0080b0d45860e00e1ac0202c0060380c0080b000e36038db0080b0005860b00c008870d40760380c0080b3880760380c008e1380006038150080b000df60380c02c470600760380c3780b000076
  | 6, 1, 2 => 0x380c0080b000ec60380c0080b140696030390080b0005f6030eb0080b0000760380c008e111c076038ea0080b0000760380c3a40b3a0076038e70080b0000760380c0080b000e660380c0080b000e560380c0180202c3560900c0080b0140760380c0080b200b960380c0086f1180760380202c471600763900c0080b000076
  | 6, 1, 3 => 0x380c008003d00760380c0080b11c3e6038780080b0000760380c008bd0000760380c0080b000f360380c0080b000f260380c0080b000f160380c0080b000f060380c02c000603e6038130080b0005960380c0080b3bc0760380c0080b0d4ee60380c0080b0006c60380b000181605f6038820080011807603836008003b4076
  | 6, 1, 4 => 0x380c3e00202c0060380c008f70000760380c3d80b0005f61ec0202c000fc0760380202c001604b6044310c01003c0760380c0080b000856038670080b0005f60380c0080b000f560e00e0300202c00606c0c0080b0200760380c0087f0000760380202c001603e606c360080b000076038411000b0d40760e00e00800118586
  | 6, 1, 5 => 0x380c02c00070186038fd0300202c0060300202c470fc0760380c0080b000fc60e00e24c0202c1760300202c000fca360380c0087f0005f60380c0080b000fb60643202c00060076030023280b0d40760380c00800118ee60380c0f00227c0060380c008003e80760380b0001816059603836208020000760380c0080b000f96
  | 6, 1, 6 => 0x38780080b0005960380c02c050600760380c260080600760380c02c000608d60380c0080b001026039010080b00007603878008010000760380c0080b0d47a6030810080b1400760300221c00400076038670080b000596064ff0080b0000760080b000580fc07603841100001180760380c0080b3f80760e00e2080202c006
  | 6, 1, 7 => 0x440c00800020076064110080b000076000190180202c0050380202c004180760380202c0516007603802260081600760380202c002345860080b000580fc5f60380c0087f0005960380c4140b0005960380c4100202c076050310c00b000076031030080b000076038130080b0d40760382002c6d1600760380c16c0202c076
  | 6, 1, 8 => 0x80b000580fc59606c150080b0000760380202c9f0005860e00e1044002c0060380b0007a060586031090080b0000760440c0080b0d40760380b0d4181600760380c02c000610860380c0800b1b44b6038510080b0005662680c0080b2645960380c0080b0010760380c008351180760380c00821000076044310c017020076
  | 6, 1, 9 => 0x380c0090f4380760380c02c000604a60380c0080b4340760302002c6d0fc0760641d0c43002c0060dc820080b0000760380c0080b4300760380c16c0202c596038670080b0d40760380c008cf02c0060380c0080b42c0760c80202c0008c076064240540202c0060380c0080b0010a60900c008010000760380c008351185f6
  | 6, 1, 10 => 0x38360080100007603867008001180760e00e04c0202c006038130087f0000760380202c001600760380c008351185960300202c0044807603111008870000764400c0080b000076044310c00b0140760380c02c00060076064320080b0140760300202c050fc0760380c0087f0d4076030120081a0000760380011818160076
  | 6, 1, 11 => 0x380c0180b0001860380c0f09211c0760380202c004580760e00e02c00060586030310c027000076039150080b0000760080b0d4580fc0760380c0c4300980760380c0c430094076090150c43002c0560380c0080b0d4a264500c0080b000076031130080b0140760389302c170600760380c02c000605f6018310c00b000236
  | 6, 1, 12 => 0x380c0080b0011d60380c02c001e81860e00202c001603f60380c02c350600760380c0080b0011c60380c008980200760380c008cf02c3562940c46c0b00007606c0c0800202c0760e00e030021fc0060380c0080b0011a60380c0080b0001c64640c008870000760380c008084600760380c0080b0011760b00221c00160076
  | 6, 1, 13 => 0xe00e030020d44660380c008980205960380c00801014076064310c00b0002f60380c0f11e0000760380c0080b001086064320080b000596
  | 7, 0, 0 => 0xe00e0c5280c00b001c0c0c40b000180fc0770380c49c0202c0001dc0c0c12602c000fc077039250c00b0012401dc0e0300202c0048c0770380c0080b0012201dc9a030310080b264077039210300202c0001dc0e054310c00b0140770380c4800202c0001dc0e0c43002c00160b970000e030420080b00180e030310c00b4300770380c008a402c00165c0e030310c00b47c077
  | 7, 0, 1 => 0x380c4c40202c00165c0e0c5280c00b0008570300202c004c03f01dd2f0380c0080b0000770380c0c0020004617dc0c0c4810c00b0d40770380c4b8020004601dc0e0312d0080b0012c70e00e0300202c00161c0e030310c0001189e70380c0080b0012b01dca50300202c000fc077030310c00b0001c0fdc0e0300202c004a80770380c0c52902c0001dc0e030300080b0d4597
  | 7, 0, 2 => 0x380202c000205801dc0e0c43002c001612c70380c0c4304dc0001dc0e0300202c004d8077038780c43002c3501dc000380c0080b0005362940c0c4a402c0001dc380380c0c40b0013570380c0c43002d0d01dc0e030311080b001347030390c4300004601dc0e031330080b0d40770380c02c920001801dc0e030200080b0006970380c0c0001185332dc0e031320080b000077
  | 7, 0, 3 => 0x380c3180202c00165c0e1040c0080b0d40770380c0080b0003517dc380380c0080b21c0070380c0c000118cb01dc0e0313c008001180770380c0c00b000cb279c0003802000461600760e00e030312f00b001c0e0313b008001180770380c4e80202c0001dc0e030312f00b2000770380c4e40b0013401dc0e030024e00b0000770380c0c43043d0e01dc0e030310080b000a27
  | 7, 0, 4 => 0x5040c0c43002c0001dc310080b000580fc0770380c0c54002c0001dc0e03002384000200770393f0300202c0001dc0e0c53c0c00b014077030310c0980203f01dc0e0303102c004d0537030312043002c001a5c0c0c43002c002343f70440c0c4300004601dc0e030024f80b0000770380c4f40202c0001dc000380c0080b000076038670c00202c0001dc0c0e43002c0032c077
  | 7, 0, 5 => 0x30310c00b0143f01dc0e03002000a0118077038311083002c00161c0e4940c0080b0000770380c0c4301fc3501dc0e0c400119341600770380c0c00b0014817dc0e0303151c0b0005f70380c4b40202ca001dc0e1ac315180b0000770380c4cc0202c001a5c0e0314502c3532c0770e00e0300202d44001c0e0309802c000600770380c0c4300014301dc0e030310c142020077
  | 7, 0, 6 => 0x380c0c4022e00001dc0e031200080b0005f7031110c43021c0001dc0e0080b24800160077038150080b0001701dc0e031390c00b0005670380c0080b0014d01dd4c0380c0080b000527030810c00202c0001dc0e0300202c0052c077038780c43002c001a5c0e0300202c001e80770380c0c40b00134169c0c5280b001340fc077064320c43002c0501dc0e0300202d49000077
  | 7, 0, 7 => 0x380b0013432c5801dc0e5440c0080b0000770380c0c00b000cb155c0e030310c00b11c077038410300202c001a5c0e0300202c00490077038780c00202c0001dca5030313180b0000770440c0c00b000cb01dc0e031500080b0000770394f1440202c0001dc0e5380c0080b0d4077030310c00b0011201dc0e0303102c004d00770380c0c43002c35215c0e4e43002c00160077
  | 7, 0, 8 => 0x380c0c40b000634d1d56030313180b000d970380c0c43002c801a5c0e030310c07f0006972940c44c0202c0001dc0e5540c0080b0000770380c5140b000cb1a5c0e0303116c0202c077038360303c0080001dc380380c0080b0006d706c0c0c43002c0501dc0e030022a8000200770380c0c80b0001801dc380380c0c55402c007039530300202c00165c0e0080b00058548077
  | 7, 0, 9 => 0x380c0c43002d5b01dc0e0315a0c00b0d40770380c0c0021fc0001dc0e030300004632c5f70394e0300202c001a5c0e0303153d440005670387b0c43002c0017dc0e0302000800118077038022600b0005801dc38030315643002c0070b00e0300b0001801dc0e030023840b0d40770380c5600202c0001dc0e2d80c0080b000077039570300202c0001dc0e030e90080b0d4077
  | 7, 0, 10 => 0x380c5700202c0001dc0e0314502c005200770380c0c00202c00215c0e1e0310c00b5780770380c0c55d02c0001dc0e031590080b0000770e00e031130080b001c0e0d8310c001000077030315643002c00215c311443002c000fc077038150080b0400001dc0c0c4120080b0000770e00e04c310c00b001c0e04c310c07f0000770380c0c55c02c001a5c0e0c54f51000160077
  | 7, 0, 11 => 0x380c58c3002c0001dc0e0300202d620000770303144c3002c0501dc0e031610c00b0d4077039311ec302a80001dc0e0c5280c0b80000770380c5280b0008d4d1c0e030310c000118f270380c3fc0202c0001dc110c43002c0005c0770000e24c0202c1701d80e03002000462400771846b0c43002c0001dc0e031600080b0000770380c57c0202c0001dc0c0080b000170fc077
  | 7, 0, 12 => 0x380c0080b00035165c0e24c3102c174d00770380c0c56702c0001dc0e031660c00b0000770394e4f00b0013401dc000e00e0300b0001860000e2080202c0001d80e0300202d650000775300e0300202c3501dc0e030310c00b0d4a270380c02c001181801dc2c0380202c001600775900e0300202c0001dc000300202c000fc696038780c4300004601dc380380c0f00202c007
  | 7, 0, 13 => 0x1ac310c00b0003f01dc0c0c40b001340fc6970300202c100003f01dc0e0300202caa0006970380c0c4020d44601dc0e0300202c003a00770380c0c00b0016e01dc0e1040c008001180770380c5b40202c0001dc0e0316c0c00b0000770380c4b40202c0017dc0c2043002c0032c0770380c5ac0202c0001dc9a030310c00b2646970380c0c56a0016901dc0e5a00c0080b000077
  | 7, 0, 14 => 0x380c0080b0d4cb01dc0e030310c000118857038930080b0005801dc0c0080b001340fc0770380c02d720001801dc0e0300202d710000770380c5280b001345c1d6f0380c0c43002c007038830c40b0013401dc0e030310c0801180770380c4c4aa0013401dc9a04c310c00b2640770900c0080b0003f01dc310c00b0d4580fc077038780c00b000cb01dd560c4c602c00160077
  | 7, 0, 15 => 0xe030020040001d80e030310c00b5d80770380c5d40b0001801dc0e0303002c8032c0770640e0300202c0001dc0e030301fc0032c0770380c0c4301a0004b1c0e031740c00b0000770380c4a00202c0001dc000e00e0080b0005860380c0080b000c101dc0e031730080b0000770e00e0313b0080b001c0e0080b000461600772680e0300202c3501dc000380c0f092000076
  | 7, 1, 0 => 0x380c0080b000cb1a5c0e03031004004d00770380c568300004601dc0e030310c0b80006970e00e0c40b00134161d190380c0080b0000770380c008e10004601dc0e031790080b0000770380c0080b5e03501dc0e0303002c0032c8570000e0300202c5001d80e0312d0c00b2806970380c5dc310c00b001c0e030022900b0d40770c43002c001603f1a5c0e080670080b000077
  | 7, 1, 1 => 0x2680c0c4302644601dc0e030310c00b5f80775300c44d4702c0001dc0e03030008b80000770380c0c43002c005f5c0e0080b000585f00770380c5ec3002c0001dc0e0080b5c8001600770380c0c40b4c17a01dc0e0316c0c00b0005f72680e0300202c001a5c0003002000460fc07603031564302e00001dc0e0440c0080b0000770380c4c40202c3501dc000380c0180202c006
  | 7, 1, 2 => 0x3031000464d03f01dc0e030300080b0d46970380c008aa0004601dc0e0303102c006080770b0310c0870005801dc0e030060c40b0013470380202c000605801dc0e03031008cf02c007039750080b0005801dc0e0317b0c00b0018172680e04c0202c0001dc0e030310c0682800770380c008a402c001a5c0e0c54502c00160077039800300202c0001dc0e0300202c005fc077
  | 7, 1, 3 => 0x380c0080b0009917dc0e0303c00887000077031390c00b0003f01dc9a0303002c9932c0770380c0c43061c0001dc000380c0081a0000760300202c920003f01dd860380c0080b0000770380c0080b0014801dc0e030315180b0005f70380c0080b0008d4d1c0e0d80c02c000600770380c6140202c0001dc0e0300202c002000770380c0080b0018401dc0e0318302c00060077
  | 7, 1, 4 => 0x380c4ec0202c00289c0e0300b000183540770380c0c4300211801dc0e6380c0080b0000770380c0f0025100001dc0e030310c0680000776340e0300202c0001dc000380c0080b000ee60380c6303002c0001dc0e0300202c0062c077038310c00b1405801dc0e5a0310c00b6280770380c4c4300018901dc0e0300243c0b0d40770640e0300202c0017dc0e6200c0080b000077
  | 7, 1, 5 => 0x39920300202c0001dc38038780c43002c007039910300202c0001dc0e1ec310080b0000770380c0080b0000f01dc0e0c430640001180770303153d440003f01dc0e030310080b000d97038360080b0005801dc0e0317b0c00b0005f7039830080b0005801dc0e030025080b0000770380c0c40b0013463dc0e0312d0c0a01180770380c0c00b000cb289c0e0303151c0b000527
  | 7, 1, 6 => 0xe00e1040c0080b001c0e0300202c006580770380c0c4db0080b001d19030310c0870000770380c0c5950019401dc00038411000b0000760380c0091e02c0001dc192680c0080b0000770380c0c4300d4461a5c0e0303164c0b0000772680c0080b0009901dc0e030314800b4c00770900e0540c0080b001c3002c0032c580fc077039920c43002c1701dc9a0380c00800118077
  | 7, 1, 7 => 0xe00e030310c00b201c380380c0c4301fc0070380c0c00b000cb409c380380c5140b000cb7039204a00202c0001dc0e030310080b000a370380c6600202c0001dc19030022900b0000770380c008001199701dca50380c0080b0000770380c0c40b0001801dc0e030302e00032c0770e00e030310080b0d5c0e54c0c0080b000697038310c00b05d9601dc0e0300229000118077
  | 7, 1, 8 => 0x380c0c43002d72675c190380c008010000770380c074310c00b001c0e0303c02c920000770e00e5380c0080b001c2c0300202c870000770000e0300202c0014980e030310080b11c0770380c02c002353432dc0e0300202c006700770380c4c4020004601dc0e030310c00b0019b70380c0080b0019a01dc0e0303002c3532c697039990300202c0001dc0e0300202c004c0077
  | 7, 1, 9 => 0x380c0c40b00134149c0e030310080b0005670380c0c43002c00235c0e230310c00b0000776940e0300202c0001dc190c8310c00b0005f70380c0090502c0001dc0e030026900b0000770380c0f0302a80001dc0e031a30080b000077039a20300202c0001dc0e0300202c006840770380c0080b001a001dc0e0300202c010000770380c0080b67c0001dc0e0319e02c0032c077
  | 7, 1, 10 => 0x380c6a43002c0001dc0c0080b000460fc0770380c0c4306a00001dc0e0314a02c004d00770000e4a00202c0001d80e030310c00b0140770380c0080b1b40801dd560380c02c000600770380c0080b001a701dc19030c60080b0000770640e0300202c00165c0e0303002c00698077038310080b0005801dc0e0300202c002645970380c0c00b0d54801dc0e030310c098020077
  | 7, 1, 11 => 0x380c0c43002c006bdc0e0300202dae000077038130c43002c0801dc0e0305b0080b0000770380c02c000605801dc382680c0c43002c9972680c0c4301fc9901dc0e0300202dad0000770380c0c40b0001817dc0e0300202c006b0077038150c4300040001dc0e145390c00b0000770380c0c43002c006addaa0380c0080b0000770380c0080b0004301dc0e0300202c3b000077
  | 7, 1, 12 => 0x380c53c0202c5001dd560380202c001600770380c0c43002db501dc0e030310c1b40000770380c0c035118cb01dc0c0080b5c8000fc0770380c51c0202c0001dc0e1ec310c00b0d40770380c0080b0680001dc0e0303002c006cc0770380c0c43002c006c9c0e0300202c006c40770380c009b002c0001dc0e0300246c0b0000770380c0c00b001481a5c0e0c43002c00160527
  | 7, 1, 13 => 0x380c0c43002c006edc000380c0080b0007a6090780c43002c0001dc0e6e80c0080b000077038310080b0005817dc0e0300b510000600770380c0c4302600817dc0e030310c0db02c3570380c6e43002c0001dc000380c0080b0d4076030200480202c0001dc0e031b80080b0000770380202c00161b701dc0e0c43002c006d80770380c02c870001801dc0e0316c0080b000077
  | 7, 1, 14 => 0x380c0c00202c00365c0e030670080b0000770380c5180b000a001dc0e0080b000580fc077030310c00b1403f01dca5030022900b0000770380c0080b6f40001dc0e0c40b001351600770380c0c5bc02c0001dc0e1ec310c00b0006970380c0c40202c000f9c0c0c430004000fc0770e00e0312d0c00b281c0e030310c00b0145f70e0310c00b000580fdc0e030310783002c007
  | 7, 1, 15 => 0x38780300202c0001dc0c0c55902c004d00770d80c0080b0003f01dc0e0c43002c351600770380c0c0db0080b001c380380c008a402c0070000e04c0202c0001d80e03002000351180770380c0c43002c00475c0e0c430040006fc0770000c5640202c0001d80e0300202c006f80770e09a0380c0080b001c0e1ec300080b0000772680e030021fc0001dc380380c0080b000cb7
  | 7, 2, 0 => 0x380c0480202c0001dc0e0300270c0b000077038315500b0005801dc0e7080c0080b0000770380c0080b00130165c0e0300202c0005c5f70380c51c0b000cb01dc0e0315f0080b0d40772940e0300202c00165c0e0300202c004d00770380c0c40b00018165c380380c4c40202c0070380c44c0b0001801dc000380c0080b0d45f60380c0080b001c101dc0e0300202c00700077
  | 7, 2, 1 => 0x380c7200202c0001dc0e71c0c0080b0000770380c0080b0000801dc0e0316c0c00b0d40770900e030023840b001c0e1ec310c000118077039680300202c3501dc0e0540c02c000600770380c0c43000046365c0e030310c0010140770380c0c00b00055521c0e0303c02c000600770380c0c43002dc601dc0e0300202c00460077030310c00b001c501dc0e0303002c00710077
  | 7, 2, 2 => 0x383c0080b0005801dc0e7300c0080b0000770380c0080b001ca01dc190c8310080b0000770380c3580b0001801dc0e031cb0080b0000770380c0c00b0001817dc380380c0c4300d4467038310c00b0d45817dc0e0300202c006280776180c0c43002dca01dc0e7240c0080b000077038310080b00058165c0e0300202c353a00770380c0f00202c4701dc0e44c0202c00160077
  | 7, 2, 3 => 0x30310c00b0003f149c0e0303c008e1000077039cf0300202c0001dc0e030310080b0001c70380c02c004d0cb01dc0e030310c00b0004a70380c7380202c0001dc380380c0c00b0d4cb70380c53d395100001dc190380c0080b0d40770380c0c4301240001dc0e0300202c920000770000e02c000605801d80e0300202c990d40770380c4ec0b0001801dc0e0300202c00734077
  | 7, 2, 4 => 0x383002c0032c5801dc0e031d30c00b0000770393b0080b0005801dc0e0300202c0005c5970380c0080b001d201dc0e0300202c007440775580c0080b0003f01dc0e030022600b0000770380c0080b0000817dc0e0c00b0005332c5870380c0c42002c6d01dc0e0c00202c001605f70000e0300202c3516580e0c430000461600777400e0300202c0001dc0e030310c00b15c077
  | 7, 2, 5 => 0x380c0f00202c000f9dd70380c0080b0000770380202c002805801dc0e0300202c920005f70000e19c0202c0001d80e7580c0080b0000770380c0c40202c0501dc0e030310c00b000637038314812802d3001dc0e030317540b000077044310c00b0005801dd860380c0080b0d40770380c0080b001d401dc0e03031008980200770380c0c40202c00235c380380c0080b000357
  | 7, 2, 6 => 0x380c0080b001db01dc0e0303102c007680770380c008002644601dc0e0800202c001600770380c7640202c0001dc190c8310c00b0d40770380c5283002c00235c0e030022600b0005f70380c0080b00134165c00038780080b000076038310c0001185817dc0e0300202ce00000770380c0c5d802c0001dc0e0300b0013432c5f70b00e0300202c0001dc0e0316c0c000118077
  | 7, 2, 7 => 0x380c0c52002d301a5c2c0380c0080b0005f70380c5283002c005c1c0e0303102c001e81870380c0c40b0008d4d5c000380c0080b0008560380c0080b00008165c0e0c53302c007700770380c0c43002c1c0d5c0e030320080b0005f70380c0c40b0d41801dc0e030304980b0d4077030315500b0003f01dc000380c0087f0000760380c0080b0004601dc0e1040c02c00060077
  | 7, 2, 8 => 0x2680e0300202c0801dc0e0300202c000600770300202c000fde001dc0e0c40202c351600770380c0080b24800165c0e031df0c00b0000770380c0080b001301a5c0e030310c00b0d48d70388c0c43002c3501dc0e030315140b0000775580c0c4c602c0017dc0e031de0080b0000770380c0080b0d5a001dc0e030310c00b0008670380c0c40b00134215c0e0303102c004d1dd7
  | 7, 2, 9 => 0x380c0c00202c00235c0e0314a02c004d06970380c0c43027c00021c000380c0080b000a260380c02c00060b501dc0e030022600b0005970380c7883002c0017dc0e0303153d441400770380c0c4302609701dc0e258310c00b0000770540c0080b0003f01dc0e0300202c007840770009a0300202c9901d80e24c310c00b05c5f70394e4f03002c0017dc0e0c4301fc00160077
  | 7, 2, 10 => 0x380c0080b000d501dc0e0c43002c002bc0770b00e0300202c00165c0e030310c000070467268310c00b2645801dc0e0300202c000605f70380c0080b05c3501dc0e030310c0002b0077064320c00b000cb01dc0e030315140b0005f70380c0c80202c00165c0e0300202c007900770000202c001603f01d80e0c43002c0f1600770380c0080b001e301dc0e0d80c0080b000077
  | 7, 2, 11 => 0x900e0300202c3501dc0e0c402000461600770380c2900b0001801dc9a030310c0870200770380c0c43002cb201dc380640e0300202c0070e00e0300202c00265c0e0c43002c00160a270000e0305b0080b01d80e0303002c00070cb70380c02c00060cb01dc0e030310c0b10200770380c0c43002c000bdc0e030310c0b00200770380c0c5e502c0001dc0e0300b000184d4077
  | 7, 2, 12 => 0x6c0c0c43002c9901dc000380c008351180760380c4f4302a80001dc0e0300202c080d40770386b0c00202c0001dc0e0300202c004d0697038022900b0005801dc0e1ac310c00b0006970380c79c0202c0001dc0e030302600832c0772680c0c4300040001dc0e104150080b0000770380c4c40b0001801dc0e030310080b0000770380c7980202c0001dc0e030310c005118077
  | 7, 2, 13 => 0x7a40e0300b0001801dc0e5393c0080b0000770380c0080b2483501dc38064320c43002c0070380c0080b001e801dc0e1443002c0032c0770380c0080b0009701dc0e0300202c357280770380c008980000801dc410300202c000fc0770380c0080005c4601dc0e030310c0040000775580e0300202c0001dc0e0300202c00060597039310080b0005801dc0e0300202c00438077
  | 7, 2, 14 => 0x380c0080b0008d01dc0e030310c00b0007a70000e0300233c0b0019ea0380c0080b0000770380c0c43002c3501dc0e0314a0c00b0005f7064240300202c0001dc0e030022600b0d40770900e030020004601dc0e0c4300d446160077038360300202c00165c380380c0c40b0001870380c0080b0001c01dc0e0300b0d53432c0770380c0c40b0013501dc0e24c310080b05c077
  | 7, 2, 15 => 0x380c008920004601dc0e0300202deb0000775580c0c4c602c3501dc0e030060c40202c0070380c0c4303500801dc0e0c00b000cb1606970380c0080b2641701dc0e0300b001345200770380c0080b001bf01dc2c0380c0080b0d40770380c0800202c6d01dc380380c0c43002c0570e00e0c40202c00161c380380c0c4302600870380c0c80202c3501dc0e0300202c001605f7
  | 7, 3, 0 => 0x38130c43002c0017dc0e030312f00b001ed70380c02c001e81801dc9a0300202c87000077064060c43002c0001dc0e0080b000584880770380c1083002c0032dc000380c02c00060076039200080b0005801dc000e00e0300202c3560380c368310c00b001c0e030022c40b0000770380c0f00202c0001dc0e030027b00b0000770394e4f03002c3501dc0e24c0c0080b0d4077
  | 7, 3, 1 => 0x380c0c43002c35165c0e030650080b0000770380c0c4301bc4601dc0e031f002c0032c0770000e0300b0001817d80e0300202c001e81870e00e0c43002c35161c0e031ef02c004d00770b00c0c43021c3501dc0e0300202c350600770000e0080b0005801d80e0313b0080b0000770380c0c54502c3501dc0e0300202c001605970380c0080b001ee01dc0e0303002c0014ccb7
  | 7, 3, 2 => 0xe0300b00018165838038310c0001185870380c0f00202c00165c380380c02c004d0cb70640e0300b0001801dc0e0300b000990600770380c0c43002cef01dc000380c0080b0003e60380c0080b001f201dc0e0313b0080b0005f70e00e0300202c00021c0e031830080b0d40770380c008c702c0001dc0e030317c40b0006970380c5140202c0001dc0e030060c43002c357
  | 7, 3, 3 => 0x38130c40202c0001dc380b00e0300202c0070380c009f402c0001dc000380202c001605960380c4ec0202c00165c0e031330080b0005f70e00e030320080b001c0e030023500b0000770640e0080b0005801dc0e0300202c007cc0770380c0c40202c001e9c1b030310c00b0200770380c0c4301fc0001dc1b0d8310c00b0000770e00e030022600b001c0e030310080b0d4077
  | 7, 3, 4 => 0x380c0080b0002301dc0e030060080b0000770e00e0300202c00061c380380c0c54502c007039010c43002c0001dc000380c008980200760380c7d40202c0001dc310c00b000580fc0772940e0300202c0028dc000380c0080b0001c60e00e24c310c00b05dc0e0300202c350fc0770e156030313180b001c0e0300202c35160077000190c80202c0001d80e0300221c00020077
  | 7, 3, 5 => 0x380c02c000201801dc0e0303c008001180770380c0c43033c0b001c320c43002c0008c07706424054310c00b001c11030310c00b0d40770380c0c4300d44601dc000380c02c001e818600019018310c00b0018000380c02c35060076
  | 8, 0, 0 => 0x380c7e4310c00b0000780380c0c43002c000fc5f80380c0c43002c006fc0780380c0c430000081180780b00e030310c00b0d40780380c0c5f80c00b000078030310c00b2a8000fc0780000e031200080b0000770380c0c43002c001b40780380c0c43002c007dc0780380c0c40b000354d0078039f6030310c00b0000780380c0c4302600b0006980380c0c8310c00b0d40780380c0c00b0013432c0780380c0c40202c00060078
  | 8, 0, 1 => 0xe030300004632c0770000e1ec310c00b000077038310c00b000351600780380c0c43002d440005f80380c0c00b0000832c0780380c0c4307f40b0000780380c0c8310c00b0006980380c0c43002c007f00780380c0c43002dfb0000780380c0c52002c004d00780380c0c43002c870005f80380c0c54f0c1440000780380c0c4307e80b0000785300c0c43002c000fc0780380c0c43002c9905c0780380c0c0022600b000078
  | 8, 0, 2 => 0x380c0c4302c40b000078030310c00b000cb0fc0780380c0c43c0c00b0000780380c0c4302c00b0000780000e030310c0db02c00703893030310c00b0d4078000000380c0080b0000760380c0c43002c0078007803836030310080b0000780380c7f8310c0001180780b00e030310c00b0006980380c0c5830080b0000780380c0c8300080b0000780380c0c4307c00b0000780380c0c4302b80b0000780380c0c43002deb000078
  | 8, 0, 3 => 0x5580c0c4303180b0000780380c0c430260001180780380c0c43002c9f0000780380c0c43002e010000780e00e030310c00b0001780380c800310c00b0000782680c0c43002c870000780000e0303102c004d00770380c0c43002dff00007803953030310c00b0004d8038310c00b000584880782680c0c43002c000fc078038314803002c001600780b00e030300080b000078000380380c0c43002c3570380c0c43002c35118078
  | 8, 0, 4 => 0x380c4816c0c00b0000780380c5d4310c00b0d4078000380380c0c00202c0070000e0c43002c001600770380c0c00202c0011807803a04030310c00b0000780380c0c430001d41180780380c4ec310c00b0000780380c0c09802c0032c0780380c0c43002c007b80780380c0c5130c00b0005f880c0e030310c00b0000780380c0c43002c008080780380c0c43002d720d40780380c0c43002c00118698038310c00b000584d8078
  | 8, 0, 5 => 0x380c5d4300080b0000780380c0c5450c00b0000780b00e0303002c0032c0780380c0c00202d720000780000e0303102c004d05f70380c0c83002c0032c0780e00e030310c00b0013480380c0c43002c002800780380c0c43002c0081c0780380c0c43002c00818078000000380c0080b0005f60380c0c6050c00b0000780e00e030310c00b04000803836030310c0000200780380c4b43102c004d00780640e0d8310c00b000078
  | 8, 0, 6 => 0x3836030310c00b0006980000e0300202c002640770380c0c40202c001600780000e030021000b0000778280e0303102c004d00780380c0c43002c007c80780000e0c43002c001605f70380c4ec310c00b0005f80e00e030310c00b0000885580e030310080b0000780380c0c5f10c00b0000780380c0c4308240b00007803836030310c00b0d40780380c820310c00b00007854c0c0c43002c000fc0780000e0316c0c00b000077
  | 8, 0, 7 => 0x380c0c00b5c80032c0780380c0c43002e0d0000780000e0317b0c00b000077030310c00b000350fc0780380c0c43002c00830078000000380c0080b0005960640e0303102c004d00780380c0c40202c870000780380c0c40b000994d00780380c0c43002c0014c0780385e030310c0001180780380c0c4305c80011807882c0e030310c00b000078000380380c0c00b000cb70380c0c43002c002805f8000190380c0080b000077
  | 8, 0, 8 => 0x3a0f030310c00b0000780394e030310c00b000078030310c00b0003f4a80780380c0c4303500b0000780640e0c43002c001600780380c0c43002d3002007803a0e030310c00b000078038310c00b000991600780380c0c43002c007cc078030314803002c000fc0780380c5d43002c0032c078038930c43002c0005c0780000e0d8310c0100000770e00e030310c09802c0080380c0c40202d4400007803841030310c00b000078
  | 8, 0, 9 => 0x38360303002c0032c078000190c8310c00b0000770312d184310c00b0000780380c0c5130080b0000780380c0c43021c000200785580e030310c00b0d40780e02c0380c0c43002c0080380c0c4300080b0000780380c0c43002c3543807803836030310c0001180780380c0c4304cc0b0005f80000e030310c0680000770e00e030320c43002c00803a10030310c00b0000780380c0c40202c001b40780380c0c43002c00400078
  | 8, 0, 10 => 0xa50380c0080b0000770000e030310c00b0001c70001b030310c00b0000770380c0c43002c001400780000e0303102c000600770380c0c43002c350fc07803815030310080b0000780000e030304980b0000770380c0c43c0080b0000785580e030310c00b0006980380c4b4310c0680000780d811030310c00b0000780000e030314800b4c00770380c0c43002c351600780380c4c4310c00b000b980380c0c4308440b000078
  | 8, 0, 11 => 0xe030310c0980200770380c0c43002c004d40780000e030310c00b0008d70380c7d4310c00b0000780380c0c40b001304d00780380c0c43002c0014ccb80380c0c4300080b0005f80380c0c43002c008540780380c850310c00b0000780380c0c43002d440d40780380c0c43002c0084c0780380c0c43002c008480780000e0300202c004c00770380c0c43002c870d40785580e030300080b0000780e00e030310c00b000468
  | 8, 0, 12 => 0x38360c43002c100000780380c0c43002c0065c0780380c0c56a02c004d00780380c0c43002c005e007885c0e030310c00b0000780380c0c40202c002800780380c0c430000461740780640e054310c00b0000780000e0314a02c004d00772680e030310c00b0000780000e030310c00b0140770380c0c4302f00b0000780380c0c43002e160000780380c0c43002c0032c0780000e0c40202c001600770380c4ec310080b000078
  | 8, 0, 13 => 0xe0300202c0005c0770640e0c53c0c00b00007803815030310c00b0d40780380c0c43002c0008c0780e00e0d80c0c43002c0080380c0c40b001345a40788640e030310c00b0000780380c0c6180c00b000078000000380c0080b0d40760380c0c4305500b0000785580e0303002c0032c0780380c0c43002c006740780380c4c4310c00b0000780380c018310c00b0000780380c0c5130c00b0d40785580e030310c000118078
  | 8, 0, 14 => 0x380c4ec310c00b0d40780000e1ac310c00b0000770000e0303102c004d069786c0e030310c00b00007803836030310c00b03c0780380c0c43002c005e80780380c4c4310c00b0005f8038310c00b000586c40780380c0c40b000174d00780380c0c430510001180780380c0c4300080b0005980380c44c300080b0000780380c868310c00b0000780380c0c43021c001180780380c0c00b000cb1600780380c0c43002c0032c5f8
  | 8, 0, 15 => 0x380c0c43002c000d40780000e0300202c000200770380c0c4307ac001180780392d1ac310c00b0000780380c0c4302600b0200780640e030310c00b0140780380c4b8300080b0000780900e0303102c004d00780380c0c54502c0032c0780380c0c61c0c00b0000780000e0300202c004d007703841030310080b0000780380c0c53c0c00b0d4078000240380c0080b0000770380c0c00b5100032c0780000e0c43002c35160077
  | 8, 1, 0 => 0xe030022600b0000770380c4b83002c0032c0780000e0c43000046160077038310c00b000081600780000e0300b0013432c077030310c00b001300fc0784bc0e030310c00b0000780e00e030310c00b0005880000e0300202c920000770380c0c43002c004a80780380c0c00b000cb8740780e1560380c0c43002c00803815030310c0001180780380c44c3002c0032c0780900e0c43002c0016007803953030310c00b0005f8
  | 8, 1, 1 => 0x380c4c4310080b0000780380c5143002c0032c078038310c09802c001600780380c0c4300080b0d40780394e030315500b0000780380c0c4022900b0000780002c0380c0080b0000770380c0c40202c0032c0780000e030320080b0000770380c0c5200c00b0005f8038150c43002c0005c0780000e0c00b000cb1600770380c4ec3002c0032c07803925030310c00b0000780e00e030310c00b5100080380c0c43038400020078
  | 8, 1, 2 => 0x380c0c00b0005332c0780000e0300202d720000770380c0c13302c0032c07803968030310c00b0000780b00e0c43002c001600780380c0c43002d62000078000000e00e0300202c0060000e0300202c001180770000e24c310c00b05c0770380c0c430000462400780380c57c310c00b000078030310c00b000170fc0780380c0c4305700b0000780e00e0303144c3002c008038150c43002c1000007800156030313180b000077
  | 8, 1, 3 => 0x38310c00b5c8001600780380c4c4310c00b0d40780000e030060c43002c0070380c0c43002c0032c6984640e030310c00b0000780394e0303002c0032c0780380c0c54f02d440000780640e030310c00b00007800038038310c00b0005870e00e0313b0c43002c0080380c0c43002c3532c0780000e0300202c000600770000e031750080b000077038930c43002c001600780000e030315140b0000770900c0c43002c000fc078
  | 8, 1, 4 => 0x380c0c43002c006700780380c4c4310c0001180780000e030310080b0000770900e0540c0c43002c00803992030310c00b0000780380c0c43002c0003c0780380c4ec310c00b000a280380c0c5200080b0000780640e030310c00b0005f803988030310c00b0000780380c0c43002c002645f86180e030310c00b000078039750c43002c001600780000e0d80c0080b0000770000e031830080b0000770380c0c00202c0032c078
  | 8, 1, 5 => 0xe031130080b0000770000e04c310c00b0000770640e030310080b0000780380c0c40202c00264078038310c00b000580fc0780000e030310c00b0d4077030310c00b5c8000fc0780380c0c43002c006c40780000e0303102c004d40770000e0300202c001600770000e030310080b0005f70e00e030310c00202c0086940e030310c00b000078001560380c0080b0000770380c0c43002c006800780380c0c43002c01000078
  | 8, 1, 6 => 0xe0303002c0014ccb70000e030300080b0005f70383144c3002c00160078039c7030310c00b0000780380c0c43002c000200780900e030310c0e102c00803968030310c00b0d40780380c0c43002c00460078000000380c02c000600760000e0303c0080b0000770e00e031310c43002c0080000e030310c00b0d45f70380c0c43002c0070007803878030310c00b0000780d80c0c43002c000fc0780000e030310080b000597
  | 8, 1, 7 => 0x380c0c00b000cb5200780380c0c43002c000600780380c0c43002c356800780000e030310c07f0000770000e030310080b0d40770380c0c430000991180780380c764310c00b0000780b00e030310c00b00007875c0e030310c00b0000780393b0c43002c001600780380c0c4302600b0000780380c0c43002c000205f80640e030310c00b0d40780380c0c43002c990d4078000000380202c001600760000e0313b0080b000077
  | 8, 1, 8 => 0x380c0c43002c0025c0780000e030310c0351180770e0190380c0c43002c008000310c00b000580fc0770380c0c43060c0b0000780380c0c40202c00020078038310c00202c001600780380c5d4317c00b000078
  | 9, 0, 0 => 0xe030310c00b0000770380c0c43002c000d40780380c4c4310c00b0000782680e030310c00b0000780380c0c43002c0032c0780380c0c4303840b0000780380c0c4300080b0000780394e030310c00b0000780380c0c43002c002800780000e0c43002c001600770380c4ec310c00b0000780380c0c52e0c00b0000780000e0303102c004d007703815030310c00b000078000000380c0080b0000760380c0c5130c00b000078
  | 9, 0, 1 => 0x380c0c43002c00160078000380380c0c43002c0070b00e030310c00b0000780380c0c8310c00b0000780380c0c4302600b0000780380c0c43002c000200780380c0c43002c0005c0780000e030310c00b0d40770000e030310080b0000770640e030310c00b0000780380c0c43002c002640780000e030310c00b0005f7
  | 10, 0, 0 => 0xe030310c00b000077
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffc0024009002540ffffffffffffffff600d80254073b73b73bc30dcef86f27fd8bfd6bd6b52bc30f5ac9ff62dda3fffffffffffffffff600fffedd5ad4ad4ad43cf2b53f90fd23fc0d6bd6bd6bc30f5ac9ffe2dda3f73b73b73bebadcef86f27ff9bf
  | 0, 1 => 0x73b52b73be38dced86f27ff8bfffffff000820bffffff480122a84084084030c2100990e003e00fff000fff4107ffd200fffc895d6bd6bd6bf3cf5ac9ffe2dfe3f73b73b8c49659cef86f900146afffd6b73bc30fffdbff6ffdabf52b52b52be38d4ac86f22df83f
  | 0, 2 => 0x73b00073b4105ced00027fc895fffffffffc30ffffffffffdabfffffffffffffffff600fffedd5fff0000003cf3ffd2004802540fff00073b4107ffd2006ffc895ffffff000820bffffff480122afffd6b000820bffdbff480122ad6b000d6b41075ac000e2dc815
  | 0, 3 => 0xad4ad4ad43cf0843400b522dc0fd4fd4fd4fcf3f53600d802540fffafcafc3ff3fff600d802540ffffffffffffdcef400b7fedd5ffffff73bc30fffffff6ffdabfd6bd6bd6bf3cf5ac9ffe2dfe3ffffffffffc30ffffffffffdabf52b52b52bc30d4ac06f02dc03f
  | 0, 4 => 0xd6bd6b2948e3b5ac9ff55213ea5af5af5afe79d6bce6f3adf87fa50a50a501862943190c520780fffffffffffffffffffd80376a0000000003cf00000000002540fff00073b4107ffd2006ffc895d6bd6b52be38f5ac9ff62dfa3fffffffffffffffffffffffffff
  | 0, 5 => 0x9ff27fdabfad4ad4ad43cf2b53600d802540ad4ad452b4106b53f904add215ffffffd6bf3cfffffffeadfe3fffffffad4befb5aedffd00376afffad4ad43cf3fff600d8025407bf7bf7bfcf3deff66f1ffc1ffffffff73bc30fffffff6ffdabf
  | 0, 6 => 0xffffff000820bffffff480122afffd6bffff3cfffdbffffffebf8c48c48c41452310790d800640fffad4fff7df7fff600fffedd5fffd6bffff3cfffdbffffffebffff0000000003ffd2004800000fd4fd4fd4fcf3f53ff0ffa3ff0afcafcafc3ff2bf3f9cfd73fcc
  | 0, 7 => 0xfff7df4000000b7fedd5ffffffffffffc0024009002540fff000fff4107ffd200fffc895ffffffffffffffffffffffffffad4ad4ad43cf2102d90f003f40000fff000bef8002dff000376affffff000820bffffff480122a0000000000003ffdbff6ffdabf
  | 0, 8 => 0x73b73b73bebadcef86f27ff9bf2942942940c30a536001d201c0ad4ad4ad43cf2b53f90fd23fc0ffffffad4befbfffffffd23fea7bf7bf7bfcf3deff66f1ffc1ff0000000000003f51bf06fa1ab0fffad4fff7df7ffff90fffffd5ad4000ad40002b51200fd20880
  | 0, 9 => 0xd6bd6b52bc30f5ac9ff42dd23ffff52bfffc30fffd26ffffc8bffffafcfff7ff40024009002540d40d40d40f0c35009f0e283e30ffffffffffffc0024009002540afcafcafc3ff00a240c905254cd6bd6bd6bf3cf5ac9ffe2dfe3f2942942943cf0a536001d225c0
  | 0, 10 => 0x8c48c48c41452310790d800640ffffffffffffc0024009002540ffffffffffffc0a240c905254cfff000fff4107ffd200fffc895ffffffffffffc0ae40f905e54ffffffffd4fef80024009002540fff000fff4107ffd200fffc89573b73b73bebadcef86f27ff9bf
  | 0, 11 => 0xfd4fd4fd4fcf00024009002540fff294fff4d37fff600fffc9d52940002940000a512001d20080ffffff000820bffffff480122affffff73bebafffffff6fffbbfffffffffffffd40e400928e551ad4ad4ad43cf00024009002540000fff000bef8002dff000376a
  | 0, 12 => 0xfff000fff4107ffd200fffc895fffafcafc3ff00024009002540fffffffffffffffffffffffffffff000f7b4107ffd200effc895fd7fd7fd7fcfd40e463928e573d6bd6bd6bf3cf5ac9ffe2dfe3fffffff000820bffffff480122afff000fff4107ffd200fffc895
  | 0, 13 => 0x7bf7bf73bebadeffe6f2fff9bf000fff000bef8002dff000376a21021021028a08438002523980ffffffffffffd4ae46f92de57ffff000fff4107ffd200fffc895fd4fd4fd4fcf00024009002540afcafcafc3ff00024009002540d6bd6bd6bf3cf5ac9ffe2dfe3f
  | 0, 14 => 0xfff000fff4107ffd200fffc895528528528c3014a006c02d003cffcffcffcfff00024009002540ffffff000820bffffff480122affffff000820bfff6004800000ffffffffffffc0024009002540000000fff7df4000000b7fedd5ffffffffffffc0ae40f905e54f
  | 0, 15 => 0xd6bd6b52be38f5ac9ff62dfa3ffd4fd402b8107f53ff0485d2250000000000003ffdbff6ffdabfffffff52bc30fffffff4add23ffff000fff4107ffd200fffc895ffffffffffffd4ae46f92de57fad4ad421028a2b53f906d23b80fffd6bfffc30fffdbfffffdabf
  | 1, 0 => 0xd6bd6b000820b5ac9ff400122affffffffffffc002400905e545ffffffffffffc00240090025408c48c48c40002310790d800200fff503fffc10fffd263fffc8b7fff000fff4107ffd200fffc895ffffff000820bffffff480122a73b73b73bebadcef86f27ff9bf
  | 1, 1 => 0x8c48c48c41452310790d800640ffffffffffffc0024009002540ffffffffffffd40e463928e573fff840fff5147ffd390fffce95d6bd6bd6bf3cf5ac9ffe2dfe3f73b73b73bebadcef86f27ff9bfad4ad4ad43cf00024009002540fffffffd4fefb5aedffd00376a
  | 1, 2 => 0xad4ad4ad41c72b53790dd207c0fff000fff4107ffd200fffc895ffffffffffffc0024009002540ad4ad4ad43cf2b53f90fd23fc0fff73bfffebaffffa6fffff9bf84084084030c2100990e003e00ffffff2948e3bffffff5d213ea2942940000000a536000800000
  | 1, 3 => 0xfffffffffffff5aedffd00376affffd4ffffdf40024009002540ffffffafcbff80024009002540fff000fff4107ffd200fffc89573b73b73bebadcef86f27ff9bfffffff73bebafffffff6fffbbf73b73b0008209cef86f000102af7bf7bf7bfbefdef9ffe7fffbf
  | 1, 4 => 0xffffd4fd4fcf3fff600d8025408ef8ef8ef175e3bc79fd85c64fffffffad4befbfffffffd23feaad4ad40000002b53f904801200ffffffad4bef80024009002540ffcffcffcfff00024009002540000fff000aaa8002dff000332a710710710e8a1c4386027a39b0
  | 1, 5 => 0x2940003cf00024000002540f7bf7bf7bfbefdef9ffe7fffbfafcafcafc3ff2bf3600d8025402942942940c30a536001d201c073b73b73bebadcef86f27ff9bfd40d40d40f0c35009f0e283e30ffffffffffffc0024009002540d6bd6bd6bf3cf5ac9ffe2dfe3f
  | 1, 6 => 0xf7bf7bf7bfbefdef9ffe7fffbffff52bfffc30fffd26ffffc8bf52b00052b41054ac00002dc01500052b000820800006f000002afff00073b4107ffd2006ffc89573b73b73bebadcef86f27ff9bff7bf7b73bebafdef9ff67ffbbfa78a78a783be29e399ce573f8c
  | 1, 7 => 0x294fff7df4002400b7fedd5fffffffffffffffffffd80376ad6bd6bfffffff5ac9fff7fffffafcafcafc3ff2bf3f9cfd73fccfff000fff4107ffd200fffc895ffffffd6bc30fffffffeadda3fffffffffffffc0024009002540d6bd6bd6bf3cf5ac9ffe2dfe3f
  | 1, 8 => 0xa50a50a5038e2943990e523f80afcafc0000202bf3f9c4801208d6bfff000befb5aedff400376affffffffffffc002400900254073b73b73bebadcef86f27ff9bffff000fff4107ffd200fffc895000000000000000000000000008c48c48c41452310790d800640
  | 1, 9 => 0x2b51b906d21a80294294ad41c70a536009d205c0fffad4ad43cf00024009002540000000fff7df4000000b7fedd502b02b02b030c0ac00f005c00fdefdef000820b7bcfff480122a73b52b73be38dced86f27ff8bfffffffffcfff80024009002540
  | 1, 10 => 0xffffff52bc30fffffff6adda3fd6bd6bd6bf3cf5ac9ffe2dfe3f52b52b52bc30d4ac06f02dc03ffffffffffffffdefdfff7fffff0000000000003ffdbff6d21aaafffd6b000820bffdbff480122a000fff000bef8002dff000376affffff2108a2bffffff4d213aa
  | 1, 11 => 0xfff000fff4105ced000b7fc895ad7ad7ad73cfeb5ff93fd2ffc3ad4294ad40c32b53600fd209c00000008c4145000000090004400000000000002bf1b9c6d71a8c0000000000003ff1bfc6ff1abcffffffafcbff80024009002540ffffffffffffd4ae400b2ded55
  | 1, 12 => 0xfff000fff4107ffd200fffc895fffad4fff7df40024009002540ffffffffffffc0024009002540ffffff000820bffffff480122aafcafcafc3ff08e3400b572dc473b73b73bebadcef86f27ff9bffffffffffffff5aedfff2dff7fd6bd6bd6bf3cf5ac9ffc00362a
  | 1, 13 => 0x73b73b73bfffdcef86f27ffdfffffad4fff7df4002400900254052b00052b41054ac00022dc815ffcafcffc7ff00024009002540ffffff000820bffffff480122afff000fff4107ffd200fffc895ad4ad4ad43cf2b53f90fd23fc08c48c48c41452310790d800640
  | 1, 14 => 0xd6bd6bd6bf3cf5ac9ffe2dfe3fafcafcafc3ff2bf3f9cfd73fccffffffffffffc00240090025400002940000c300024000000140ffffffafcbff80024009002540fd4fd4fd4fcf00024009002540ffffffffffffc0024009002540ffffffffffffc0024009002540
  | 1, 15 => 0xfff000fff4107ffd200d80000073b73b73bebadcef86f27ff9bf0000000000003ffdbf06ffdab5ffffffffffffc00240090025400000000000002310bff480122a2942942100820a536000d20180ffffffffffffc00240090025400000000000003ffdbff6ffdabf
  | 2, 0 => 0xad4ad4ad43cf00024009002540000fff000bef8002dff000376aad4ad4ad40002b53f90fd21a80ffffffffffffffffffffffffffffffff000820bffffff480122aaffaffaff3ffc0024009002540fff000fff5557ffd200fffccd50000002940c3000000015201c0
  | 2, 1 => 0xdefdefdeff7df7bcffffadfe7f8408408401042100190c00060073b73b73bebadcef86f27ff9bf73b73b73be38dcef86f27ff8bf73b7bf73befbdcefc6f27ff9ffffffffffffffc0024009002540ffffff000820bffffff480122affffffffffffd4ae40092de555
  | 2, 2 => 0xffffffffffffc0024009002540000fff000bef8002dff000376afff000fff4107ffd200fffc895ffffff000820bffffff480122afd4fd40008003f53ff04801220000000fff7df4000000b7fedd5fff000d6b4107ffd200eadc815ffffff000820bffffff480122a
  | 2, 3 => 0x8c48c48c43cf2310790d802740ad4840ad430c2b51b90fd23e80ffffffffffffc00e403900e543ffffffffffffc00246f900256aad4ad4ad43cf2b53f90d803740fffad4fff7df40024009002540ffffff52be38fffffff6adfa3f08408408404102106001800040
  | 2, 4 => 0xfffad4fff7df7ffff90fffffd5fd4fd4fd4fcf2b53f90fd23fc0fff02bfff430fffd20ffffc89f02b00002b01040ac000005c0050000000000000a512000d20080000fff0008208002dff000122afff73b73bebaffffa6f6fff9bfffffffffffffffffffffffffff
  | 2, 5 => 0xfffffffffebafffffffffffbbfffffffffffffebf3f9cfd73fccffffffffffffffffffffffffffffffffffffffc00240090025400000000000000000000000000000000073b69a400000027fe995afcafcad43ef2bf3f9cfd23fc8fff000fff4107ffd200fffc895
  | 2, 6 => 0xd6bd6bd6bf3cf5ac9ffe2dfe3f00073b000aaa800286f000312a500500500c0014000600280030503503503c00d40c063028c033afc000afc0102bf1200fd70884ffffffd6bf3cfffffffeadfe3fffffffffffffffffffffffffff2382382382ba08e380c257398c
  | 2, 7 => 0xfffafcfff4307ffff9cfffda9dfff000fff4106b51200fd20880fffffffffffffffffffffffffffd4000fd44003f51200ffa0890ffcffcffcfff3ff3ffcfff3ffcffffff000820abf3f9c4801208fd4fd4fd4fcf3f53ff0ffa3ff0f50f50f50f8e3d439f0e7a3fb0
  | 2, 8 => 0xafcafcad43ef2bf3f9cfd23fc8afcafcafc3ff2bf3f9cfd73fccaffaffaff3ffebfff9ffd7ffcf86886886833c21a099ce053e0c2942942940000a536001d20080f7bf7bf7bfbefdef9ffe7fffbfffffff000820bffffff480122aafcafcafc3ff2bf3f9cfd73fcc
  | 2, 9 => 0xffffffffffffffffffffffffffffffd4ffffdf7fffff0ffffff500002b000020800000f000000afffffffd4fefbffffffffa3ffa73b73b238aba9cef86f25739aefd7fd7fd7fcfff5fff3ffafff3fd4fd4fd4fcf3502df0f283f7002802802803000a000c005000c
  | 2, 10 => 0xfffad40000003ffff904801200ffffffafcbffbfffffffd73feeffffffffffffffffffffffffffafcad4afc3df2bf3f90fd73fc4fffafcfff7ff7ffff9cfffffdd000fd4000bcf0002df00003760fff73b000820bfffa6f480102aafc238afc2ba2bf3a0cfd7398c
  | 2, 11 => 0xfd4fd4fd4fcf3f53ff0ffa3ff073b52b73bc30dced86f27fd8bfafcad4ad43cf2bf3f90fd23fc0afcafcafc0302bf3f9cfd71a8c73b73b73bebadcef86f27ff9bffd4ad4fd47cf3f53f90ffa3fd0ffffff000820bffffff480122affffff73bebafffffff6fffbbf
  | 2, 12 => 0xafcafcafc3ff2bf3f9cfd73fccfd4ad4fd47cf3f53f90ffa3fd0d6b52bd6be38f5ac86fe2df83ffffffffffffffffffffffffffffd4fd7fd4fcfbf53ff3ffa3ff2fffffffffffff5ae400f2ded55ad4ad4ad43cf2b53f90fd23fc0ffcffc0008203ff3ffc4801228
  | 2, 13 => 0x3ffdbff6d71aae02b52b02b830c0ac06f005c02ffffffffffffffffffffffffffffd4fd4fd4fcf3f53ff0ffa3ff0fd4fd4710e8a3f53ff06fa3bb0d6bd6bd6bf3cf5ac9ffe2dfe3f503503503c00d40c063028c033fff8c4fff5557ffd790fffced5
  | 2, 14 => 0x3ffdbff6ffdabf73b73b73bebadcef86f27ff9bfffffffffffffff53ff0ffa3ff0fd4fd4fd4fcf3f53ff0ffa3ff0ffcffcffcfff3ff3ffcfff3ffcffffffffffffdcefc6fb7ffdffffffff000820b5aedff400122afd7fd7fd7fcfc0024009002540
  | 2, 15 => 0xad43cf0000000b522dc08c48408c41042310390d8006000000000000000a512002ffc895000d6b000b2c80009ff000362afd4fd4ad4bcf3f53ff0fd23fe000000000000000000000000000ffffffffffffebf3600fd72dc4ffffffffffffe312790d802740
  | 3, 0 => 0xd6bd6bdeff7df5ac9fff2dfe7fffffff8c4965bffffffd80166afffafcfff7ff7ffff9cfffffdd73b73b73bebadcef86f000312affffffffffffeb53f90fd23fc0503503503c00d40c063028c033fd4fd4ad4bcf00024009002540fffad4fff4107ffff90fffda95
  | 3, 1 => 0xfd4fd4fd4fcf14024609282570ffffffffffffffffffffffffffffffffd40f2cbffffffea83e3afd4fd4fd4fcf3f53ff0ffa3ff002b02b02b030c0ac00f005c00f8c40008c40002310200d8000002bf2bf2bf0f3caff60f1d7c1cfffffffffffffffffffffffffff
  | 3, 2 => 0x210210210082084300005201800008c400014500005900000640afcafcafc3ff2bf3f9cfd73fcc2942942940c30a536001d201c0afcafcafc3ff2bf3f9cfd73fccfff73bfffc30ffffa6ffffd8bffffafc0000203ffff9c48012087bf0007bf4105efd2003ffc895
  | 3, 3 => 0x73b73b73bebadcef86f27ff9bfaffaffaff3ffebfff9ffd7ffcf73b73b73bebadcef00027fe99502802802823800a080c205380cfd4fd4fd4fcf1c43400b7a2dd073b73b73bebac8438002523980fff868fff73c7ffdb9cffffe9dffffffffffffffffffffffffff
  | 3, 4 => 0x2080000800200380002b02802b03040ac00c005c00dffffffffffffffffffffffffffffffffffffffeb53f90d803740ffffffd6bf3cfffffffeadfe3ffff210fff69a7fffa00ffff99552b52b00082094ac86f000102a8c48c48c41452310790d800640
  | 3, 5 => 0xffffffffffffc0024009002540d6bd6bd6bf3ce1a099ce053e0c73b73b73bebadcef86f27ff9bf73b73b210aaa9cef86f25239aafffafcfff7ff5cef400b7fedd5ffffffffffffffffffffd23feafd7fd7fd7fcfff5fff3ffafff3d6bd6bd6bf3cf5ac9ffe2dfe3f
  | 3, 6 => 0xad40003cf0002d900003740000fff000bef8002dff000376a73b73b73bebadcef86f27ff9bfd6bd6b52be38f5ac9ff62dfa3f02b02b02b030d4ac06f02dc03fffffffffffffd40e463928e573000afc0003ef0002d9c0003748f7bf7bf7bfbefdef9ffe7fffbf
  | 3, 7 => 0x2940000c30002400000014052b52b00082094ac06f000002afffffffffffff502df0f283f70afcafcafc3ff2bf3f9cfd73fccffffffffffffd4024609282570fffffcffffff7fffffcffffffdfd4fd4fd4fcf3f53ff0ffa3ff0ffffd4ffffdf7fffff0ffffff5
  | 3, 8 => 0xffffd4fd4fcf3fffff0ffa3ff08c4ad48c41c72312790d800740000000fff71c4000000b7fec9502b02b02b030c0ac00f005c00ff7bf7bd6bf3cfdef9ffe2dfe3fffffffffffffffffffffffffff00000000000000ac00f005c00fffffffffffffd4aec6fb2dfd7f
  | 3, 9 => 0xfffad4ad43cf3ffff90fd23fc0ffffffad4befbfffffffd23fea73b21073b69a5cef80027ff995fffffffffffffffff9cfffffddffcffcfd4fef3ff3ffcffa3ff88c48c400000023107904800200fff840fff71c7ffdb90ffffe95fd4fd4fd4fcf3f53600ffa2dd0
  | 3, 10 => 0xffffffffffffffffffffffffffffff7bffffbeffffbfffffffbfafcafcafc3ff2bf3f90fd73fc4ffffffffffffca536009d225c0ad4ad4ad43cf2b53f90fd23fc000000052b410400000002dc01573b23873b6ba5cef80c27ff99dffffffffffffffffffffffffff
  | 3, 11 => 0xfd4fd4fd4fcf3f53ff0ffa3ff0ad4ad4ad43cf2b53f90fd23fc0ffffffffffffd40e463928e57300050300080080000630000022d6bd6bd6bf3cd4ac86fa2dfc3f503503503c00d4000600280030fffffffffffffff3ffcfff3ffcafcafcafc3ff2bf3f9cfd73fcc
  | 3, 12 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffafcafcafc3ff2bfff9ffd7ffcf8ef8ef8ef175e3bc79fd85c64fffffff0008209cefc6f000102afd4d40fd4f0c3f51bf0ffa3eb000000000000014ac06f02dc03f000000d6b71c4000000a2dec15
  | 3, 13 => 0xfd7fd7fd4fcfbf5fff3ffa3ff200000000000000009ff000122aafcafcafc3ff00024009002540f7bf7b000820bdef9ff400122a7bf7bf7bfefbdeffe6f3fff9ffffffffffffffffffffffadff7fffffff52bc30fffffff4add23fffffffffffffc843c00b523dc0
  | 3, 14 => 0x2b02b02b030c0ac00f005c00ffff710fffe9a7fffa60ffff9b5ffffffffffffffffffffffffffad4210ad428a2b53a00fd23980738738738eba1ce386c27f39bc003003003000c00c003000c003ffffffffffffffffffffffffffafcafcafc3ff2b53f90fd23fc0
  | 3, 15 => 0xd6bd6bd40f2cb5ac9ffe283e3afd4fd4fd4fcf3f53ff0ffa3ff0afcafcafc3ff2bf3600fd72dc473b73b73bebad4ae86f22df93fd6b868d6b73c75ac99ce2dfe1dafcafc2382ba2bf3f9c6d73b8cfff73bfffebaffffa6fffff9bfffffff73bebafffffff6fffbbf
  | 4, 0 => 0x5034004000000028c01100000000000023103904800200ffffffafcbffbfffffffd73feefffffffffffffffffffffffffffffffff7bfbefffffffeffffbf797797797cc3de5f6631fac1f373b73b73bebadcef86f27ff9bfffffffffffffffffffffffffff
  | 4, 1 => 0xffffffffffffffffe6fffffdfffffd6bd6bf3cfffdbffeadfe3fffffffffffffe1a2d9cf053f4c73b73b52be38dcef86f22df83ffffffffd4c20bffffffffa1abaffffff503c20fffffff4a8d23bafcafc86833c2bf3f9ce853e0cfffffffd4fefbffffffffa3ffa
  | 4, 2 => 0xffffffffcfffbfffffffff3ffed6bd6bd6bf3cf5ac000e2dec15fd4fd4fd4fcf1c43c60b7a3df0ffcffcafcbff3ff3ffcfd73fec73b73b73bebadc4386027a39b0000000000000140c063028c033f7b73bf7bebafdef86fe7ff9bfffffffffffffffffffffffffff
  | 4, 3 => 0x2b02b00002080ac00f000000affffffffffffff53ff0d803760fffffffffffffffffffffa3ffaffcffcffcfff3ff3ffcfff3ffcffffff710eaabffffff6fa3bbaffffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffc0000000000000fffffffffffffffc00000000003193193190000c6782501b4000c62c6200000031880da0000000fffffffffffffffc00001b40000000000000000003f00fc03fc0c62c62c6200031880dae248000319319319ebacc6782501b79bf
  | 0, 1 => 0x319000319e38cc6400001b783fffffff0000003ffffff000000039d39d39d0c30e74025e1b7e00fff000fff0003ffc000fffc000c62c62c62f3cf1880dae24be3f319319ce61450c67825fe48640fffc623190003ffc0da01b4000000000000e38c000000000383f
  | 0, 2 => 0x3190003190000c6400001b4000fffffffff0003ffffff01b4000fffffffffffffffc000fffc000fff000000ffffffc0000003ffffff0003190003ffc00001b40003193190000000c67f250000000fffc620000003ffc0da0000000c62000c620003188000e248000
  | 0, 3 => 0xf80f80f80fc03e000000000000fff07c07c03f3ffc0000000000ffffffffffffcc6400001b4000ffffff3190003ffffff01b4000000000000e38c000000e003e3ffffffffff0003fffffffffc000fffffffffffffffc0ff03fc03f
  | 0, 4 => 0xc62c6239d0c331880da1db41c0084084084e79c2107001c0387ff7bf7bf7b1863def8ffe3fc780fffffffffffffffffff0000000000000000fffc0000000003fff3190003190000c6400001b4000000000000e38c000000000383f319319319ebacc67f25fdb7fff
  | 0, 5 => 0x3ffffffffff00000000000000000000000000000000ffffffc003f0003fc03fffffffc62f3cfffffffe24be3fc62c6200000031880da0000000fff0000000003ffc0000000000c62c62c62f3cf18bfda1e481ff3193193190000c67f2501b4000
  | 0, 6 => 0xc62c62000000318bfda0000000fffc62ffff3cfffc0daffffe3fce6ce6ce614533987dafe48640fff0003190003ffc00001b4000c62c62c62f3cf1880dafe4be3ffff0000000003ffc0000000000f80f80f80fc03e03fe0ff83ff007c07c07c03f01f3f1cfc73fcc
  | 0, 7 => 0xffffffc000000fffffffc62c62c62f3cc0000000000000fff066fff0053ffc01afffc000c62c62c62f3cf18bfdafe4bfff0000000000000000000e003e00381fff381fffce07fff0187ffffe2fe20000003f8bffa00000000000000000003fffffffffffff
  | 0, 8 => 0xe38c00380000039bf39d39d39d0c30e77f251db41c00000000000000003f00fc000000000000000000003f00fc03fc0fffffffffffffffffff1ffc1ff0000000000003e03fe0ff83ff0fff000fff0003ffff00fffffc00000000000000000000fc00000
  | 0, 9 => 0xc62c62c62f3cf1880da024803ffffffffff0003ffc0fffffc000fff07cfff03f00000000000000c1dc1dc1df0330740c5e237e30319319319ebac000000000000007c07c07c03f01f001c007000cce2ce2ce2f7cf3880dae24be3f39d39d39dfffce77f251db7fff
  | 0, 10 => 0xcffcffcff14733fc7dffe7c640c7ec7ec7ef3fc0000000000000ffffffffffffc1f001c007000cfff000fff0000c64000fdb4000ffffffffffffc1fc01f007c00ffffffff80fc000000000000000c7e000c7e00031f8000fe78000018018018e3ac06380400339bf
  | 0, 11 => 0xf80f80f80fc000000000000000fff39dfff0c33ffff25fffc1c039d00039d0000e740001db4000ffffff0000003f8bffa0000000319319319ebacc67f2501b79bffffffffffffffe0c000038c00000000000000000000000000000000fff000fffc003fff0003fff
  | 0, 12 => 0x3190003190000c64000fdb4000fff07c07c03f00000000000000000000000e38c003f00fc03ffffff000f7b0003ffc000e3fc000f83f83f83fc0fe0c0e3038c033c62c62c62f0031880dae24be30f99f990000003e67fe50000000fff000fff0003188000fe48000
  | 0, 13 => 0x39d39d319ebace77f2501b79bf066fff066fffc19bfff004bfff00000000000000038000003980fffffffffffff1880da024803ff99000f990003e64000ffb4000fe6fe6fe6fc50000000000000007c07c07c03f00000000000000c00c00c00f38f0000c0e203e3f
  | 0, 14 => 0xfff39dfff0c33ffc025fffc000ffcffcffcfff3ff00fc03f003c37c37c37cebf00000000000000ffdffd0000003ff7ffd0000000ffffff0000003ffc000000000007c07c07ce3fc0000000000000ce6ce6fffffff3980dafffffffffffffffffffc18801a004800f
  | 0, 15 => 0xc62c62000e38f1880da000383ff80f8007f03ffe03fe0007c00f0000000000003e67fe5ffb7ffffffffffff0003ffffff03fc000fe2000fe20003f88000ffc8000fffffffffffffffc0ff03fc03f0000000000000003f000003980fffc62fff0003ffc0dafffc000
  | 1, 0 => 0xc62c6200000031880da0000000ffffffffffffc000000007c00f37d37d37debfc0000000000000ce6ce6ce600033987dafe48000ffff83fff0003ffc0e3fffc000c62000c620003188000fe48000c7ec7e00000031fbfde0000000300300300eb8cc0382001839bf
  | 1, 1 => 0xfffffffff1c73ffc7fffffc640fffffffffffff2080c20208000fffffffffffffe0c0e3038c033fffc62fff1043ffc0dafffc600c62000c62e38f188000e24be3f3193193190000c6782501b7980ce6ce6ce614500000000000000fe2fe2f80fc031880da0000000
  | 1, 2 => 0xfffffffff1c73fffffffffc7c0fff381fff0c03ffc021fffc000ffdffdffdfffc00000000000000000000000000003f000003980fff319fffebaffff825ffff9bf0000000000000000000e003e00ffffff39d0c33ffffff1db41c039d39d0000000e77f250000000
  | 1, 3 => 0xfffffffffffff1880da0000000ffff80ffffc00000000000000037d37d07c03f0000000000000007c00007c00001f0000fc70000319000319e38cc6780001b79bfffffff319ebafffffff01b79bf3193190000000c678250000000f7bf7bf7bfbefdef8ffe3fffbf
  | 1, 4 => 0xffff80f80fc03ffc0000000000c99c99c9917af2647c5fe3464fffffff0000003fffffffc03fc00000000000000003f000000000ffffff00000000000000000000ffcffcffcfff00000000000000000fff000ebac003fff00039bf300300300e800c0382001839b0
  | 1, 5 => 0x39d000fffc003f250003ffff62f62f62fbcfd8b8fae3cbfbf07c07c07c03f01f000000000003993993990c20e67f251db41c0318318318ebacc6382401b39bfc00c00c00f0030000c0e203e30ffffe2fffffcc0000000000000c62060c62e3cf188018e24be3f
  | 1, 6 => 0x319319319ebacc67825e1b7fbffffffffffffffffc0fffffc03ffff000fff0003ffc00003fc000000fff000fffc0000ff000003ff990003190003e6400001b4000319319319ebacc6782501b4000f7bf7b319ebafdef8ff01b79bf07807807803e01e381ce073f8c
  | 1, 7 => 0x39dffffffc003f25ffffffffffffffffffffffc0da0000000c62c62c62f3cf1880dafe4bfff06006006003c0183f18fc43fccfff000c7e0003ffc000fe78000ffffffc620003ffffffe248000fe2fe2fe2ffcc0000000000000060060060e3cc180018e043e3f
  | 1, 8 => 0x3800e003f8007c07c00000001f3f1c0000000c62fff000ffff18bfff0003fffffbffbffbffec0000000000000319018319e3acc6780401b79bfffd000ffd0003ff4000fff4000ce6ce6ce614533980da0248000c62c62c6210431887dafe48640
  | 1, 9 => 0x3f00fc03fc039d39dfff1c70e77f25fffc7c0fff0000000000000000000000000000037debfc000000fdf7fff07f07f07f03fc1fc01f007c00fce6ce600000033987da0000000018000018e38c060000003383fffffffffcfff00000000000000
  | 1, 10 => 0xffffff0000003ffffff0000000fffffffffffffffc0ffe3ffe3fc62c62c62f3cf1880da024803ffffffffffffffdef8ffe3fffbf0000000000003fffffffc03fc0c62c6200000031880da0000000000c62000f3cc003fda0003fffffffff3190823ffffff01b4180
  | 1, 11 => 0xfff000fff0000c6400001b4000003003003000c00ff03fc0ffc339d39d39d0c30e77f25fdb41c0000000ce61450000000fe4864000000000000001f3f1cfc73fcc0000000000003ff3ffcfff3ffcffffff07c03f00000000000000ffffffffffffc0000000000000
  | 1, 12 => 0xfff0003190003ffc000fdb400031900031900000000000000000000000000e38c0000000000000ffffff0000003ffc0da000000007c07c07c03f00600000030000319319319ebacc0382001839bffffffffffffff1880dae24be3fc62c62c62f3cf1880da0000000
  | 1, 13 => 0x319319319fffcc6782501b7ffffff000fff0000000000000000000000000000000000000000000ffc07cffc03f00000000000000ffffff0000003e67fe50000000f7f000f7f0003dfc000fffc000ce6ce6ce6145339bfdafe4bfc00000000000000000700fc00640
  | 1, 14 => 0xc62c62c62f3cc000000e003e3f0000000000380003f00fc03fccfffffffe2ffcc000000000000039d39d39d0c30e77f2501b41c0c7ec7e07c03f00000000000000f9df9df9dfc300000000000000fffffffffffff3980da0248000fffffffff00000000000000000
  | 1, 15 => 0xfff000fff0003ffc000000000039d39d39defbce7782501b79bf0000000000003ffffe0ffffff0fffc62ffff3cc0000000000000000000000000339bffffe4bfff39d39d3190820e77f2501b4180ffffffffffc000000000000000000000000000318bfdafe4bfff
  | 2, 0 => 0x39d39d39d0c300000000000000000319000ebac003f250003fff0000000000000003f00fc00000319319319ebacc67f2501b79bf0000000000000003f00000000007f07f07f03fc0000000000000fff000fff1453ffc000fffc64000000039d0c300000001db41c0
  | 2, 1 => 0xce6ce6ce6f7df3987dafe4be7fc62c62c6210431880dae248600319319319ebacc6400001b783f319319319e38cc6782501b783f31939d319efbcc67f2501b79fff7bf7bf7bfbec0000000000000f7bf7b0000003deffff0000000fffffffffffffffc00003fc000
  | 2, 2 => 0xfff319fffebac0000000000000ce6fffce6ffff39bfff024bffffff000c620003ffc000fe48000ffffe20000003fffffa0000000f80f800000003e03fe00000000000000fe2ffcc000000ffcbffffff000c620003ffc000e248000ffffff39d0c33ffffff01b4000
  | 2, 3 => 0xce6ce6ce6ffff3987dafe4bfff0000000000000000000fc03e00ffffffffffffc00c003000c003ffffffffffffc0000ff000003f0000000000000003f000000000c62000c6200000000000000000ffffff000e38fffffff000383f08408408404102107001c00040
  | 2, 4 => 0xc62000c62000318bf00fe4bfc0f80f80f80fc00003f00fc03fc0fff07ffff03ffffc01ffffc00f07f00007f00001fc000007c0000000000000000e77f251db41c0000fff0000000003fff0000000fff319319ebaffff82501b79bf37d37d37debfcdf7f3dfdf7fff
  | 2, 5 => 0xfffffffffebafffffffffff9bfffffffffffffc1f3f1cfc73fccf99f99f99ffafe67fe5ffb7ffff99f99f99ffac00000000000003813813810c00e040210184000000000319ebac00000001b79bf0600600000000183f18fc03fc037d00037d0000df4000fdf4000
  | 2, 6 => 0xc60c60c60f3cf1800d8e243e3f000319000ebac00382500039bff80f80f80fc03e000e00380030f83f83f83fc0fe0c0e3038c03307c00007c00001f0000fc70000c7ec7ec62f3cf1fbfdee24be3ffe2fe2fe2ffcff8bffaffcbfff01801801803a0063804003398c
  | 2, 7 => 0xfff07cfff0003ffff1cfffc000fff000fff0000000000fc00000f80f80f80ff8fe03fe0ff83ffff80000f800003e00000ff80000ffcffcffcfff3ff3ffcfff3ffcffffff00000001f3f1c0000000c00c00c00f003003fc0fe03ff0f00f00f00f803c038e0e383fb0
  | 2, 8 => 0x7c07c00000001f3f1cfc03fc001801801803a0063f04fc33fcc07f07f07f03fc1fff1ffc7ffcf06006006003c0180018e043e0c39d39d39d0000e77f251db4000f19f19f19fbafc678e5e3b7fbfffffff01d0033ffffff003400007c07c07c00001f3f1cfc73fc0
  | 2, 9 => 0xc7ec7ec7ef3ff1fbfdefe7bfffffff80ffffc03ffffe0ffffff000007f00003fc00001f000000ffffffff80fc03ffffffff83ff031931901803a0c67825003398cf83f83f83fc0fe0ffe3ff8fff3f80f80f80fc030000c0e203e3007c07c07c03f01f001c007000c
  | 2, 10 => 0xfff0000000003ffff000000000ffffff07c03f3fffffffc73fccfffc7effff3ffffffdefffffff07c00007c00001f3f00fc73fc0fff07cfff03f3ffff1cfffffcc000f80000fc00003fe00003ff0fff3190000003fff825000000007c01807c03a01f3804fc7398c
  | 2, 11 => 0xfe6fe6fe6fc53f9bffaffcbff03190003190000c6400001b400007c00000000001f3f00fc03fc007c07c07c00001f3f1cfc70000319319319e800c6782501b79b0f80000f800003e03f00ff83fc037d37d0000000df7f3d0000000f99f99319ebafe67fe501b79bf
  | 2, 12 => 0x7c07c07c03f01f3f1cfc70000c00000c000003003f00fe03fc0c62000c62e38f188000e24b83fffffff319ebaffffffffdb7ffff80f83f80fc0fe03fe3ff83ff3fffffffffffff188000e248000c80c80c801403203fc0fe03fc0ffcffc0000003ff3ffc0000000
  | 2, 13 => 0x3fffffffc73fcc07ffff07ffffc1fc0ff007c03ffffffffffffffe67fe5ffb7fff300300300e800c03f20fd83ff0f80f80300e803e03fe001839b0fe3fe3fe3ffcff8c0fbe3cfe3fc02c02c02f00f0080c20208033fffce6fff1453ffc7dafffc640
  | 2, 14 => 0x3f8bffaffcbfff319319300eb8cc6782501839bffffffffffffffe03fe0ff83ff0f80f80f80fc03e000c0ff83e30c7cc7cc7cf3f31f3fdcfe73ffcffffffffffffcc6782501b79bfffffff00000031880da0000000f83f83f83fc0c0000000000000
  | 2, 15 => 0xfc03fc0ce6c62ce610433980dafe486000000000000000e77f25fffffff000c62000f3cc0000da0003e3ff80f800000003e03fe0fc03fc0c82c82c8214032080c20208000ffffffffffffc1f0000fc70000fffffffffffff3987dafe48640
  | 3, 0 => 0xc62c62ce6f7df1880dafe4be7fffffffce61453fffffffe4864037d07c37d03f0df7f1cfdf7fcc319319319ebacc678250000000ffffffffffffc003f00fc03fc0fe7fe7fe7fc5ff9c0fb03cc033f80f8000000000000000000000fff000fff0003ffff00fffc000
  | 3, 1 => 0xf80f80f80fc03e000e00380030fff37dfffebffffff3dfffffffffffffc00f003ffffffe203e30f00f00f00f803c03fe0ff83ff006206206203cc18801a004800fce6000ce60003398000fe480003ff3ff3ff0ffcffff3f1dfc1cffffffffffffffffc0daffffe3f
  | 3, 2 => 0x3193193190820c6782501b4180000ce600014500007da00006403fd3fd3fd0ff0ff7f3dfdf7fcc01c01c01c0030073f041c301c007c01807c03a01f3f04fc73fccfff319fff0003fff825fffc000fff07c0000003ffff1c000000039d00039d0000e740001db4000
  | 3, 3 => 0x37f37f37febfcdff83f01ff9bf07d07d07d03fc1f7f1dfc77fcf319319319ebacc6400001b40000000000000380000000000380cf80f80f80fc00c000000180000319319319ebac0038000003980fff060fff03c3ffc018ffffe0cfffffffffffff18bfdafe4bfff
  | 3, 4 => 0x380007f07c07f03f01fc01c007c00cffffffffffc03ffffffffffff0ffffffffffffc003f000000000c62c62c62f3cf18bfdae24be3ffff000fff0003fff800ffff98000000000000000000000000000c80c80c8014032007c0fe00640
  | 3, 5 => 0xffffffffffffc0740050034000c62c62c62f3cc180018e043e0cffffffffffffffff8ff03ff9bf3193190000000c67825000398037d07c37d03f0c6400001b4000ffffffffffffffffffffc03fc0f82f82f82fc0fe0bfe2ff8bff3c62c62c62f3cc180018e043e3f
  | 3, 6 => 0x3f000003fc0000c7e000f3fc003fde0003fff319300319eb8cc6782001b79bf060060000e38c180018000383f07f07f07f03ffffc0ff03fc03ffffffffffffff0080c2020803300007c00003f0003f1c0003fccc62c62c62f3cf18b8dae24bfbf
  | 3, 7 => 0x39d0000c30003f2500001c0ffffff0000003ffc0ff0000000fffffffffffff0000c0e203e3007d07d07d03f01f7f1dfc77fccfffffffffffffe000e00380030fffffcffffff3fffffcffffffc000000000e000003f00fc03ff0fe2f80fe2fc03f8bfe0ffcbff0
  | 3, 8 => 0xffff80f80fc03ffffe0ff83ff0ce6fffce61c7339bffffe487c0000000ffff3cc000000ffffe3f07e07e07e03fc1f801e007800ff7bf7bc62f3cfdef8ffe24be3ffff319fffebafffff25fffffff00000000000001fc01f007c00fffffffffffffc000000000383f
  | 3, 9 => 0xfff0000000003ffff00fc03fc0c62c62000000318bfdafc03fc03190003190000c6780001b7980fffffffffffffffff1cfffffccffcffcf80fc03ff3ffcff83ff0ce6ce600000033987da0000000fff000fff0003ffc000ffffe00f80f80f80fc03e00000ff80000
  | 3, 10 => 0xffffffffffffffffffffffc000ffff7bffffbeffff8fffffffbf07c07c07c03f01f3f00fc73fc0ffffffffffffce77f251db41c03803803800c00e03f20fd83fc0000000ffffffc00000003fc03f31901831903a0c6780401b798cfffffffff0003fffffffffffc0
  | 3, 11 => 0xf80f80f80fc03003fc0fe03ff039d39d39d0c30e77f25fdb7fc0ffffffffffffcc040210184033000f83000fc0c0000e30000033c62c62c62f3cc000000000383ff83f83f83fc0fe000e00380030fffffffffffffff3ffcfff3ffc07c07c01803a01f3f1cfc33fcc
  | 3, 12 => 0xf7bf7bf7bfbefdefffffffffffffdffdffdffffff7ffdfff7fff07c07c07c03f01fff1ffc7ffcfcffcffcff17ff3fc7dffe7c64fffffff0000000c678250000000f80c00f80f003e000c0ff83e300000000000003ffc0ff03fc03f000000c62f3cc000000e24be3f
  | 3, 13 => 0xf83f83f80fc03e0ffe3ff83ff00000000000000003fff0003fff06006006003c00000000000000f7bf7b0000003def8ff000000039d39d39defbce77f251db79fffffffffffffffffffffe24be3ffffffffffffffffffff03fc03fffffffffffffc0038000003980
  | 3, 14 => 0x1901901903ac064005003400ffff300fffe803fff820ffff9b0ffbffbffbffeffefffffffffff0000000000000003800fc03980318318318eba0c6382401b39bc003003003000c00c003000c00307c07c07ce3fc1f3f1cfc73fff07c07c07c03f0003f00fc03fc0
  | 3, 15 => 0xc62c62c00f0031880dae203e30f9df9df9dfc33e77fe5ffb7ff007c07c07c03f01f0000fc70000319319319ebac000000000383fc62060c6203c3188018e24be0c07c07c01803a01f3f1c003398cf99319f99ebafe67825ffb79bf37d37d319ebacdf7f3d01b79bf
  | 4, 0 => 0xf83fc0c000000038c03300000000000033987dafe4864037d37d07c03f0df7f3dfc73fccffffe2fffffcffffffaffffffffffffff7bfbefffffffe3fffbff9ff9ff9ffc3fe7ffe71fbc1f3f9bf9bf9bffafe6f8e703bf9bfffeffeffeffffffbffefffbfff
  | 4, 1 => 0xffffffffffffffff825ffff9bffffc62c62f3cfffc0dae24be3fffffffffffffc180018e043e0c319319000e38cc67825000383ffffffff800003ffffffff80000fffffff83fc0fffffff038c03307c07c06003c01f3f1ce043e0cfe2fe2f80fc03f8bffaff83ff0
  | 4, 2 => 0xffffffffcfff3fffffffff3ffcc62c62c62f3cf188000e248000f80f80f80fc00c0382001839b0ffcffc07c03f3ff3ffcfc73fcc319319319ebacc0382001839b00000000000003e0c0e3038c033f7b319f7bebafdef825e3ff9bfffff99fffffafffffe5fffffff
  | 4, 3 => 0x7f07f00000001fc01f0000000fffffffffffffe03fe00000000fffffffffffffffffffff83ff0fe0fe0fe0ffc3f83ff8ffc3ffcffffff300e803ffffff01839b0ffffffffffffcdf7f3dfdf7fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 542 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 542 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 542 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 542 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | 6 => 113
  | 7 => 296
  | 8 => 145
  | 9 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xba2e9c6543c2473a08758074
  | 6, 0 => 0x5ab69af259f8a53e592866895647e89e550ca1205353ab7050b9aea44e58bd554de664e84c68c7284773041d45d706d045236e9f4339d78840d877de3fbc4e273f6011793f2c9c6c3ebaa5163d8996e83a17122639048262376842a1373d9dbd34f09a9233e92a4c329c6b25312162d23005531f2f9aad232df3bd592c9e64f629dda358293e07c02921f3c824becdcc2353ef9121db183e202f09601dc410d11c5dc9691ab6dea119d0a89a182e929115897ea815692789149da4c5149a981913edf4da1388f75311b7fe761129f64010c3d3030fb90bf10de845a80d836d420c99d6b907c0dcf507549b240608c410052849c70265172f00873e4a0063cce0
  | 6, 1 => 0xfff1aba2f1e76571ee0a9ba3edfb67e3ea1ab464d5be1c44d2fbcd47d2eb0267cd2f224fcb8812e5c3920e1cc1747662b8428a76af338c16a9046f96a85d95f69bf22d0f9a6fd4f99a20e28396591dda8b2e37fd8ac094b7887152798596156383d6004283a3d6c68316e96281c4e79a81bf504d812c4940803e318b7d6389197ced05787bcb9ec77967eee978d72df3753b8dc37045b5da6d238fb96acdeda26a9ebebf6827be396465956b63b00b9861ef851d5e798b835d02a5e95c4fe5085b3e3ea6
  | 7, 0 => 0x1a8af6b41a48c7521a0c5e5619f69888197efd7b197aa686189bc921185335d217e67a601784611817586137173498bd1720c06616c65955166a7183165ad6cc15e9d90c14a45fff1451c2091424bc5813c0d07813a7c4601388f753137d159a12a98643127e36851276b24612413e11120d0f3e118dea88106802620f6311460f06677b0e582bd30e56672c0da617cf0d4159c70b5aefaf0af939970a6e173a09c381c909a77f170983d0930979dcf508a64f7f08a4efb70891d3ec0821f78a07f26d740786484906f32c2d06d3b6a90630f1ee0587632c05521b860520cfef02e0d1cf02d6b59702ca036001e77f2b019b0ddb013492f700e3454100dc2c9a
  | 7, 1 => 0x421dfd1940f555e2405479233ffabab13fe037683fbc4e273e1bb1053e18f4f93e02b9c43d1c3c493c044a973c03ba45384806aa36ec909f363c57ed357fa902356cfdb33547a6eb352f18a33509f69934fd8f94339db1983254bfcc31bb502d30f8a76830c18748305d900f302cef5a2ef735512e36586b2e258d8b2d59d1b12d4537f32a70aa202a5860ab29e34875286a6f3627b71d7426dc207424f6a6f124becdcc2413e44d239816802311530a231151c2211c5a1e20d44a15205a86d11f83d1e61f56d3ad1f3951a11ecc99401de4bfcf1dc784f71d8755cb1d619fb21d2dc02a1cefb7121ce133641caf01861b1c2f171ae703f41abfa9ea1aa4a199
  | 7, 2 => 0x6cf2899a6c0f49c86b9b75ca6b61ab236b2b204c6a7005b969c4192169374aad6810395f67bda4716666e74465dba491658014e56577486764d7fc5963e5b0c063e0daa363d7187c62fb6819629bae85610eab2d6062d4eb5f8d5de55f03f7c25e21f32a5d3951df5d343a3d5b5bdba75a7504915a2bd4aa595d752759286689577cac46554f9bc454907275538b836450c39b6d506ca4245064a2c54f54d3964f492cd64f0792e54efcab694e88d74c4ddbe9034d21f0954bd606374935f30749230de648eba98648820a89485aadf047e02f1c47cde188462d448b45553f884367ef91434962544345535f43167a2d42f433864262d82b42502cdc423a67e4
  | 7, 3 => 0xa5e5b191a18251f99f63ff729e61534f9e5a14da9ce6b1039a71029c9a70e3e499afb32399a96ef6995350c8983266ba97332a14969a3d86962b441b95f2243b95cf48e895519d4a9370edb7910f40538f8483a48e8f34b98d2b7cd68c5bedf68b8f22ad8a285035893c0e0688ad600586992ff085183b3b84f56da284bc4dc2847892e4845c7eec83e6ed9e838f1b928248d50280f07aa6800a23d07ff958f07eea365f7e938ee87d9250eb7d91a5347d595e407cfd474b7b9602357b6994847b11d3257a12c5ce77586f6a764c925c73f94fba73aa35b37327865f727fd650723aadea7202d4c570c409cc6f91882b6ec382776df680d76dc9ac696d80e6b9
  | 7, 4 => 0xee5d5774ed380f63eba55a48e7c5efa0e66b5aece668c321def2bffedbd33bb2db78bcafd769e0c8d4a27a0dd3931bb2d346d65dcfa948adcefd55cccd3d5fe9cac966e9c362495dc2b81642bcbd804ebc64072fbb217bf5b83ab2a9b678c9cab5f12616b5a4d64fb5333062b3c7609fb29aa452b1998ceaaf53348eac8a6657abf439c8ab3b19a6aa892741aa085ec7a920f00ca7fb56f9a6ccad21a640ce82
  | 8, 0 => 0x38b5980336e56d9c36749073360b26313509f69934f24128340a2dc33375fbca326090e231e4c1ee31caa44b2efa42272e8161812b6edaf12b61d08528c93b4a2603f20d20e76f151f6c42e51f54e0291d6cc1251cca14431bfa5e071b097c1b1aea0a4d19d9378519cec22117f80b7217beeb92179e9253165c071915dc6f6415c9f8f4155c76d3153db50e143b447a13e03d4013d5d67113753dcd1203cd3d118dea88113370610ebf39420ebc67fb0e582bd30dd52f760bfe0a830a944c7d0a7c280e0a79ceff09b19a350959750709362f25090539cd087bdfb407c4f17b0630f1ee0542e9eb0335e21d02ca036002364b0c0207384501dbcf0801203cb5
  | 8, 1 => 0xaba72f48aa8f5ebaa9167427a31aba409e7fde839e5105519d74f30899563c299953801d904481bd8cf5db518a31c075838f1b928216ab98805cdfa17ff958f07b9511f578bbf1df789c2ad678684b4e76ce82737546e97a74b9889f712eded3712464306ffb47d66efb5b9c6ec382776db13d6a6d9049156ba28d86698745fb687be4eb670c27f96633c4bb63e0daa3632cf8985e1b5cf35cd9d4965c5a729c5a659f5156cab36256bc14ea55eec6f455ce8c7e51e8ca485169f3c25146eedb50a5f51e4de3229848729a874732c7a1451890474464ac9d43007ac441a5e6103ff68f7c3f3c68383ea9d6383e8e344a3e70b6583e050c1e3bef7fd43b7a38d3
  | 8, 2 => 0xf4ea3e47e7c5efa0e6c9add1e052c65fdf2178c2db78bcafd9ce1a0cd64c5e49cd75390ecd3d5fe9cacc134fc749d4ecc2f82f95bd29a123bad4500eb83ab2a9b6c6f64c
  | 9, 0 => 0x904481bd31caa44b19d9378513753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1043208060864100d40c8200
  | 6, 0 => 0xc0990400c80488000064081068c82008c9904001a32080024641003148c2000d118400002304040064080858c82000019020200410406b264100230022000d190400c80588002c64100058c820001190400023208000064080800c81026402c401503208002464100000c8102001902048c4348000c64100000c8102
  | 6, 1 => 0x9190400003204083464100000c8102c29904001a3208011801100068c8200001902020032040800460812300220003190400c832480182461003200e20000190204c8510802b2641000008c10100190204003204082464100000c810100190202002304040464100000c81010d190401593208000064080c64c8200
  | 6, 2 => 0x190205853208000464100000c810182190402003204042464100000c810200190204163208000464100048c820000190202c832480000640808088c2000019020416320802a264100614c820084990401593208000064080818c8200001902021232080000000000088c200642004041a3208003464100000c8101
  | 6, 3 => 0x68c82000019020200000006a064100000c810200190202003204051809100068c82000d118401853208000464100008c820001190400003204040064081018c8200
  | 7, 0 => 0x118200003204000c641000008c10064280400000000002c641000000210000190202000000000000000800101020019020200000000000908000000000031904000032040800000010000000100000000000000000000001000c810100190204000284000000000058c8200000000020000000400030800008c100
  | 7, 1 => 0xc83008000c64100000000010019020200320408006408000000000000000040000000800000000000a10000000004003204040064080000000010019020200320408000000100104101011184000023040400460800000210000000004000000019020900000c810000000002000000000064080800c8101
  | 7, 2 => 0x1182000032040034641000000e10000014200000000040064080008c8200001902000023040800000008000000200000002000000040007080000c8102000000040032040000640808000000000190200000000080046080000c81000019020200048400006408000002100869184000032040000640810008c101
  | 7, 3 => 0x42000000000000000000000210000190200002304002c64100000c8100000000040032040000640800008c100001902008132080000640810000000100000002003204080000001000c810000118200063208000046080048c820000000002000384000000000000c810200190200000000040009080000c8100
  | 7, 4 => 0xc200000000000000000800c810200000004163208000064080321502000019020000000004000508000000002001902020000000400000008000000000024200000084000064080800000010019020200320400346410000000002000142000000000190649000008c10000190204000000040000000800c8100
  | 7, 5 => 0x2c200003204040000000000c810000190204002304000c6410000000000000000020032040424641002300a20000190204002304070864100000c8100000000000000000800000000008c100a4190400000000080064080068c8200001182000032040800640800000e10000000000002304000046080000c8100
  | 7, 6 => 0x24200000000040064080800c8100001902000032040000000008000000000000001003208000064080800000010d1184000000000000640808001210000190200002304000064080000c8101000000020032040ab2641000008c10001190400003204000000000800c81000000000000000008000000100000000
  | 7, 7 => 0x190204000284003464100000c81000019020000320408006408000000002001902020000000000460800000000100000002003204000046080048c820000000004000000080064080000c8102001182001a3208000046080000000010019020518320800006408032145200c29904001632080000460800488c200
  | 7, 8 => 0x320400000b080000c81000319040000320400006408000000000001902000000000400000008008c100642a240000320404006408000000001000242000003840000000010008c10020190400003204080064080000c8100000042000002840000460800008c10200000003413208000064081000c8100
  | 7, 9 => 0x4003204080064080000c810000190204000000040046080068c8200
  | 8, 0 => 0x2000000000000000400000000000a10000000000000000080000000000000010019020000000000000b08000000001000000020000000000000010008c100000000040000000800000000000000000000000000000080000000000000000000000200000008000000080000002
  | 8, 1 => 0x142000000000000000000000000000190200000000080000000000000000001c200000000040000000000000000000c200000000000000000000000010000000000000008000000100000001000000000000840000010800000000000000004000000000000000800000000002420000000000000000080000002
  | 8, 2 => 0x38400000b080000000000000c2000000000800000010008c100000000000000000400000000000000100000004000000040000000000000010000420000000000000000100000000000000020000000000000000000000200000004000000040000000000000000002420000230400000000000000001
  | 8, 3 => 0x2c20000000000000000080000001000000000000000000000000000000000000000000000000009080000000000019020000000000000000100000000000000040000000800000000000000100118200000000000000000800000010000000200000008000108000000000000000000023040000000008000a100
  | 8, 4 => 0x10019020000000008000b08000000001000000000000000000000000000210000000000000000000000000800000010001c20000230400006408000000002
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 41 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 41 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 471 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 464 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 471 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 858 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 848 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 858 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)))) (range_split (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736))) (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 392 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 384 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 392 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 28 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (9922630703988953138509417607308247039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_95972__k11_aux

theorem PEqualNP.Outside.V_meta_95972__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9922630703988953138509417607308247039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9922630703988953138509417607308247039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95972__k11_aux.upper, PEqualNP.Outside.V_meta_95972__k11_aux.lower⟩
