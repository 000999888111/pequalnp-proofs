import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102120__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffaf0f0ff000000a000000000000000fffaf0f0ff000000a000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffefcfcff000000a000000000000000fffefcfcff000000a000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(24, 88), (25, 89), (28, 92), (29, 61), (29, 93), (36, 100), (37, 101), (44, 108), (45, 61), (45, 109), (49, 113), (52, 116), (53, 61), (53, 117), (56, 120), (57, 61), (57, 121), (60, 61), (60, 124), (68, 100), (69, 101), (72, 88), (73, 89), (76, 92), (76, 108), (77, 93), (77, 109), (80, 88), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (96, 100), (97, 101), (97, 113), (104, 108), (104, 120), (105, 109), (105, 121), (112, 113), (112, 116), (112, 120)]
def r1sG : List Nat := [24, 25, 28, 29, 29, 36, 37, 44, 45, 45, 49, 52, 53, 53, 56, 57, 57, 60, 60, 68, 69, 72, 73, 76, 76, 77, 77, 80, 81, 81, 84, 84, 85, 85, 96, 97, 97, 104, 104, 105, 105, 112, 112, 112]
def r2sG : List Nat := [88, 89, 92, 61, 93, 100, 101, 108, 61, 109, 113, 116, 61, 117, 120, 61, 121, 61, 124, 100, 101, 88, 89, 92, 108, 93, 109, 88, 89, 113, 92, 116, 93, 117, 100, 101, 113, 108, 120, 109, 121, 113, 116, 120]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [93583935628376]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0007ffe0e03f807fc1f1e007e7c39f003c79e3bfc19b3651b75affffff80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea51fffe8f53fae7fd1f9e15fe7d39f4afc79ebbfc39b3653b75affffffd6ef7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(24, 88), (25, 89), (26, 90), (27, 91), (28, 92), (29, 61), (29, 93), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (42, 106), (43, 107), (44, 108), (45, 61), (45, 109), (46, 110), (47, 63), (47, 111), (49, 113), (50, 114), (51, 115), (52, 116), (53, 61), (53, 117), (54, 118), (55, 63), (55, 119), (56, 120), (57, 61), (57, 121), (58, 122), (59, 63), (59, 123), (60, 61), (60, 124), (62, 63), (62, 126), (66, 98), (67, 99), (68, 100), (69, 101), (70, 102), (71, 103), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 98), (96, 100), (97, 99), (97, 101), (97, 113), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [24, 25, 26, 27, 28, 29, 29, 30, 31, 31, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 45, 46, 47, 47, 49, 50, 51, 52, 53, 53, 54, 55, 55, 56, 57, 57, 58, 59, 59, 60, 60, 62, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 96, 97, 97, 97, 104, 104, 104, 105, 105, 105, 112, 112, 112, 112]
def r2sG : List Nat := [88, 89, 90, 91, 92, 61, 93, 94, 63, 95, 98, 99, 100, 101, 102, 103, 106, 107, 108, 61, 109, 110, 63, 111, 113, 114, 115, 116, 61, 117, 118, 63, 119, 120, 61, 121, 122, 63, 123, 61, 124, 63, 126, 98, 99, 100, 101, 102, 103, 88, 89, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 88, 89, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 98, 100, 99, 101, 113, 106, 108, 120, 107, 109, 121, 113, 114, 116, 120]
def mpG : Nat := 0x1fffffffffffffffffffffff
def pool6G : List Nat := [95791582376280, 68425010471997, 87063806171236, 115823714982257, 115642988454500, 68407830599741, 84787708388440, 65109294864445, 86028719184738, 115685736669809, 115685954774129, 60607750559805, 95894258931825, 62867204495421, 93583935631704, 82717299268706, 51811656554557, 60608169990205, 51811958544445, 86028721143140]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 10
  | 5 => 161
  | 6 => 1073
  | 7 => 3455
  | 8 => 1553
  | 9 => 64
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe87418a2e01df1ded487440abb4f3e1fa33a49c59f971465583f5caa491915102e9e53cc1cabf4bf
  | 5, 0 => 0x712499da6fc9c31e6af18b516a0ab09c67f32cad65baa5d3609af9965f90376c5d1ffd7d5c56d7795999d896587fcddf587160d05715e75a5317d2d852e06eeb51a9f0f84e9cfc4e4cd4666a473abc7a4661ea434529942643dfaacf42172ec94164b143412681103e0f0c123cbb29823bf471f73ba32e003b80dfbf3a2b9a1d393e5de2385388a235b54386357e049a34aa179731c0b9bb318023de2f2d49d12b7875382a55aa0526da4a8025d4cf9623fd23dc23eaf6fe23c3c4bd22ce4a2e219e38e91fbdf77d1bb774a818f97d541719fc72155494a114887c1a1421e793124220db11cbbf8a0f105f750cda41a30c4c871e083c98ea07c6e39c03e5f8ba
  | 5, 1 => 0xd099c901cf3b606bcc582735cb912312cb6e041bc9788e78c8b37ef1c840fd1bc81aae7fc7c383f5c4288aeec33ff5a4c29702a5c135e126bd9babe1bd74e536bd590ec1bb706d59bb0d175db82fa190b7eecb75b377647ab3395bd4b2343f39b1999221ae327a09adfe0d1dac5fc41ba98e12a1a852d96da6775917a37dbc5da276dcd39bc303519b8d4c8b9a20b60f99aa54be94f89bf094ea03e0938ddd8f932cefbe9011263c8fb7a0288fa1ac588f3154dc8e8a083b8e5c4e5b8af450f78aa97dd58974580787e53fb5865ef8cf83b1c7c1838559437dfcb9827c7c32967bbad9c37abe13c47a5d33e8755202507510fc9d73fae18e72f8e7e77172aa8d
  | 5, 2 => 0xfebaff7afe539ab5fe3a661afdc12599fd7c8fd6f9afa69af714a689f2b25828f243629df164fd31efd9efcdeec172c3ebb6d45dea35dc38e94604a6e8396035e79f3619e3ffd305e3b9b92ee3922af2df3742cbdcbd6659dc3c381adc1a8010dabf041fda18bc1fd8a8dc4ad8293536d70a5e3ad6aeb8f0d4a4d012d456457fd0ab23a4
  | 6, 0 => 0xf16fb550ef422fe0ec867210dfdc9e40dd2607f0db140450d30c06d0cd8a8270be8d5a80b7eff590b1290fe0ae232d90a55e8130a4d64330a4588800a3cfd460a336b660a2f024c0a2e653609d210e409a901a90988ef4e093d1f6108fca6f208b1fe9f0836378b0804fb3507a2f6b80755f59907332c6607151f7e06b4a3bc069d452a06392c500625332e0621d994060e41ac05f8136c057c543a04dcc9c504c1f8bd047c4d10046cf662044564a40425aabe040e888003fd7c7e03eb20ac03bd640f035e75420352f5c202cf52a102bdf7fe029db88301e3a42201c6b55201b1e6520142aefc013d80ab011476e400c36fed0064ae74003fdc5800278d5d
  | 6, 1 => 0x1f614cd81effc8a51e6ada191e61b4741dc70ccc1d7b666a1d17d85e1d09404e1ce24a021cda30941c347afb1babb2231b2976511af83b851ad3293d1ac1d81a1a9458241a7343021a2a15e51a26196d1a17f57219fa583719e631db18e35e3f18df0675180834e917f6bf5a17e2d74317d0b5c017cdd2d617af8c681750914a170a626216acae3816599baa16564365160612f415e790bf15bfe08c1512df4a14fa7b2f14ec6e051486977c13cf386b13b16cca13aedf90138e6250133958aa132f6bf112f62ab612742501125efd8a1241f9d711cc76e711bdec381169a62f114d76641063bff3103302ca101df5500fe2f7600fb876110f1c4cc40f1a6fca
  | 6, 2 => 0x2d332ccb2c37c8112c0753bf2be8cb1d2ba9bd792b9ccf292b9862d62b8ad4752b756ebe2b628c232b57977d2b275e0b2afad7122adaf7462acb0e2c2a938a9e2a39fa402a164d3b2a0e72fa29e57cb729b2d2a029211ad02915b3842906a4fe27d3aad327cf305327952bfa27622f11275e69d9274de056270d9af6266ecbc8260a110525e3906a25d4cf9625c98aab25c1954f2554cb7b2536b3aa2510cb5824d687252492128023b224f4239133b3232f8d6f227341822242a804220ec79d21fe232b21e5123621b7d72221ae70c221a7c807214865b420e5f25220db9e5e2056379d203cf8e3202af72b1fbca1751fb82d731faef69a1f8e1c2a1f8bc07a
  | 6, 3 => 0x3ba57d6c3b96a0e83a803a563a55a3d43a0ed9d139e6a26439bfbc9839a3bab13951e11a38796d6d386e5ce637e1ea7f37dbcef537c08ebe37b419f037aecd1437537f84370e00ce3701c37136d753fb36cae310367ef6c73651b677361e5bff360b2b453603aac235f4c8fe35d42ab535bd9df4357e29eb3578ff7f3570c2a8345ff81934592aad3448732533abcf26337d6904337c4276336e7df33327cf0b32836c813202cc1b31e6dc2431bcaba631b87e51319214ae31829cf831551e0a314891a3310844c030df2e7730d6b87e30c21e263098c457302fb3922f74464b2eff9e062efd47f72e932bcb2e48e42b2e0a68712dcdac732d9d2c3f2d7402e6
  | 6, 4 => 0x4b8453114aefb83d4ac5dae74ac0d77b4a722e714a585c5a4a219f004a11cd2849d0324149ba645949518e464942f6364934190d48c1291f48b215a548af946f487d011348592254477e1b84473dd5be46fb478946d9b8fa460ddfb94600f81c45a37e3b44f59927447fc1c14472e946443b64b2442f1a9043be962843bc25a9438a47324355ea7f432c53cb43275890431fb6d5426ffeaa4215813c41f8eb4d41e803e641dc394641d8ac31413383bf40e14d4f406b17814061bd00404eddfe401cff2e400e07e3400009f23ffb1f953feeaf4f3fc95b3c3fb19ee43f5d9a9a3f44b7733e98a88f3e90c4c73e4643853d67ffee3cfcb4c03c1e31e33bf173d3
  | 6, 5 => 0x59b9994f59ad401459928b4f5960bc74594311d4591270ca58afb7dc57fc4064575a9cd9573709cb56ed578956e79eb956a997a356663ccd5665224a5654e22a55e58581559cdb36559010bc551a565454d01c2054ac7cc7549070f353fb021053b484b453ad18ef538d40895341ad4c5313f31d52f9d41f52e06eeb529294645248294d522f309251ec644551ab2061519a134a517aa44f5152f41c5144317650ee9c705099a16e50775d1f506f38665001e33c4ff9e59a4f9eba6a4f1ad4454ed388a14e7dc3414e748c454e5d17a64e51ef034e24ef704ded3da04db0f1fd4d90a1c04d4c8d534d4979f04d2fb3ef4ce779a24cd45ce04cbb4aaa4c658a51
  | 6, 6 => 0x6b9f54cd6b108cb56b04e2a16ab33fbf6aaff6506aa6511c6a35a7086a0f68126a01ee92695f5d54685094c267ffab8067f6b97e67d056d0677e24e46707a68966ce4694667e201765ddb53165dbb605652d77e264e5722564dc2dbc64a82ba3648694f5645b748863caebc263a37904639c27d36390d6d263283f8a6316e4e762b1c1a562b0377162a19f61628b6c5f62073e7661a895896190c4196125f8e960c818b860c7aa99602b47895f34755f5f2baaa85f1056695e91ac5e5e36b37e5e0cd01e5de44e5f5dbfe02a5d7e183f5d6f3ba95d3febd55d3a62f15d07862f5ce8f05d5c291c6c5c028cec5bbaf5365b5add875ad906c65ad6f33959bc1d5a
  | 6, 7 => 0x7ba544237b811dd87b140f0f7ad194967a5d33e879f22cdb79cd74b179aebb59799b9cfb791602f978f067a178e1058f789afcba786d715177e330d1779e7012779560b477672ddd76f073e976e0827276b15a32768d45b37603d9cc75e2df49756cf2637561782c7521280874fb239f74e94ef6748700b074725e80741987ee7403f89273bff12e73a9e979731b3a7d72ce7ef5729f986d72982f1b72963640723265c17228320a71f42c9c71d85ffc71478a2670614fc67009635a7002a95e6f8715ef6f81b8746f6609b36e18a0f46e0fe5c86dbe00926daf68826d7e0e756d5270be6c8893e66c5056c86c47bdcb6c37036a6c3342626c2bd7e76c01c368
  | 6, 8 => 0x8c0236ae8b72df238aade7d58a9c8d328a99e74e89da3dd0890e09fe8900f58288e4c34188d9454f88c4b2de887a543c87f6e24587e2fc6887cd170687ac965087a0eb9b86a28d268666e3e185e73d1185e0620785a666f68593e743858214c6852f740e847618a38454c0cb83a84674839452c18381a479837b52a9836b2d9e8350f3158350a9fd8320231382b6432282ac81648269d3ba8179ba0381746671812efffb80d3696b80a677e7809284b280648c0780054f917fc6f6717f54d1e87f4963277f1bf6267f075b797edeec3a7ed230587ebd63ab7e39b0677e2b4f1f7d941bcd7d42b9d57cfe34917ce6f0ad7c1ea29d7bea158a7bddb0237bb7e566
  | 6, 9 => 0x9a6412d09a3bb3bd9a18a981993a06fc99259f9c9858f40297ebe3769794a695976c446f9756a49e972f9be396f30bcc96ce5c5696ac5d87967f7994965c97ab965048c5961d444195fa090f9599685f952a33f29529b5e4950635669419c7a393ce00cd93cd1bc593c7f6899347b9af93440e63931e4ebc92aba07b928130a592478439922bf96791f1a50991ba4aff91b8ce5e91906872918796dd9183816791381b6090f5063290b4301790952a70908b054c906c73f4904d10a48fb3ba7e8fa8b16c8f87e62d8ea794438e8ce7af8e7bda5e8e330c6b8e03c8628df7492f8d1fbab98d01cea08cf978fa8cf253878cdb9e198c9aef6c8c413ea28c14a33b
  | 6, 10 => 0xa721b39fa70b4a7ea6c48534a69a6feea66077cba63db1eba611a1c9a5b9988ea5b2c393a5563210a4deb3e8a4b27a83a4416bbaa4282f4ca3fefde5a3dcbf9ca3b47389a3b2cc9ca3b2291aa37dbc5da348c8d7a3307d7aa31c41dea25c6b93a23c2466a237b807a220ebb0a169a27da128d315a0e07800a0d1dff0a0957acda06fcb8ca04d4a1fa038174ba01170819fa55dcc9f7dacf49f7451c59f4598c79ede44a49e68ff559e2dd75a9dbc7d5f9d809c609d6369a49d581e769d32eb259d04481e9cf2fbec9c7499f69c5208309bfd815d9bda2ff19bd9d0d69b9f7c389b346cd29b3463ee9b1930ec9b0f0dd49aeebc7a9aa0f1cd9a8f041a9a86b5bd
  | 6, 11 => 0xb851eb7cb8372cb6b8369657b7a46cafb78ff6b4b779f28fb6f3d360b6b06e5ab6a91299b6876a7ab673216bb5a1d6b3b54aa3efb484353cb43ab57db3b26acbb37d4853b37b645db36cc8c7b2d4042fb2b15729b2775780b21a17efb1c02771b16e40ecb169cf96b14341cfb0fb873cb0ea2c99b0e875bdb0aa3caab0a67efcafb24007aeff87bcaef6d2c9aedfd663aebf6d90ae83b3bdae3fc6cbae2949d0ae17ef2dadf4fb33adf40c04ad51358dad027e6cacb51c59ac1e1f1aabf6c7e0ab9f290bab8fe8bfaaf80ea6aad9e1abaa84c4f2aa14fb72a9f3d39ba9c3a76aa981bb9aa979702ea96ad81ea929af8ca907e011a800c50da7a66b6ea7659d22
  | 6, 12 => 0xc619022fc61338e2c5cf0c20c5a0c2b1c57362dbc4b2de6ac45ecc5ac4177da0c405e489c3d6a785c36951cbc333d488c322409fc31dc0d4c2f8cc74c2b34e47c23f5d1bc19e51ccc18e893ec15583d9c14d4ac5c139ab93c11ed75ac10f0bb2c10e35e9c08d0569c084ebc7c07919eec069f3a9c067ef29c0591485c001035dbf887b22bf5f408abf446e33bf191d62bee3bc1cbea661edbe4a0bf7be0420bcbdf8c20abd59a1cabceda43abcd3adabbc870b24bbf8b994bbdce0babbd584babbc1ab57bb8cca91bb887d66bb5cf508bb3f0778bb2fe022babd3c41ba6530c0ba1a5619b99f604cb9971385b96108cfb9040a8db8bdc3abb87998ceb8565ee6
  | 6, 13 => 0xd553583bd5446945d52bd1e0d4e9be3fd4e283c7d4d8304fd3ec0792d3daacefd3966e25d38d4df1d341c664d302bbc0d1df8b0ed1821ee2d177eee4d176af86d12d4ba0d12b8936d0f7be00d0449c78d02acbdad0236fbbcf9b8090cf8deb9bcec2d483ce2b2e36cd49a614cd03c51accfc3ef9ccf2d160ccb075cecc6f9fb3cc6b9523cc01d1bdcbce83bbcbcb5191cb78c11acb2c4ae0cb1e4ddbcaf63d67cab14746ca648239c9af3cdac9ac4ac8c9a55bdac983edb1c957b6aac9439cb4c91323a6c8ff3eb7c8594755c840025bc7f838b8c7d67288c7c9c795c76aa16cc73c3f11c727337dc6f4f36dc6d972a4c6d2baefc689d6d9c66764e2c640b262
  | 6, 14 => 0xe508611de4d63e11e4c261bfe490b85ae4586e36e41eeff9e41ea114e41057e9e3e2150ce3bc34a9e34217c4e3264d6de3157cc8e2fea6c4e2f4c0f1e2c6ba1ae28c2cb4e230d2dee1d5f601e12c5654e0f1e5fae0a272b6e08cac22e073acfbe04d03bfe0132e3fdfeed859dfd793c7df4548b4df411d88df2ec48adf159effdf0b6312de72e944de57a8e5dda9f980dd3019ffdd2fc0e3dcd10e5fdcc7faf6dcb7b0fedcaeb154dcabebf7dc288e5ddbcd7b5cdbb9dc2ddbb7b31cdba647e2dba0fd1adb233c7bdad8ac57da94d0ddda88d5c7da2dc1ecd8a22c28d887cbf1d7d9f294d7b6bdbad755e02bd72aecc5d71893d2d6b34734d682865cd5ba38d9
  | 6, 15 => 0xf383cfd3f3284a41f31ed837f2d22b29f2aaf290f2647adbf2564cd3f1fe3ceef1b23d04f13283fdf116921af0bd0c58f09832cbf0899abbf07f4ccbf016a9e9eff735c5efb807b7ef80c8cbeeacdbc8eea976f8ee234fdfee0be9b8edd4d8b0edc9197eed29b088ec78e24eec1f0143ec037024ebdbbff1eb82e80feb6af2aaeb47eff0eaec71d0ead0ebb7eac0f347eab56324ea550119ea2feeb1e9e9768ae9bfaedbe96cccc3e8dffbfae8c0a010e839ab62e824142ae806fee3e7d5c417e7c00171e7ac0757e759b557e74e1c97e704dad0e6e38c63e6ce90c3e6c9c847e642f1aee632562ee61144bae5f2eacce5f16ee5e5d91634e57b3969e56175fc
  | 6, 16 => 0xff9a6aabff37bf5ffed3f6a6fe9a3438fe863b2afe60258afdd0282dfdbecd8afdbcb709fdb10b5ffd58ce12fd0d8f54fc8ff7dbfc74ac1afc736538fc19f2fafc038ea8fbdd156bfbd29624fbc104ebfb9eb0c7fb850963fb677574faad68ecfa9a7e07fa830bc2fa64c436f9f1ebe6f91d2c56f8e05d2ff8ccdcb9f849f5ecf84793ccf80f526bf74b0d6af725104ef6bdedb3f6b31e28f68be660f66211acf5d78a13f5bda399f5a4e3e0f51029c8f490ecd5f468ca1cf45c81e5f3beed2ff38c6b17
  | 7, 0 => 0x5154b0104f27c6e04de04dd04d30b6e04d04f7504c8ed3704c274a204bc783904a7d7bc049def2604780a03045ad59204597f0c044817e3043c606d04359a74042cac6f0414915903d1490503b6601303ac647f03ab2eb503a7348603652a720357ab1f034f34f6034829b80346024902ff5ee202f837d302d75d3202d6b59702cf52a102c3ed5002c3a51a02c14a7a02bdf7fe02af43b6025be685023627df021ca4f4021931bd0209e45302040bc401db182601d9bbc601c0a2e7012c01f601261974010f314d010daddf00fe0bba00e3454100ddacaa00bd337000a5aff2008cadbf0078e0bf00662668002bd69100162e7300086ca60003bc4d00026d3f
  | 7, 1 => 0x98f4acd098c97f2097dd11a0975d7d209717e6809380fd40929abb7091783d6090bc32608ff05a508f56b6408f2a5d908c240fe08b86191089a90f10891d3ec085b41480858b50d0854b334084fcf620827b3a1080ed2800804a4110802870e07f001d107c502a807c4f17b07c0ec4507b3f6a5078d61bd07783f8507778738076ca8b507689f950752c675074f5184073ebfe6072f7f9a071cf1f5070cafe00706b2c407053bda06eb86ba06e6a5af06d7211106cb4f9006be0edb06a079db069dc2e006931115067f112c06702c4b065e68670625332e061fa530060b2094060a6a3f05d95f5205b0d54a058821c3056a17320562d82e053fd139051cb453
  | 7, 2 => 0xe9bbe830e945e780e657e930e41ea2f0e204cb00e18e35e0e150fb00df15b750d69f8b30d4eb07c0d4d708e0d4d055b0d30c06d0d3044cc0d2a74c50d16d6460d16b74e0cfc52f40cd582ae0cd464e30cd142340ca89fc80c52c6710c51f0e90c5044100c4aed7e0c49e7480c33e2950c1ed5c50c19d8830bef28760be626c50bb1a2c40ba8d67f0b9faaee0b9cd77b0b802fe30b5267ab0b37ca880b36d09d0b1def470b139ca90b0eadac0ad222a80a9c659f0a91bd830a8910280a7fa2dc0a6e173a0a5779500a4d64330a43a2c80a3ba75e0a3b04730a35e04f0a16031a0a15f3e70a03363809f56c9e09edb71109e8b8d709a901a90998f67109928d3a
  | 7, 3 => 0x13070f6812f4614a12e1a7ed12ba189012b27c0d12b0971f1297dbf81280c4e8126ffbcb124f981e12373fbc12344f2212267b1d12244500122108601217d218120d0f3e11ff049511f26d3511ec4a0911af082f11a581a2118e63921184775f1171bb401160b51911542c771139cdfc1129b4bb110d86001104bc0410f01bba10e7060f10d7525610c2f50510b3a9d910820ec2107bd7e21067e67b105de9a910516370103489f210172326101137b31002ae950ffd77280fec53740fe849b20fd0eae90fc028090fa5401f0fa26a3a0f9faaf20f9f9f670f72007b0f53efe00f4dab8f0f3ad1d20f3385cf0efe9d130eda3acc0ed2e0510ebc0eab0eb4685e
  | 7, 4 => 0x17b81d9317aac0af179f56e0177564281771ffda176dceee175e0d31175808f01720c066171b46a817115e69170a4a6016fa6d0e16f4d72516ebb48e16db87d516ac241d16917be7168b64661677a17616672ff0166030cc165ad6cc165248d916454f52163d2d17163044fe162304d0160187df15e7beba15e1007b15cdc5e315c9631715bdb96715bcb09215b02ae2158ea45c156c1f631557faf415398ceb14eae91714e9bf2214c20e4a14a271321499daaf1494bbad146ac20b145c0fbc140a07a413f1825713e7346713db80c413cca60e13b0044513acb307138e48961384daeb137d159a1354b8f5134d365e1335302c130fd46b130cb9c813072f08
  | 7, 5 => 0x1cf51ab41ceaccc41cbc460c1caf01861cadccc41c9ceba11c8e841f1c71e4881c717e891c6614f51c3f3a7e1c355ec21c2ddfdb1c1b4f211c0da5871bf5e1041be5404a1be51b771bd7173a1bcad3701bbca6341b93884a1b7e11681b77b3c31b688d7e1b675cdf1b5661351b411cdc1af83b851ae869901ad7126d1acadce91aa6076c1a8ed1bd1a8af6b41a44a1e41a35a33b19f6988819edad7f19a4fbc219a3b79719a37236198ad64219724b941948a5cc193520121931313f191fe1571914d01019011df918e4ea4e188bb0621874ded01865da19183977af1838238b183573b718277459182592c01815c0da17f3691517d3ca0017d0b1b817c0edac
  | 7, 6 => 0x21f97daf21dba33e21b89a8621af3d442192358f2182218f2174f9112165feb721330ddb211c5a1e2119934a2111d2b720f3be7620e5525020e38a6120d44a1520ce6be520c57e8d20b16fa020ae554020a9d5a3209f5c862095c482208cfc25208cecac2086e9f02069a9e6204a2fe520452ef7203bddc5203127332014f6c6200b1fe4200418631fdd55ed1fcb55db1fb9b8941fb1783f1f951b0b1f93653c1f8a97fe1f886d861f5c86281f53d4e01f4709081f303c131ee836561ed15e401ec9a6f71eaaefd41e77574a1e4bb9171e2ef8a01e21ba521df8bd821dcdaff31db97ebd1db1811b1d9eec041d8e46ca1d5cc8fc1d48f2521d32d2dd1d20a062
  | 7, 7 => 0x25e2c83b25c807b9259602d1256d331d254d36b025490c782545fcbf250731e924d6872524c6e28524c6d80924b2ba8124a7126b249ed5922481a9c52465667b2463cb9e2459f992245979bf243766e5241e76af24122c4323f4142323e7ab3f23dab2aa23daaaca23cab35323ca97f723c8618323bd4c1023af8cc423aa15062398168023622185235ac6542357e12a2356b2fa233bb5892333e8cc232277eb231f235d23126617231151c222f80cc922ee679722df83e322c8616a22c7363022c1d5fb22bcc22e22b3a1fa22a52c90228d49a2227764612273bf532271615e225358f3224f0a2c222c9cde22296db422290fc9221f1fc4221de1df221d0249
  | 7, 8 => 0x2b895bc02b7008e12b6264c42b5ace292b57f9062b4fb9e82b4a4e572b45d55d2b2ee6b12ae907422ada42132a9d14172a994cca2a6230c02a5c92ff2a52b6292a2b1e1129f1fcab29e3487529e0b7ed29cd4a982992d30e296d4243296ceded29689b07293cc1c129118cb729018c1128e7344628c747de28b5726728b48a2f28a985ec289455042891e9e228727a44284616bb2822d25f28025eef27c49a3a279ce962278b7ca52773b8db277030e4275ec6032757fe6827531fb9274327e327006b9226cf67d326c083d626bde4b626aad17526a0a84a268b5817267a268c267858ab26668a43265d76572648ad60263ee7db2636069326089d1526041914
  | 7, 9 => 0x2fa77c282f996bda2f8cd8d72f81dc8a2f60310a2f4f3ae72f40f00d2f39a0782f3605002f2ce4cc2f0f61bb2efde7d02efc0c8a2ef0ab1d2ee22eff2ea2529b2e8511de2e7a9d432e7522b12e51cea52e44bd4a2e30869a2e2d98992e1b004c2e17c79a2e06bcc32dfeff862df7d7e62dcef4e22dc2b55f2db8c1c32da938602d9f7a2d2d9ef2452d993d4d2d964cd22d8fa4172d6bd8602d62ead42d5fdab32d3aff422d2626e52d0bae422cdd6e902cd3970b2cd197e92cc6e9a02cc663a72ca25c9e2c9af34c2c8c0ea52c76e7bc2c6796e52c63ab812c566e082c5210522c46766c2c3c23272c0395712bd5c8612bbf38c12bb7946e2bb254ba2b94210e
  | 7, 10 => 0x3421fcfc3407c4b833f4f10c33be657933b17f8a33af252d33acb2ed33a2557d33a0c5fd336bcf10336456b533488212334864763315346132f7a62632efd1de32d9ddf032d8423c32ca9fd232b82aad32988ce53293c93d329185a732869453328181fc327e91ab327dfa05325fc72432574ada323e30763233e70f3224facd31edf5b131da967a31ce770331bcaba631b571f0318250eb31812031315a423430f8a76830f6cd0c30f3381a30ea050630e893b330df2e7730c1874830be6335309f5c53307aa7fa306f2de53056d5993052aa5d3051f2103029bc5c2ffe65202ffdb8462ff1a14d2fe11d9c2fce003c2fc5a7dc2fc206492fbed9f72fab20bf
  | 7, 11 => 0x384ca3fc38460891382e5ab838153caa38064faa37ed4d1737e6f41937b64ad337ae2da33796dffe377e8072377e35a0377d25ba37754f5e376e87fa37410ef1373dbb21373c43c537235dc337230fee3700f8c236fff84636f73e8c36e9b4de36c2c61036b8760236b64cf136b585e236ae235836a54b32369f19953691729d366f70bd3652973f364a85543649fda2362f450036289c453621d650362166ce3615600935dbc0e435d2ac5935cc9a9f3582d5673575812335681f303547af68354007b03535c065352c5bc1352a87163516d34035092fcd34fd8f9434f5a8ff34ee810e34d458c734b1ebf2347febe2347ab70e345ff8193441319e3435bb98
  | 7, 12 => 0x3d4e2d983d3953f53d306db33d0b30453cef58803ccbed2f3cb5178d3cabcc2d3c763adf3c58ab683c3132a73c2e3a943c26095c3c1464d73bf9ddf13bdd40a63bce382f3b909e543b8dcaae3b772aa23b75dfd83b7246d03b6cdcb23b614e5e3b59e4a73b56b80b3b30234f3b0369a73af7f12a3ae77a163aaac2103aa93c183aa6996f3a9dbba63a9548e33a77a7713a6dfa2b3a6769953a6750383a55a3d43a3fb75d3a292a323a12801f39f0b0df39c3ebeb39bfbc9839b5888339919f9639886664395d73d239575b63395642ba39529d45393e2975390fc926390a1faa390150a339001b7438e602e438cfb0da389266ee3881e66438620156386169bc
  | 7, 13 => 0x424e80b1424cb66c423fc900421dfd19421a610e420dede241e127b141dca50e41d1236f41c9edef41ba6c9041af5a8141a3b49341a3afcc4173eeaf416478b34164619d413e9ec74128b858412490f7410fde8f40ddf0d540af3918407127ea406ff8b6406732c94062af314043898640383abf3fea01423fd7371e3fd4d7e63fabc81d3f66c3a93f61959f3f565a033f4384b93f1d89ce3ec2225c3ebace7e3e9e3d9f3e9706b43e87621b3e59480b3e5784fc3e466f023e43a00d3e29e5f33df1af803dd2e63b3dc553ef3dbcd7213dab0aa53da1925e3d9687c23d87793c3d8468aa3d79f0be3d6d90453d67ffee3d6446dd3d53f6a53d53b7463d536e2e
  | 7, 14 => 0x484fadc848471d16483e998a48367d1547f5327947ef523147c2e0ae4793b53d4768ab4147596af547227eea470492d146ccef2a464402d346343317462622b546250cd246235d2a4612e8ec45ddef0845d8022045d30e8d45cf858c45cebaee459acc524598f8e745744023455f45b645553f88454df6fc4535d5bd452fd3f8450e38bb45021bed44e8105f44c5664a44a83e8944a53e48449cab7f44832c87446036eb44376a15441b4f5a4405252043fe618743f750b643ed5e4243c3903843b758b843aa0ebe4380724443595ccb434e2aa44345d1d14345535f4303b9b342e5da0542dc098042c2226042aa23dc428bfec1427d6d00427d186d425cbab8
  | 7, 15 => 0x4cafc42b4ca848e54ca055284c85004d4c83a5fa4c76b6584c5cf5284c4a486a4c44d5cc4c33e35d4c311dd24c0a60d84bdc2bbb4bd606374bd466e34bce520b4bbd0f304bbd02394bbb928f4b96cca04b8645984b5bdbda4b1f58a54b0b215c4b0369744b01ae4b4af7ca634ad8304c4ab5ff314ab3b23d4a8dc97d4a80849f4a77870c4a759d3c4a6df7934a4f16544a2528ee4a1cc89e49e766a749e1d71549dd75b749c2e74149a100fa49a0396b4982a83a4974c0474970e2f8496638ed495d7fa1494dc8ea492d72574928c800491384b7490117cd48f03d5148eba98648d1af4748c35a0a48be5a6148a6f85548a0f85a48a074f0487e9e8f485aadf0
  | 7, 16 => 0x5215aaac5205269551f3d5ae51bceae6517d032a5149e0dc51326014512a4ed8511e7b25510595cf5105728150c727dd50a895735091884c507963dd507303e0506770fe5052a9ec50216f3b500c4cd34ffccd404ff74e764fee32ef4fdc9dd44fd24aa64fc893494fbbe0534f9b58fd4f7a0c0e4f56601e4f3dc68f4f3155844f2366ae4f2321da4f0792e54edfaee24ebd87044ea913474e99447e4e8b04ec4e532bff4e4a20334e28f4034e14607e4e04f6154deb8f024dd2f6ac4dd0c4fe4dcfdff64dcababa4db334394dac8f334d9dd3c94d5727714d51dbb64d4c8d534d34ddb04d01fe044d00fea84cdeec904ccb0feb4cbfb1264cbf4ce24cb0d6d9
  | 7, 17 => 0x56b3e7e0569d4a9c5683a338567d76b85670b7aa566cd1dc56659ea356522feb560077d45600458e55ef0f1855eca32755e5f96d55d653f155cf124055ac02c155a240695584b287556ef3b35569db405566d9d955662b085558871c554b873755373103551c3740551bf51d5511d2055506e36754ff352254f180ab5497707f548979ee5476faa3546efe655466d701542b245f541b6db253fe502253f4d42853da855c53d69f4a53c58bb153b74a9a533d8a495336fdd7532fa475532dee8453197ccd5302960f52ffcd5b52f635d452effc0552e892b352e70f8f52bede4352b1128752b0354c5283bea7527949cb52747b55525f0f315229e092521ba068
  | 7, 18 => 0x5b2b97465b21f82e5b0f29b15b0e71645af9d14a5ae63bb05ad6633b5a9e3d925a9d9cf05a8818315a659f515a50481d5a42c9925a3f1ea55a38e5075a25d2055a0910cb59df87b459df749a59d3124059cbb91359cac03a59b96e7759b50b985998ce0d5991bd9f598bd12758e64a2c58bae34858ad262f589054c8588f44ed588dd5fc5843081a583bc26958309b8b582e95fb582d2a59581dde97580fd1b7580d9510580087c357f8fe9357e3f66c57d852a857d6bebd57d5f08357beda3057b16f6b57a08b1357896fd057836091577cac4657725e565744d1d6572ffa5057105f8757070c4f56fdf7f356cf2e8f56befed256be6d8f56b52cfd56b5173b
  | 7, 19 => 0x5fc444005f80e1005f57bf115f37d0405f094b695f0410315ef28c9d5ee1b02f5ebe39515e7eeda35e7a70745e5e75555e5d0f175e2af37d5e240f755e21f32a5e2052c05e168d085e0501665dfd2e695de5ef405de47f655dd449385dc8ebe65db4ed4b5daadae75d81b6995d448e255d3068ad5d2a089a5d2738d75d2039a05d1f060f5ce23df75cd78c065cc5affb5cc574705cbea7345ca815a85c8581a55c6f06355c5f392f5c5f2fc45c4483305c37febe5c1310b95c09abb45bff5dc45bf9ce315bf3cfaa5beaa7ec5be9bf4c5be1c1aa5bd7019d5bd210fe5bc1c96e5bbb63e35bb5aa935bac8a5f5ba452125b7aa5f55b72c7095b5bdba75b2f385c
  | 7, 20 => 0x64b2fce3648d6d046482b77a6451957a643c4cfc643bb936642d2295642b931f6412c20e63fbefba63e729b463d9fb9863d7187c63c66b9b63c01e0763a10d9563963ac563794d07636e8a92633e0751632c73bd630aa4426303950a62fe977f62e1516562dd408f62d1bbfe62d0306662ccf2c4629bae85628ff35b6236c44d6231c63b622700646200f11861f799d661c4ca0961ba7c196193ed256160324b6135c44a612176f461207369610e0eaf610723526105ed1760fd27c860fb6aa460ed95f060c7496560b4ef9f60927ba860876a4b607aee0f607552796066503d60633bfc603392ad602730d0601fdef65ffeb8735ff81b615fe8db155fc85b92
  | 7, 21 => 0x6931d8966929a8e768f996fa68ef120d68d0fa5468cf74db68c8a28a68c8312968c4d85f68bb46466889e0736884795d6881d34368428afc6810f87c68055a7e67f6d03567ed2e8267d0742167bc2ba967ba188f679e9220679d2e7c67886c8367828600677aa85d67708fa767626fc1675f9fad675cdf6967506bad67429e446714e3fa671368a267092b4c6706b16a66ce469466c92d0466b227d966a7d9e9669225b2668d86cd668c6516668c1d896688032766645d6366545b96663e0670662ec62465f834e665ed416b65cee4de65a3f96a65a37ef765a24d6f65a07173655cc679654f566d653b971b6534f21a64f8315d64e7d4c564e4a61b64dca5dc
  | 7, 22 => 0x6e026f156defe4d46def1a866dee6d9f6dc9ac696dc6791a6d9071996d85dfee6d7e288e6d5d975f6d5cf94d6d3548756d0f56f16cfe579d6cf2dada6cf2899a6cec92016ce793366cd6c8606cba44456caaddd26c79d2d16c75d7646c4f90426c3955c36c1245356bdbbe3f6bcc5de36bc734426ba53ddb6b91a0936b9178b06b828e3b6b7f01cc6b7def1f6b78404b6b71051d6b5e86cf6b47c2456b34f9f16b1de3326b12ba756af5956d6af397156aeb39ee6adf05166ad9efb16ac05b686ab70fe66aa9432d6a93f15c6a91573a6a7750716a5d6d8d6a5b11cf6a19099f69fb154c69b504386989a0f66951591a694e584d694b92c2693f1fd46937a9b7
  | 7, 23 => 0x73528da17321822a7318b3507306cebe72fdd24672fb49e772f0c8e172cc7d5d7265fc27725d13127251f0aa724f2b1f72395a8872311bb1722e46e5721a9db0720aae9771deeb4971a14ffc7199e6aa7192bae5717cb6c0715f0c547154dd3a713c407e710157bd70e818fb70dfdc7e70d4c4cb70d40c7e70ce1c1070c409cc70b1481870abd6ca70a9f0aa709007b3708c04e07075e59c706e710570695d327063380a7062dcde7062918c70509656703d20ac703626aa7011791f700b99306fff3a2e6fccd21a6fc74e8e6fad35e56f61bd9c6f12fad86f0d31046ed9ebf36ed078a96ebba9986ead79656e93a4626e3cf1986e3969a16e356e346e295eb9
  | 7, 24 => 0x785f88fd785591a8784cd02878431196783c078d782cf90778276393781831677816723377fcaf7477f6ef0277f3687c77e914aa77e1fdbd77e14ea977dab3ce779560b477919002776d562d7759e183775359f77724719a7719c82476f2570576ed9d2676bc47ef76aa4bf8768812b4768628ac7662a4977655c9c1762969c775e5f45875b65fd375ae762f758df98c758401bd7567283f755e06ef75490a0e7543d600753cd87c74ffc07c74ff76a874fb239f74d94f2074c31e3374ae44da747e9d50746f70fc743ee0ce74371f617431651f7400684373fcdb2e73e2558d73da92ed73a2247d7399d7b673826e1e73803e2a73728860736600f4735aef77
  | 7, 25 => 0x7d4e027d7d475ee27d3698b97d2177ed7cf4007c7cea26557cb06cc97ca1df8b7c95d35c7c4de4f57bfef9227bf5e21c7bf4613e7bda38337bc7bc8f7bad60697ba30c417ba115fd7b92d5907b87862a7b7784077b72c8097b6994847b5f54757b4e07a07b3f20127b3c6fc47b31f1ee7b2df68d7b2246947b205a2c7afef4557ae5581c7ae2c92f7a9af9cf7a7bde1f7a6cb7da7a6c2b387a5bd8b67a3819f47a1d795c7a01de9e79f31e1879ae636179a807f879945916798d44e4798b3f5379604e49795d01fa7956c48c79478440792b006d7928ffe178f99c3578bec70278bd0ef978b9629278a2fe2178975718788e60a078892d39788830f1786ac26e
  | 7, 26 => 0x8242c68c824100268229510381b3e3d881aa5a1a81a57fdc8191f8fd81746671816145a28159c9f08146080f8142ead88140228c812d36fe8122caca81123de180d3696b80cee8fd80ca7f8f80b868b780b63f5280b0623380761e00806bd0108056f254803e2e718015fd13800163fe7fefb15a7fb917047fa386e27f98ff3b7f7740317f6643967f0d5c5f7edf79a77ed8aedf7ec0c69d7ebd748f7eb695fb7eb5b3787eb5a29b7eb0bec97ea05d967e89b94e7e476e5d7e36f1407e25f20f7e1a41d17e0913087df65ff57ddc08ac7ddaa5077dd7c74c7dd0fff87dbea5f77d990a207d96e0037d86201f7d7f39fa7d71db577d6c15fc7d58310d7d4e079d
  | 7, 27 => 0x868151188676cf7186492d688645f255863b0b60860986fd860495ee85d9911b85c9a80185c8c0fd85c77d6f85ad787d85ab29b3858b4554857a9b808539a40785325e86852ccbc2852758b6851fcf6e851b1d0784e4168c84cdd4de84b54a5f84b16c7584a63bd98494ef12848f9194847892e4846c584a84648dad845ca5ad84554d61842f58ea842ce8478423a03c841fb4a584028cb283fc51d983d55b4e83cb0ce183bdb7d783bda70983b3d10983b1fbbd83af9fe383af9dc383af0ef983a9d86a8395fa128386b1e2837e504a83420aeb833e132283273451831c5d0883134f628303c5de82af60f18294d1fc8266625e82649a20825c0b8682483f67
  | 7, 28 => 0x8c7a60c28c64050f8c53b7df8c384a368c3351a28c1c911a8bef4d348bbd28898bbbbc3d8bb8ea5b8b7973b78b7232308b7186288b313f378b02c9b08af0edc38ad3e6d98ac96ee18a9f34e18a6c67b38a09ebf989fc154189fbe1cc89e0e4fd89c800c889a81592898c180c8973e9a4896d434e895b628589118686890870db88dc4f8288bb8eed88b7e00c889e29b8889a5c2c8889514788856b3a886a1e11882df26788100a5d880cee868802ad1187f8a54687ef607b87e6404787dafcde87c1a48087bd0df287bc1b07877871d5875bae168754db4c874c6a458706894b86f5959186cf900d86cc72ee86b339ff86a577988698f625868e90528687d549
  | 7, 29 => 0x9181ceca91748ace9172b72491519451912ca47d9117501e9113a2ba9110daea910866ae9105489190faa97290f6c0a690eb635490d4009890d13b0d90bc028e90b7a4a590907c539085ce4d90779954903084ac8ff1716e8faa386b8f7661298f599bbe8f561c6c8f4736618f212ce38f12e6b88f0e14ce8f0d1f5a8f0c4d9d8eec82708ee547f88ec5d16a8eb24bdd8eac1c1c8e8f31768e7adc4b8e727eb78e51afca8e446f9c8e2367cb8e1d882c8e1bccad8e112fb38e0225498de891008de4625f8dc0145e8dbefc988da15e9c8d6196138d4c72af8d44168d8d32f1478d31ab898d2739828d2738998d1a424e8cee458f8ce575f98cbb457b8cb33840
  | 7, 30 => 0x96eaa7f896cabf2796c9855e96c3850396b6da3896b1758596aa27e196a41741967ac339966adc71963e45549617017d960ed42695fa8e4195ef1abf95c5ea9c95ba774d95a90c139596f355958548aa957ed42b9575994b95738f3a95567c7d95543da99529b5e494e4d86694cd206b94c45f1a94b5fc8c94b35c5a946cd4159441725a9430861d941270829408121693f0f74c93eac5e893ca376593b4f316939192ca9388c7ab937bc7e493780742934a56b593455bfa9334d6a19331cd6c931b15cd92cbdb9a92c9a7e9928f3749927e86e4927c3e88925a7c4b9248a43492460ade91d10b0191c97ce591c827d091bbdcff91a1690991945fd991890c55
  | 7, 31 => 0x9b7673659b69b2ca9b4066ff9b33c62d9b1930ec9b0e5f319b03e6609aff38ec9ae44e4e9ac7f5119a9a9c9d9a98a4469a8f70539a8db0ae9a82171b9a76712c9a74c3bf9a71029c9a5d01ff9a552cae9a4351489a3a2cdd9a383f6a9a3551279a27bba49a1ae87b99f0740999eba47299d72d4099d39a8b99b0484c99a96ef699a7df6a999e74a4998ff0809969f8b9993a6305991a769d991863309907b8ee98df513a98d5e95c98d142879886f9ef9876011e985a6d16981c1dba981a16b3980233ce97e1972497d5e87897cef76497acbdb1979d3146979656a29758bd079757991a97457b0a97332a149732de309709a1229705bda697033c9d96ec295d
  | 7, 32 => 0x9f73db939f4f3b7b9f2dd7079f2837459f1579969ef5815a9ee8402f9ed902429ec525f09ebf4db09e9bdbea9e9a6f8f9e937c8b9e9036949e88e1079e8812ed9e83c1c69e7e74ea9e65b5139e5a14da9e57715f9e522e459e4b06549e2165459e1e2fe69e18a1319e176ecb9dede79d9ddcb58b9dbfc3e49db3b2ca9da4174a9d693aad9d66ebda9d581e769d54cd779d5096479d34bbb29d1992669d12b76f9d0baa739cf785229cf576d99cdad31b9cd746069cc97e4b9cc7ef319cbc98229ca0039b9c952b279c8253ef9c7f54e09c663a479c5450049c542b6c9c4deb449c33970f9c21bfd99c1267809c115c8e9bec02c39bcb33b99bab27c59ba2ed9c
  | 7, 33 => 0xa443ff5ca3f43a8ba3d4c7b5a3d3bf86a3bfc2f4a385af78a357bc29a32921f5a3120dc9a30dbbeda30438a1a2febe36a2fc614aa2d71065a2d4b0bba2d128c4a2c66c52a2b7fc6fa2b3e0a9a29e7d11a2849ca0a27fa515a2410fa2a23c6f93a23591f7a2202828a209c314a20951b7a1f05e96a1eeb564a1d88848a1c4a359a1bba7cca1b8e86da150e0c8a14e09a6a144e972a13bc272a1237ddaa11191f4a0fe42e3a0e07800a0d1dff0a0d1c293a0c97d86a0c294faa0ba5741a0aa0458a0a87e25a0a21810a06ecb91a045b5dfa036c11ea03607f4a01408eba00950c0a00816c6a00213b19ff432fc9fdbda659fc25e919fb367a39f9db1289f7e5b96
  | 7, 34 => 0xa8d35f4ba8b2df49a8a9aaeda89346d5a890d603a8511e5ea82e5aaba825fb50a80d0559a7dcc229a7b9e47fa7a9eb0fa79ffceea7642426a72c74b9a71f529ca705b2eea6f4aca9a6f0698da6dfbf41a6d67604a6b3d68ea6a2b598a699e0a7a6971700a696b787a67d49c5a668c145a6639c7aa6572f44a638dc61a62bfb76a61fc95ea616e4bfa5fb676fa5f12649a5ecd2b1a5d11986a5b70c88a5b5c75aa596f8baa586cc79a56db6dba556f62fa51066fda5034202a4ed4832a4dc1970a4d55030a4d3afe8a4d02f53a4cecc16a4cde5cda4c3c76aa4c3b778a4bc5e18a47b80d5a4749d93a46ae2b5a45feeeda458f83ba454e127a450281ba44f2b4a
  | 7, 35 => 0xadf40c04addfb1cdadc0bf04adb20ffaadadb140adac159dad97e07ead8f2f48ad76d7fdad5ae6cdad555646ad5428b2ad49e388ad46c322ad3a037dad3007c6acf5c393acadb6c1aca577b9ac9d4b7eac6cb7b4ac65e7a8ac5bd2c7ac564c50ac52b293ac523555ac2c6002ac2a84c5ac262f19ac16f3faac124d99ac0f724dabc7603fabb50135aba94887aba17a17ab983b43ab8fe8bfab8d39dcab658904ab4f7075ab392a54ab35482eab2b35feab19564baafa63baaae7b580aa9420a4aa8bcd7faa886d96aa5056b2aa1d5a1caa196e1aaa0b4670a9f833afa9cdad30a9c70475a9aa8a22a95088d8a93de178a92d13a9a8faef52a8e27163a8dbced6
  | 7, 36 => 0xb25f9167b25bfc39b25936aeb22ba021b2115aa0b2050e1db1ebf15eb1e2dbb3b1d82ae6b1d6f7a8b1bad7c1b19fc955b192b5c1b17be717b16681aab163bc1fb14d5fabb14d27d4b140e70eb134eff2b1311f94b12d927fb12b8a76b127d47fb125e16cb0cee992b0b64245b0aa5684b09778cab096b845b075d334b07079ebb05ddf64b03607c1aff6235bafe89d7eafddf874afc34b1eafc067caafbc9eafafb84acaafa7a811afa095e0af95b2a8af7d8e39af7c2f46af6debc9af607fceaf4ca8e9af2f93d3af2f0684af18598aaf12edf9aefc269baee3f1d5aedc33f9aec80526aeb1f0d4ae999dc1ae996afaae34a141ae322b3fae128cf2adf88a58
  | 7, 37 => 0xb7ac6cb9b7abe818b7a1f54db78e6097b789a7bfb787051bb777c4cfb7774a5cb7599c14b754e947b73ee03cb73af671b72c1aa2b71eda74b71603e4b7105385b7103733b6fda06fb6fad843b6c80653b6b87180b6a478edb6a0808bb690892eb678c9cab6783b91b6608a90b659775cb63c00ebb5f57ea1b5f12616b5ece8e1b5a4d64fb5a47420b5a3bbd3b5a174f8b590f1f0b587cd94b57b861fb574d8fab56e394bb55bb435b5582c3eb532e75fb4f05d68b4b86120b44a7f75b426320ab4098ec8b40281c5b3fe8132b3dd09e5b3ce7facb3ae51b1b38e477eb358ba44b33107d2b32a3428b3098fafb2fada39b2df2d80b2de4f3db2789a5bb2754e97
  | 7, 38 => 0xbc2492bebc1030f8bbc864ccbbc5da1cbbc40b66bbacd4a2bba7e2a8bba287ddbb9e36b6bb8dba61bb6018c9bb45732dbb3418a8bb25247fbb173b15bb0ba955bb08f23ebb0557aabafd744cbade83e6bace1b3bbac6341ebabe8c3abaa00935ba8cc0ebba7e2584ba4f30a2ba307dcfba2a447dba1a5619b9f1baf6b9d1c433b9c542bdb9c482a4b9b1511cb9a4f6d3b99d2edcb98de3f4b986a9a2b966b376b951b987b94cd0e8b9434eb2b93a8390b9375b9fb9113bbdb9012b50b8d73c9cb89cf869b89c9b0fb89a4bd5b87ac837b864182bb85bce8cb851eb7cb84bc6d0b8160f6db813d94cb7e78a32b7e26a01b7dea3f0b7c8b347b7b151b8b7ae08a2
  | 7, 39 => 0xc0623325c05b6139c047c27ec041c7fec03691f8c021487bc01ffd49c010bcfdc00c683dbfeee4c2bfee87bcbfe40bfabfdac791bfb5d86fbf9f4a40bf96f89dbf8f9a32bf8a160dbf7ad17dbf74741ebf6b8354bf602095bf5f408abf5169aebf3f0888bf3a9d18bf16cc31bf07a02fbedf9ff7bedf8df6bed35d5dbec98597bebb03bdbea80c7dbea24833be7db39cbe65871dbe31eb63be14056cbe0edd4dbe006b84bdec3783bdbbc94abdb05b7abdaed146bda6d551bd816734bd67066dbd4bc386bd482c64bd0f724abd0af0f5bcdc24c8bcb82618bc8f5deebc870b24bc85fc39bc62989dbc5c52a1bc53f60abc42ac35bc37839ebc2fee86bc273fac
  | 7, 40 => 0xc526a1a9c514f071c4ffd09cc4a55fa2c4a27a40c4a1cf13c4a048c2c48c0ad6c48290e4c463f80ac45af3f8c4552337c4484cb1c43be9b6c439c78cc42598aac4198dc8c4177da0c3dcfd5bc3d6a785c3d239f0c3b495f9c3569fdbc350dc04c34f2e97c33fdbf7c3376a2fc3325963c31dbbbfc3171db2c31497b5c2f55353c2c60f4ac285137dc27ac551c268d96bc25b691bc24e5a2fc24231adc238fbbcc21db6f2c207bf66c1ef4465c1d7e97bc19e8ce4c19e51ccc19d0f9bc18604b2c1816788c17a63ddc16f202fc16ce0f6c1609695c158b9cac15583d9c13b6b54c135f097c1322c55c1275bc5c0f7b388c0c99b53c0c41093c0a0095bc07bc497
  | 7, 41 => 0xc96574e2c952a32ec947fef6c945605bc91f10f5c8f6e72fc8e3deddc8d67235c8c84686c8bc9a67c8ad304cc8769a13c871f6cbc863d337c861f688c83e3575c825cba5c820d431c8049e2ac7f61b65c7e3b267c7d6f5bac7d524b0c7adb006c7aad043c797526fc793c55ac76de763c763f3e1c75afee4c75126b2c73c3f11c731dc37c719b769c712a89fc70984dac6f4f36dc6db6c58c6b7e4fdc6ab1e7ec6629bd9c661a852c65a1b70c6423dd7c639282cc61e73d1c60f268ac5fce653c5fc4864c5f95e5cc5ee5549c5c519d2c5c2c8f7c5bbbe75c5ba0898c59d699fc59b4121c56630fac55a2346c5464492c537b917c53386e3c5321e52c52ebadc
  | 7, 42 => 0xce143b7dcdd53e1bcdd1fc9ccdcb1680cdb98a2acdb430fbcdb1a3c1cdb17b88cd9e3242cd96c8f0cd8b460ccd88a925cd886acdcd679067cd5ee75acd589bcfcd3d5fe9cd37f8cbcd333cd1cd314428cd2dcdf1ccf611f9ccd5d24dccd2bfbaccb0237dccab5ddbcc9c318dcc8a0a4acc88d239cc61c1bbcc493475cc478247cc3dd6abcc3bc999cc057ca9cbdca1b1cbc0b069cb82671bcb7526edcb6c6a60cb5fe99bcb503a95cb3ef343cb214f4fcb03894ccac52ad5cac3a190cab0b250caaacbaaca9d12e7ca9be243ca8bab1eca8079fdca7889ccca716375ca2b00b9c9fd3651c9f7e760c9f7080bc9ebfcccc9bb3a42c9b8d592c994b0ecc98c4d42
  | 7, 43 => 0xd286d008d284f4fad281b4a8d27663d3d275bea4d271b2e9d25385eed24b9753d242b111d240b5b8d202a09cd1fb5ae4d1e59b74d1d9204fd1c1d359d1b788efd1b7081dd1b12bfdd19027c3d182e795d181a991d174ff90d16d7dc2d153557bd140a754d11d97c3d10d2693d10a9143d0f9b3c2d0e8f49cd0e77031d0e5aa67d0dcd58ed0d19668d0ced0ddd0c9ffecd0b97efcd0a00e0cd0942b99d070411cd06336b0d0590796d058266fd02833bad008803ecff9bd74cff89383cfcce651cfb91ec9cfa4cb5dcf407144cf380029cf1008b0cf007eb0cefcf6b9ceb9b6ddce98c8f3ce973472ce860bb7ce7c4248ce6fb730ce2d735ace229952ce21b05a
  | 7, 44 => 0xd74b9fccd739dc77d72631afd7227789d71d3c72d70629ebd6f36b0fd6ecf6dfd6e6c563d6e62819d6cee20ad6c73fa4d6b67f3bd69e9c4fd69cffafd67fb7add6699a20d654ba97d64c5e49d633f60ad63069a2d6076318d600ba5dd5fe0f03d5f6f301d5d65817d5d2f3f6d5d02e6bd58f0a27d53c6a08d52c3a82d4fca1f7d4faffb6d4f9c91cd4e71ac7d4a41cafd4a27a0dd459552cd455c817d4550fcad43ff3dcd43ee6d4d43a5873d42cda16d428dd9ed4149cced40d082cd3fd1c68d3f0c7d1d3e8f60cd3dcceafd3d6b20ed3c3a301d3beedddd39c51fed3984e2ad382c7acd37de3dad31fd210d31ebaeed316e6c8d2e1caa6d2c617f7d29dcab1
  | 7, 45 => 0xdbbbd8b2dbb49797dba99926db8828b0db640746db6325dcdb57c61adb3e4505db2c0f0edb233c7bdb19108ddb15adefdb126aabdb0e39a9db0aab17daeafa2fdae8fa02dade628fdad63e3adaccc9aedac56bb6dab1d0d2daa84752da706628da2dc1ecda282a5cda208f12da05f54eda053328d9ec8cf9d9c529f5d9baf25ad9a07129d97f3887d969bdaed9578854d9384a3cd92f797bd8d56b4ed8cf0c46d8ca2c7fd8c49050d8c02ba6d8b3a6c1d8a943e7d896998dd892b5a2d85c8399d8596949d855a002d83dc38bd8397a05d823e535d8211faad8034276d7f2c462d7d4ee3dd7c9d0fdd7a57b10d79fc674d772b50dd761f70dd756daf4d755e02b
  | 7, 46 => 0xe05786c3e02ea024e0277a65e01c9ac7dfd793c7dfcecda7dfcc4edcdfc005fcdfb0ad65df9f2219df9f142bdf92c7fddf7e4a35df75648adf752a01df386690df358e02df291155deea97d0dee55677dedfcd84debad3e1dea25165de92ec96de6f68a2de6ad105de50faa1de4f43d2de096a95ddb7598dddb33bb8dda7b50cdd9a92e1dd93f7e4dd8dea65dd8012f5dd749ccbdd6ea5dadd5f9754dd5ced89dd596074dd57976ddd455094dd2a1c6bdd1950dedcc2863adca870b2dc9f5b07dc9b0a45dc8ee90edc7605b3dc730046dc4734e7dc456c35dc203b73dc1e7956dc198727dc185a64dc14a0fedbef145fdbe7d667dbe3fa87dbd56cfbdbc2816d
  | 7, 47 => 0xe49b19a4e490b85ae485ba91e4802607e45009ede44e0aebe44858dae441dd62e43dce63e43165f4e411372be3ff8f57e3f43fd6e3e840e8e3e35d16e3d9d697e3d7df24e3d48edae3d1af63e3c85480e3b596d1e3b16424e36cade1e358905ce3408276e329c42fe3299b7ae323df01e31ab5a9e316bd54e3006fe2e2e37376e2e25028e2ce6ba7e2a5312be2a40986e29b2344e270f368e2443485e2279065e2269ec9e1f47ebbe1ed1569e1e899f6e1e5b27fe1db59c8e1d7d1d1e1d66f04e1d46842e1d1f484e1c871a9e1843e2ce1776341e164da7ce1510ed0e13de105e123dac1e10476d7e0f8803fe0cf0ae9e0ac26eee0764d6ae073acfbe062fcdb
  | 7, 48 => 0xe96a736fe96612c8e9615dc4e95de944e917f60fe9026237e9000c28e8e23e30e8d9930de8d49d57e8bdf12de8b96856e8a85c02e8975068e8555ecde83bfeede83a225fe83190e8e825346ae824142ae8174263e80e222fe8023f63e7f9ecdfe7e1bd1ee7c77049e7bf7392e7b50888e7838ffee776c717e74bdd42e712377fe6c04563e696a1f6e68cbf96e6840230e668c321e65905a8e63a8c42e619fd63e603d098e5eb8f4ee5eb0704e5d3c32de5cf861ae5cbed1fe5b4f2d0e5abbc3ae5a6d58ae59f935ae59a72c4e592816be5910f03e58d429de58d0b81e53031e4e512fc49e4fd9b43e4d8d7a5e4d7559fe4cb9d88e4c54533e4ae3a4ae49d734e
  | 7, 49 => 0xedc8dd90edc6e58fedc280a3edbdd211edb1d2a7edaa811fed853575ed828e9eed7fca7aed7f06a7ed4a3ecaed279227ed143264ecfb6a2aecf442cdece9021becde33eaecc76e41ecc76811ecb8e4d4ecb0f16cec8630b2ec581153ec48cf8fec44e646ec22759aec1a5c24ec1a55b1ec0c0acfebff1be4ebe9a055ebcdba36ebbf6fd7ebbb4282eba62559eb996810eb8a2c20eb7388ebeb5b6847eb57e23beb50b2f4eb477ce2eb2cd3c2eb1ba777eaf3ab7deab89a10eab25453eaa08b4eea86bbddea795c4aea72a264ea5ac554ea4dbb54ea2c7e8aea27aeb4ea267ae4ea010cc7e9d2a346e9c7d1f7e9b9d17ce9a35f3de9a2dbd4e99e7b6be98604eb
  | 7, 50 => 0xf2a5904bf293406af28e22a6f26e0bccf264f621f256d183f25253aef22a66b7f2014825f1ee5b8bf1e5d68df1b0ee3df1a46b17f1814993f174372bf16e66fcf14e7f90f0efa983f0eb88a8f0cda741f0ca90eaf0c94cbff0befecff0b3f493f0af8180f0a83be5f0980234f08c9a89f06e3af4f05528faf0343b8cf0212030f01e2c64f008d9a9efeb3a30efb97255ef9d6152ef80ee1cef7bc3b0ef660c43ef5f6388ef5ca711eefdf988eefaa97beee682d4eecbb1d5eeaa9cb3eea400fdee9f484bee9d5c85ee94a760ee5c41c7ee5beedeee587d50ee4db15aee4b3756ee4424d3ee42e1c5ee42a838ee2e20c3ee10966dee0f2c2aee0badebeddb5429
  | 7, 51 => 0xf766e720f7628e0bf7481018f7454094f71cb87af6fc1b32f6d70d67f6cd4f05f6ccbf77f6be407ff6be1b59f6a6a6fdf6819ca5f656ca3ff64807a8f6371d7cf620f614f617cac1f5ef30d3f5ed564ff5ecba18f5d07cd1f5c805f0f5c732fdf5ad2a92f5a8419df5a78aebf5708b31f55b6da7f55246cef523895df51d4c03f4d1d519f4c76597f4c34a57f4b52652f4a87c20f4a16f80f494a606f48dc47df47418e3f469caf3f4628877f4586805f4306c1ff4264e6df4119e02f40ddffff3ff4328f3e928d1f3e1b494f3c280c9f38c6b17f38b7a51f37cf4a7f3667e36f3643e79f3324ae0f2f3bd82f2f19ae5f2f00546f2c866d9f2b68f13f2af6122
  | 7, 52 => 0xfb48ea22fb44f4a7fb449628fb3647f0fb1d43cffb16da05fb0291e7facdb0a8fac57d14fab63cc8faa06856fa86c0f2fa7d7652fa73d564fa72eb9afa6d2ca9fa51a22ffa27a7a1fa157eacfa0eb0fffa009b7ef9ff19d6f9fde3c6f9edf692f9e394d8f9cc1f6df9a47232f992519bf988a1b1f95b0ddbf9573119f94aabf4f9477ba4f9450ecff92f15eef926833ff906bdb1f905cab7f8b68fc1f8b350f3f8b10098f880d5c3f87f3635f86e9ce7f860be5ef85ab196f85763bff855dbd0f8534844f84907b6f83767dff82e2b9df7f195c1f7c53387f7c4f1aef7bd783cf7aedcd5f7ae3510f7a652a3f7a0f4e2f77f7b02f778a92bf77333cbf76ac41f
  | 7, 53 => 0xffe836c7ffe094c3ffd52eb8ffc092f1ffa6754effa51c9eff6babe3ff4ba005ff49b02fff27f417ff26c921ff0e5f39ff0ad47aff002d24fefc7330fef85d58fedb5971fed01455feb0c2effeb05e48fead17a7fe9a3438fe91f2effe639c78fe408319fe3e28e3fe3bec45fde618fefdd56a8efdd433f4fdac0e7dfd9c6aa0fd9364acfd8d0b63fd6d0455fd41744efd3b8b21fd0886c5fcef2995fce54cf1fcd6132afcb73987fca1b367fc8ae343fc792c06fc72c2dbfc6db308fc6a6169fc67ec09fc5978d2fc38c45cfc29c4fafbf8e9a3fbdf11d5fbdefd77fbdb7062fbd870cdfbb3eaeffb9fd784fb8547f4fb7b65c8fb70e3a1fb4c1dc1
  | 8, 0 => 0xa7b81a90a79ceff0a7084620a6e173a0a39349c0a332f510a1fa6d609de22d109d68ccf09c00ece09b19a3509362f25092d7b59090539cd08f56b6408f35af208f2a5d908acfdab084ce464082f42f207db97c807c4f17b07a4118e078c230207783f8507778738074f5184072f7f9a0706b2c406a7e25c069910f8068a02260636a78e0611f02b05dedabf05c70dc80542e9eb053879fc04f8aa7204c063540449746d03c5ab7203b7b653039fa6b50373a7290335e21d030b9f2e02c61e3b029f3d0302211b0c0207384501dbcf08017be39a0151f42a012c952501203cb5011ae94c00e490f200e34df100ddf2a300cfb35b007ff0220028e6e600274461
  | 8, 1 => 0x13ed5e2f13e03d4013d5d67113b9b29913a622901398ef50137f559c13753dcd13741cbf136e7e03134c04e313172ba71312c72d12dcf80212afea601297dbf812859ef0127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc11984aaf1134d98b10fb98ac10cf47f7107bd7e21046f544100673930fd78a7a0fc3b1df0f5b4b4d0f3ad1d20f3808bd0f1efb710f0eb80d0f011b9a0ebf39420e5a47ce0e0eabe20e0815b50ddbe2190dcb36fc0dc84fe20dadfa5a0d82bce40d3268a60ce9471e0c995b070c96cc030c7be21b0c773f860c61d3620c5d09e50c51f0e90c3965cf0bfe0a830b0609310adca4e30ab35a530a944c7d0a7c280e
  | 8, 2 => 0x1f521a9e1f233dd11f1de2f31e9031351e6e8b4f1e6c691a1e1f0c7f1dedaf2f1dc4a91f1d6cc1251d48f2521d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1c0e35fb1bfa5e071bcad3701b7a5e6c1b5837d81b23c1681b1e971e1afe2ed51aea0a4d1ac0a6871aa6076c1a8e34071a8bf4d21a8a871e1a69146e1a3c9bce1a017ca419d9378519cec22119adf71319532120194af0fa191da05119056fde18d249fc188bc8eb183573b7182316f117d0b1b817beeb92179e92531758317016fa6d0e168f19c1166637bb165c071915ecdf7b15d5932115d1728715c9f8f41526407d14f6021314eae91714e4c6381499daaf143b447a13f18257
  | 8, 3 => 0x2b1fd4852b1250252adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb298a64c9294fefd22946da27292cd5a028e43b1e28d33cda28c93b4a28c7ba93281f543527b71d742788a41f2770017726bb1858263c19f42629e4ba2617efd52603f20d25c7729b25b09a14254a64ef25050bbd24ebbc0224c6e28524bbdf59248ae71724582c84242898c82406283b23d66c0123cab35323c8f7f12356b2fa23511c7e22a83ace227957f722722fb322628db6224ab5592240676922081eaf21fceae3213adaef211ed878210bef7d20e76f1520d53b2f20d44a1520c162cc209f67772073dbac1f6c42e51f598dcd
  | 8, 4 => 0x353ad8eb352c5bc1351f28e73517af4534fd8f9434fa3e9534f2412834ee810e346eef693415ef49340a2dc333fa8a6f33af252d3380ffa7335439d73338a5e1332bc41232fc606632f7a62632ebe77732624d2e326090e2321af59831f62cad31e4c1ee31cd2cc231caa44b31bcaba631a90883316461b0316233783157935130f8a76830ef0df930be63352f407caf2efde7d02efa42272ee480802ecb0af82eaf12402e8161812e5ad0f42e4d59812e1d54c32de250752dc2dfc42dbc729b2da938602d9c2f0a2d964cd22d8fa4172d85324f2d616a342d5db3a82c75d4d22c54b4db2c1b908a2c07c3d52be60a062b7606152b6edaf12b6276682b61d085
  | 8, 5 => 0x3ea9d6383e95daab3e8e344a3e70b6583e26646d3dd5d1c13dd3d1193db6d5af3d79f0be3d6e44253d64d1663d5b38783d421e443ceb48163cd658e83cc69ad73c82caf53c5a87423c4fa8a53c1a0eb13bef7fd43b7a38d33b772aa23b7246d03b6409d33b26574a3b256fed3ae77a163ad1ad2e3acd677c3ac240543ab903833a93fdb63a639c793a5d6d8d3a4adc8f3a292a3239b588833958a0f339575b63394fb8b4392c4c5d38e1339038b598033828b640379bce513799a41a37933a5537839df3375cae673758d8c137480a6e36c21e2336b8da2f36a4a3bc3674907336703f8936650291362d840b3621d650360b263135d682b235a63ddb35758c3a
  | 8, 6 => 0x48729a87485d335648262bfc481b445247fa03ff47b97a1f47aa8650479eb2bf475dbbe84747e7a84729fcca4719203d467d24f34674aa7a466ec9ef466ebc01465f8381462e36a1460f732745f2116545db167245d30e8d4553225e455186bb454ab35b451c491b44fac76444cc331244bce07c44a1f91244832c87446b0d1e4464ac9d4328eb01431145a443007ac442b3a25d4273a13c426ce2424210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b4123d2d441063c8740fbaa5140c7e70740bb7374407127ea404f1c0b404bf1993ff68f7c3f6bf1183f5b16513f565a033f3c68383f2f8ff33f22939f3ef803273eeef4383eaffdf9
  | 8, 7 => 0x54e22ead54b275115497707f547a381d544945c953f2a6e153af9a6d53a138d5536d36bc53064a7252ffcd5b52f4ce4052d9dbb352c743405288adbf528778155259d3f65214412e520cb61851fdb13b51e8ca4851b693ab5184b1505169f3c25146eedb50d3f88950a5f51e50a4bc874ff6b4164fd860234fb656414f47666b4f3dc68f4f23b3f54f0792e54ef8d9b44ee79c974eca5aec4ea4dd984e8b04ec4db846f84d8b8bdc4d654bd94d625a1e4d4d1ae64d1f0d0a4c976bcf4c197ce34beff0934bc1e32f4b8bd0864b7de2204b53c2cf4ad6c4c94a80849f4a3e124249f943504999d4f84982a83a4974c04748c49ed0488161e448812873487a7262
  | 8, 8 => 0x5e76f40d5e46c38d5e10b92b5dfdfb1f5df503545df314645d9313835d2be6265d220a4f5d17cb925d17af7e5cf92bd15cd9d4965ccd19515c99a7b05c5f392f5c4f4d0e5c09abb45c0969285be9bf4c5bd7019d5b642e405b4549cd5b104e755b03cc9f5b0107145abc8ed05ab1743c5aa50f235a718fc25a659f515a3189ca5a04d7e259e10fc7599a7f125998ce0d59140b1a58d9d41758afec95586cdc5d5843cc14583fe4dd57f8fe9357d4acff57897d185709eed656f6dacc56e8bb2356cab36256bc14ea56b3b5c6568219115624840a55eec6f455cccda355c416e955802c59555817c9554b873755432b305531749d551bf51d54faa4b654e7127f
  | 8, 9 => 0x67faecc967f6d03567c38335679d2e7c670c27f966b03c9966a83bea66a00faf66963696668c0c92668492776673a3f36633c4bb661c891c65b7cff065ac0cb865a9e55465a3f96a65a07173659bd6d4658d4dec6589e6d0657e3cb1653f8376650d018564fe0ced64ea79b164e8453c648b31c7640b0b2163edca6b63e0daa363c0dad363794d07632cf89862fdb38362e4a82462e1516562c0d36d6256236e623d59bb61c4ca0961acaf4061aab76f619d587e615fcb7161437d3a612176f4611f4c956105d48b60e2837260de9ed760800df66068b1075ffebdc45fe8db155faa0f485f9c88fb5f42f66a5f0070025ee1b02f5ed814615ec4e5225e7a7074
  | 8, 10 => 0x71ed8a39716e180b7168e670712eded37124643071219ea570c409cc709f29e0709007b3703826c06ffb47d66ffad12e6ff842d26fe72bac6fe334a96fdeeb236f18262b6f08a1796efb5b9c6ee24f846ecbe70b6e9f6f316e6019a66def1a866deb298d6ddf9bf86ddf391b6dd143dd6dc9ac696db13d6a6d9071996d7021b16ce1db266ccba2d86caaddd26c9dac1a6c79d2d16c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6c0355d96be59fe46bdfc9916ba28d866b6945db6ad2bbe86aad1ab56aa615616a64da1869a020e96992b6f76990f250698745fb696c7d4d6905f1de68ef120d68cac957687be4eb686b79bd6810f87c67fd978d
  | 8, 11 => 0x7b0410d47ae5581c7a915ed17a7d51517a73dcc57a72d5957a4a86af7a32246e7a00961c79eed83c79eac4a479d6d6de79925e63796de2c77947844078bbf1df789c2ad678684b4e781bbe88777bd8b37761408c775fe21d7719c8247703944876f5200b76ce82737665f6b47656ba3b763fb6b1762e800a7610422375ae762f75a3384475835276757c98e975799391756a51b37546e97a75091c447506df3b748f851c744b2fc67433b9e77432ac4a741e58527400684373fcdb2e73f2d57473effae773d8428573d6544573ce2ab673c806ee739aba4d736600f4734612e3733f0d8f72f0848b72de8bd97265fc27724be98d7238ba20723112c2722baf25
  | 8, 12 => 0x847427a6846c584a84554d6184515c62842e0a2383cb0ce1838f11738379858d8335bccb8335077582d244e082bdd06b82912c53825ef9ea8245fc6c81a96b4a81825f16817a4a498166b81281474735811449ba80f8674380bf2f298080963d80761e008065600a805cdfa18059a252800163fe7fe33ba27fd0a08c7fc58d287f4e6f717f3218677f07cb617edf79a77eb1fcf27e66cd0b7e439ce07e3282a17e29b6107e29734e7e1a41d17df89e587dbe67387cd1c3137cc8d37b7c9d6db97c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157ba115fd7b9511f57b71e4607b6994847b560a617b4f81ea7b42f7367b34b1e67b068912
  | 8, 13 => 0x8d9263128d8d8c8c8d7d2b808d7050208d6196138d217f1f8cf9d90f8cf5db518cbb457b8ca08ee28c564a1f8bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378af699a08af104c38aebb8cd8ad3e6d98abc432d8a80765f8a5c00318a59084f8a31c0758a206f618a1e349e89e55ab8891d8b7389118686890870db88895147887fc3178836d17687eccaff87d44ae6878f7c00873e4523873abcfc873a781286dc950e86ca8c4986b12f5d86b0ee8f869920c38679d8ee866a8faf866762fa863e8dca860986fd85e9baae85ac8cf985618e778552cf178538221a8529b7e685096e7584c7ef0684a4eb09848e733984833e2e84800e6c847d64f5
  | 8, 14 => 0x980b9786973ed5bb971d1063971b78fa971b0b0c971576b39709a12296f806e596d0746a96bfd52d969dce76961097e39609484e95f6170295ef1abf95beaa369575775e95543da99510fdda94964da39462b9ff943c37c09430861d9422854893ef512a93b4f3169388c7ab93808039936e5d7d92e0a5cc92b76c1d926d21cf925f47ca92586433924c0e4492271bc392251e76922391349222e770920cf37f916cbbed913ca0a89117501e90f3b9b090ca03d590bdf75290bb5efa9089b001904481bd9016997d8fd5b8278fac9e2b8f7e85b78f532f108f0d1f5a8f07ff298f0439188ebfc4d98ebcff4e8e6174548e51afca8e446f9c8e2a5d028dc66732
  | 8, 15 => 0xa3a5a005a381d7eaa34e479da31aba40a2dc573ea2856c09a2816e63a22ad984a1f93924a1b7ccb9a1227608a11191f4a0cdf1f5a0996627a0580e3aa02f27bea01ea3699fdffdca9f9d36f59f8dc5079f796eda9f7083209f665d639eb0b8559e937c8b9e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279db428559d9b0b2d9d99e6009d7dd3be9d74f3089d5b548d9d4346a79cc887c49c702a6a9c5450049bab54569b53d3019b2729919af4a6149ac5a49b9abbdf9e9a74c3bf9a6fb1559a6434249a24df759a1ae87b99f3538199eba47299e605dd99d191d899a889eb9980045f99563c299953801d98dd79eb98a02c33988a940b9856c76d
  | 8, 16 => 0xae0204a9adeac070ade48d5aade478c5adb40031ad8f2f48ad3efc7bad2b887facf5c393acd12ef0ac905a35ac857047ac0707d9ac040c56ac03c689abb3b26eaba938e9aba72f48ab8d39dcab8343f3ab658904ab623f55ab5143c1ab31a285aae6729eaaab0016aa913bfaaa8f5ebaaa83b7faaa57ed2ba9dcb0daa9aa8a22a997de53a9950cc8a9167427a87d0737a854886da850758ba8249728a7d6ccb2a7c9a9c0a7b6a8d1a7b45779a787170ba7451c10a7325707a71f529ca707e295a6ca2c42a6c36e48a69ea38aa641cd3da6132c8fa5b90342a5979a20a54897d8a4c3c76aa4c18116a4bc5e18a46f7ccda443ceb6a4219285a3d3bf86a3bc95ad
  | 8, 17 => 0xba193071ba0d321fb9b6b765b9a9397fb9797ea2b94a71c2b91eec95b917cd8fb91526ddb8c5c946b8acea46b8a6039ab89cf869b873dd03b7f3667ab787051bb777c4cfb7304f88b6e81122b6d8d75bb6c6f64cb6b9fdb8b6b87180b6ad522db68da774b5f3d32ab574d8fab54ee1f2b5416367b5295263b3a73663b398956eb38e477eb38388a0b36f1e86b359fd8cb3491b5db3294770b31d631cb31cb028b3098fafb2f97e81b2eae545b2b08fa7b288bb04b2840b19b2716118b270e6dfb1c7f7b8b1c03c6db1b9b89cb1835a13b12b8a76b0ba412eb07988ffafe6373aafb84acaafb0ccd5af18598aaedf1bd4aec60e88aec42586ae42d19aae13f666
  | 8, 18 => 0xc57e8c6bc56e85b2c520b378c4fea445c4c3a943c439c78cc401c7bcc3de79fcc3c94e1ec397ce49c3951c46c35c2706c31a71ffc319c056c2f82f95c2838668c25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c13ca045c1162fb5c0b1d38bc05ae385c01f313fc010bcfdbffa6377bf604b5fbf258e37bf203be4bf043721bed389eebeaa9bedbea0b357be91cc00be9151c1be46a967be3cff8dbe33af47be137c31bdadf2e6bd29a123bceb6dddbca839f7bca76cc7bc61b383bc493651bc1bf5eebbec2fc5bbe65413bb8c1028bb73ec4ebb3c7291bb25247fbafd744cbafd5248baf6b536bac7e909ba84f501ba7e2584ba6412eaba5dd02c
  | 8, 19 => 0xd134612bd0cad57cd0a58c92d0a04b2cd08ef8b3d037d80ccff9bd74cfe6e6c3cfa4cb5dcf7e006acf539ec1cf3c511ccf2bfc21cf1e1ca8cee4c0d7ce88a557ce2f4783ce21b05ace077de0cdfdc547cde7a1accd75390ecd3d5fe9cd12eb77ccf7257bccf611f9ccd2bfbaccaea0ebcc498e70cbf52518cbc2a3a1cb9ed109cb9127c3cb56f0a8cb4cccc0cb0bf4d2cb078035caff024acaea6e3dcacc134fcaada87dcaa8a944ca6f605dca247a61c9ebfcccc9eba3e0c9c2ec3ac95ae30ec93813c2c92832a7c8d4d1d4c88e04d1c8056c20c78ef939c74fc98cc749d4ecc712a95cc6ff1725c6ac745fc6961c3bc665ab70c5d12534c5b466f5c5abd254
  | 8, 20 => 0xdbcd82d2dba8f6f6db9cc1d4db2bf2bcdb22e5a3db1f1e4fdb1011a3da67937eda3e4308da3bba91d9ce1a0cd980a4dad92f797bd909a4cbd8bf007fd8a178c2d8a058a1d886ad6cd7a55292d76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd64c5e49d5d65817d5a17579d5785759d56e1b5dd56ac50dd56a2110d5615f69d54d50f2d544fd3ed4faffb6d4f48d21d4e71ac7d4a43cbbd4950c5cd46d5c29d45b9bcfd4555e61d4289873d4029aa7d3dcceafd3c2bc15d382f9b6d3770f2dd35e22d2d3360f72d3261dd9d305d437d303e22ad2f20251d2ef6187d2ef3c3dd2e7ae7fd292fa8ed271b2e9d220727dd2093797d1bae1c4d170931f
  | 8, 21 => 0xe6dd75bfe6c9add1e6b6c017e6666fb2e6593239e646e807e642a797e60659a2e5ca1755e5b9d19ce5b3348ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee4c69a9de4a76f22e48b24f7e45009ede4491768e42de242e3e7eb29e3db6be9e39c45fae3006fe2e2b31bb3e2699555e1daa23be1b418c1e18cd7c5e145aa89e11b01c6e052c65fe04b7191e02ff8c6e0183b01dffc3c88dff6d8e6dfdddd12dfdc66f4dfdbee33df995cf2df7e4a35df752a01df632782df333469df3041e7def13f23deea97d0ded08536dec9a6b6de2301cddde64920ddcd7784ddcd5c28dd836026dd2e048add2676c2dcdb46dbdcae7700dc73032bdc730046dc400327
  | 8, 22 => 0xf27bd459f2721ab8f2301733f1b3c92ff1714c2bf16dda4df1585dc2f1551f9cf110d2ecf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09d6ea6f09436cef08bbb4af07ed1b1f06e3af4f023cf4befced22eef8f5aa1ef602a22ef56e089ef463ff4eee682d4ee9ef714ee48f08aee43f5cfedd61869edc22ff3ed560f72ed529dd5ed4cb68ced143264ecdca221ec628b55ec49cb77ec353e28ec02065cebd29a6debbf6fd7eb9a0147eb6e52dfea6b2033ea5ac554ea52f08fe9c11186e9b49d18e9b0e5b2e98d012ee98519f3e955a311e917f60fe90c618ae8975068e815afe5e7b46f4be7ab06f8e7a23e5ee7919837e7629ee4e7484ecae6ede709
  | 8, 23 => 0xfc959272fc481500fc1715cdfbdf11d5fbd7cab9fbb7c077fbb254fcfba678c4fb8c9ad2fb7f6cb6fb6d6566fb443382faea3f8cfab63cc8fa7d7652fa4cc15dfa3b72c5fa15893bf9ebca26f9305a69f891dd94f886cad6f83767dff8213c27f81e769cf7e6f7f4f7cc7253f7c4f1aef7965a78f7705476f76ac41ff6d70d67f6ba45b7f6b1a46cf65a6128f6318ff3f6288c93f617cac1f6028035f5fca222f5e2e823f5d284e5f5a78aebf589f083f50052a3f4ea3e47f4e5aef1f4d53b27f4a87c20f49d0e79f4985f28f4586805f43ab31cf412b20ef3f7ad9df3c280c9f3b5d1abf39a63bcf2d80fa1f2d2750bf2becd6af29d48ebf28e22a6f284aa95
  | 8, 24 => 0xffa59132ff87ae4aff6babe3ff42f187ff27f417ff1600c5ff11ddb5fea82cddfe27bbcafe2600bafe1aa226fe02d276fde618fefdcbb131fdae81a5fd833675fcfd74c7
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7e0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a71f529ca31aba40a11191f49222e770904481bd8cbb457b85e9baae7be7163e7b9511f56c79d2d16aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fefefcfc00000000aaaa000000000000ffff0000ffff00000000000000000000ff000000ff000000ff000000ff000000fcfcfcfc00000000f0f0f0f000000000aaaa000000000000aaaa000000000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000ffff0000f0f00000f0f00000fefefefe00000000aaaaaaaa00000000fefefcfc00000000f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ff000000ff000000f0000000f0000000aaaa0000aaaa0000a0a00000a0a00000fcfcfcfcfcfcfcfc0000000000000000
  | 0, 2 => 0xffaa0000ffaa0000aaaa0000aaaa0000ff00ff00ff00ff000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aaaa0000aaaa0000aaaa0000aaaa0000f0f0f0f000000000f0f0f0f000000000eeeecccc00000000aaaa000000000000fefefcfc00000000fefefcfc00000000a0a00000a0a00000a0a00000a0a00000
  | 0, 3 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff0000aaaaaaaa00000000aaaaaaaa00000000ffffffffff0000000000000000000000eeeeccccccccccccaaaa000000000000fcfcfcfcf0f0f0f00000000000000000ffffffff00000000ff00ff0000000000cccccccccccccccccccccccccccccccc
  | 0, 4 => 0xffeeccccffeeccccaaaa0000aaaa0000ffffffff00000000ff00000000000000ff000000ff0000000000000000000000ffff000000000000ffff000000000000fcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0ffffffffffff00000000000000000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0aaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 5 => 0xeeeecccceeeeccccaaaa0000aaaa00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffff0f0fffff0f0f0f0f0f0f0f0f0f000000000ffffffff00000000ffffffffaeae0c0caeae0c0caeae0c0caeae0c0caaaaaaaaaa00aa00aaaaaaaaaa00aa00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffff00000000f0f0000000000000
  | 0, 6 => 0xeeeecccc00000000eeeecccc00000000fcfc0000fcfc0000f0f00000f0f00000fffffcfcfffffcfc0000000000000000ff00ff00ff00ff00f000f000f000f000ffff0000ffff0000ffff000000000000fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000000000000000000000ffffff00ffffff00ffffff00ffffff
  | 0, 7 => 0xaaaaaaaa00000000a0a0a0a000000000cccccccc00000000cccccccc00000000eeeecccceeeecccceeeecccceeeeccccffffffff00000000aaaaaaaa0000000003030303030303030f0f0f0f0f0f0f0fffaa0000ff000000aaaa000000000000ffffffff00000000f000f00000000000fefefcfcfefefcfcfefefcfcfefefcfc
  | 0, 8 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ff00ff00ff00ff00ff00ff000000000011113333111133335555ffff5555fffffffcfcfcfffcfcfcf0f0f0f0f0f0f0f0ffff0000ff000000ffff0000ff000000ff00000000000000ff00000000000000f0fcfcfcf0fcfcfcf0fcfcfcf0fcfcfcfcfcfcfc00000000fcfcfcfc00000000
  | 0, 9 => 0xffff0000ffff0000ffff0000ffffffff0000ffff0000f0f0000000000000aaaaaaaa88888888aaaaaaaa88888888f4f4fcfcf4f4fcfcf4f4fcfcf4f4fcfc5555ffff5555ffff5555ffff5555ffffaaeeccccaaeeccccaaeeccccaaeeccccffffffffffffffffaaaa0000aaaa0000eeeecccceeeecccc0000000000000000
  | 0, 10 => 0xf000f000f000f000f000f000f000f000ffffffff00000000f0f0f0f000000000eeeeeeee00000000aaaaaaaa00000000fffff0f0fffff0f00000000000000000fefefcfcfefefcfcaaaa0000aaaa0000ffeeccccffeecccceeeecccceeeeccccff000000ff000000aa000000aa000000fffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 11 => 0xffffffff00000000aaaa000000000000ffff0000ffff0000f0000000f0000000ff00ff0000000000ff00ff0000000000fcfcfcfcfcf0fcf0f0f0f0f0f0f0f0f0ffffffffff00ff000000000000000000eeeecccceeeeccccaaaa8888aaaa8888fefefcfcfefefcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcf0f00000f0f00000
  | 0, 12 => 0xeeee0000eeee0000aaaa0000aaaa0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ff000000ff000000ff0000000000000055555555ffffffff55555555fffffffffcfcfcfcccccccccf0f0f0f000000000f0000000f0000000f0000000f0000000fefefefe00000000fafafafa00000000a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0
  | 0, 13 => 0xffaa0000ffaa0000ffaa0000ffaa0000aa00aa00aa00aa00aa00aa00aa00aa00ffffffff00000000ffff000000000000fcfcfcfccccccccc000000000000000000ff00ff00ff00ff00ff00ff00ff00ffff00aa00ff00aa00ff00aa00ff00aa00eeeeececeeeeececaaaaa0a0aaaaa0a055555555555555555555555555555555
  | 0, 14 => 0xfcfcfcfca8a8a8a8f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aaaa0000aaaa0000aaaa000000000000ffccccccff000000ff000000ff000000fcfcfcfcccccccccfcfcfcfcccccccccff00ff00ff00ff00f000f00000000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 0, 15 => 0xfefefefefefefefeaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a00000ffff0000ffff0f0fffff0f0fffffaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0aaaa8888aaaa8888aaaa0000aaaa0000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0eeeeccccaaaa0000aaaa0000aaaa0000aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0
  | 1, 0 => 0xffffffffffffffffffffffffffff0000ffff0000a0a00000a0a00000f0f0f0f0f0f0f0f0a0a00000a0a000000303030303030303ffffffffffffffffaaaaaaaa88888888aaaaaaaa0000000003030303ffffffff0f0f0f0fffffffffeeeeeeeeccccccccaaaaaaaa00000000fffffcfc00000000fffff0f000000000
  | 1, 1 => 0xcccccccccccccccccccccccc00000000eeeeeeee00000000eeeeeeee0000000088888888888888888888888888888888cc33cc33cc33cc33cc33cc33cc33cc33ff00cc00ff00cc00ff000000ff000000ff00ff00ff000000ff00ff00ff000000cccccccccccccccc0000000000000000ffaaff00ffaaff00aaaa0000aaaa0000
  | 1, 2 => 0xffccccccffccccccff000000ff000000f0f0f0f0fffffffff0f0f0f0fffffffffcfcfcfcececececf0f0f0f0a0a0a0a000333333003333330033333300333333a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaffccccccffccccccffccccccffcccccccc000000cc000000cc000000cc000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 1, 3 => 0xf0f0f0f0f0000000f0f0f0f0f0000000ffffffffaaaa0000ffffffffaaaa0000cccccccc00000000cccc000000000000f0f0f0f0f0f0f0f00000000000000000aaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000ffffffff0000ffffffffffff33333333333333333333333333333333f000f00000000000f000f00000000000
  | 1, 4 => 0xff00ff00ff00ff00ff00ff00ff00ff003030303030303030303030303030303f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaa00aaaa0000aaaaaa00aaaa0000aaaaa0a0aaaa0000aaaaa0a0aaaa0000aaaa000088880000aaaa000088880000ffffffffccccccccffffffff00000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 1, 5 => 0xffffccccffffccccffffccccffffccccffaa0000ff000000ffaa0000ff000000fefefefe00000000fefefefe00000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a83333333333333333ffffffffffffffffffffffffff00ff00ffffffffff00ff00fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0aaaa888800000000aaaa888800000000
  | 1, 6 => 0xaaaa0000ffff0000aaaa0000ffff0000fcfcfcfcfcfcfcfcccccccccccccccccfafaf0f0fafaf0f0f0f0f0f0f0f0f0f0cccccccc000000000000000000000000f0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0a0a00000f0f0f0f0a0a00000fcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcff00ff0000ff00ffff00ff0000ff00ff
  | 1, 7 => 0xfc00fc00fc00fc00f000f000f000f000f0f00000f0f00000f0f00000f0f00000fcfcfcfcfcfcfcfcf0f0f0f000000000fcfcfcfcfcfcfcfcf000f000f000f000dddddddddddddddd5555555555555555aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0aa00aa0000000000aa00aa0000000000ff00cc00ff000000ff00cc00ff000000
  | 1, 8 => 0xcccccccccccc0000cccccccccccc000011113333111133331111333311113333ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00aa00aa0000000000fcfcccccfcfcccccfcfcccccfcfcccccfffffffffffffffff0f0f0f000000000ccccccccccccccccc0c0c0c0c0c0c0c0fffcfffcfffcfffcfff0fff0fff0fff0
  | 1, 9 => 0xaaaaaaaaffffffffaaaaaaaaffffffffa0a0a0a000000000a0a0a0a00000000055aa55aa55aa55aa55aa55aa55aa55aaf0f0f0f000000000f0f0000000000000aaaaaa00aaaaaa00aa00aa00aa00aa00ffffffffffff0000ffffffffffff0000aaaaaaaaaaaaaaaaaaaaaaaa00000000eeeeccccaaaa0000eeeeccccaaaa0000
  | 1, 10 => 0xf0f0f0fffffffff0f0f0f0fffffffffa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5eeeeececeeeeececeeeeececeeeeececeeeecccceeeecccccccccccccccccccc00000000000000000f0f0f0f0f0f0f0ffff0f0f0ff000000fff0f0f0ff0000003333333333333333000000000000000033333333ffffffff33333333ffffffff
  | 1, 11 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000aaaaaaaaaaaa0000aaaaaaaaaaaa0000fcfcfcfcfffffffff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffeeccccffeeccccffeeccccffeeccccaa55aa55aa55aa55aa55aa55aa55aa55ccccccccccccccccffffffffffffffff
  | 1, 12 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f000000000000000f0000000000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff00000000ffff0000ffffffff0000ffff0000aaaa00000000000003030303333333330f0f0f0ffffffffff0f0f0f0f0f0f0f0f000f000f000f000ffffffffff000000ffffffffff000000
  | 1, 13 => 0xaaaaffffaaaaffffaaaaffffaaaaffffaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a000000000ffffccccffffccccffff0000ffff0000fffffffff0f0f0f0fffffffff0f0f0f0ff000000ff000000ff00ff00ff00ff00aaaa0000aaaa00000000000000000000aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8
  | 1, 14 => 0xffffffffccccccccffffffffccccccccaaaaa000aaaaa000aaaaa000aaaaa000cccccccccccccccccc00cc00cc00cc00aaaaaaaaaaaaaaaaa000a000a000a000ffffcccc00000000ffffcccc00000000ffffffffffffffffffffffff0000000003030303000000000f0f0f0f000000000055ffff0055ffff5555ffff5555ffff
  | 1, 15 => 0xff00ff00ff00ff00aa000000aa0000000f0f0f0f000000000f0f0f0f00000000ffcccccc00000000ffcccccc00000000aaaaaa00aa00aa00aaaaaa00aa00aa00fffa0000fffa0000aaaa0000aaaa000000ff00ff00ff00ffff00ff00ff00ff0000cccccc00cccccc00cccccc00ccccccf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 2, 0 => 0xffaaffaaffaaffaa00000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffff0000ffff0000ff000000ff000000ffff0000ffff0000ff00000000000000fcfcfcfc000000000000000000000000aaaa888888888888aaaa888888888888ffffffffffffffffff00ff00ff00ff005555ffffffffffff5555ffffffffffff
  | 2, 1 => 0xaaaaa0a000000000aaaaa0a00000000003030303ffffffff03030303ffffffff00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3eeeecccccccccccceeeeccccccccccccfcfcfcfcfcfc0000f0f0f0f0f0f00000fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8
  | 2, 2 => 0x88880000888800008888000088880000ff008800ff008800ff008800ff008800fffffffffcfcfcfcfffffffff0f0f0f0aaaaaaaa55555555aaaaaaaa55555555bbbb3333bbbb3333bbbb3333bbbb3333eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeff00aa00ff00aa00ff000000ff000000ffaa0000ff000000ff000000ff000000
  | 2, 3 => 0xfafafafa00000000aaaaaaaa00000000aaaaaaaaaaaaaaaaa0a00000a0a00000ff00cc00ff00cc00ff00cc00ff00cc00cccccccc88888888cccccccc88888888cccccccc88880000cccccccc88880000ffffaaaaffffaaaaffffaaaaffffaaaaffffff00ffffff00ffffff00ffffff0011111111111111115555555555555555
  | 2, 4 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0fcfcfcfcfffffffff0f0f0f0ffffffffececececececececececececececececfffffffffffffffff0f00000f0f00000aaaa8888aaaa0000aaaa8888aaaa0000ff00a000ff00a000ff00a000ff00a0000000ffffffff00000000ffffffff0000ffffffff00000000aa00aa0000000000
  | 2, 5 => 0xf0f00000f0f00000f0f00000f0f0000ffffffffffffffffff000000ff000000cccc3333cccc3333cccc3333cccc3333cccccccccc00cc000000000000000000cccccccccc00cc00cccccccccc00cc00f0f0f0f0f0f00000f0f0f0f0f0f00000ffaaffaaff00ff00aaaaaaaa00000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 2, 6 => 0xffffffffffffffffa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa0000000000000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0cccccccccc000000cccccccccc0000004444cccc4444cccc4444cccc4444ccccfafa0000fafa0000aaaa0000aaaa000000000000ffffffff00ff00ffffffffff
  | 2, 7 => 0xfffffcfc00000000fffffcfc00000000f0f0f0f0f000f000f0f0f0f0f000f000aaaa0000aaaa0000aa000000aa000000ccccccccffffffffccccccccffffffffaaaaaaaaaaaaaaaaaaaa0000aaaa0000cccccccccccccccc8888888888888888ffffffff00000000a0a0a0a000000000cccccccccccccccccccc0000cccc0000
  | 2, 8 => 0x55ff55ff55ff55ff55ff55ff55ff55ffffff00000000ffffffff00000000ffffff00ff00ff00ff00aa00aa00aa00aa00aaaaaaaaaaaaaaaa5555555555555555aaaaaa88aaaaaa88aaaaaa88aaaaaa88fffff0f000000000fffff0f000000000fffff0f0fffff0f0fffff0f0fffff0f0aa000000aa000000aa000000aa000000
  | 2, 9 => 0xff55ff00ff55ff00ff55ff00ff55ffaaaa8800aaaa8800aaaa8800aaaa8800ff00f000ff000000ff00f000ff000000ffccccccccccccccffccccccccccccccececccccececccccececccccececccccfafaf0f0fafaf0f0aaaa0000aaaa0000ffffffffff000000ffffffff00000000f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 2, 10 => 0xfcfcfcfcfcfcfcfcf4f4f4f4f4f4f4f4ffaa0000ffaa0000ff000000ff000000ffccccccffcccccc000000000000000055555555aaaaaaaa55555555aaaaaaaa5555aaaa5555aaaa5555aaaa5555aaaa55557777555577775555777755557777ff00ffffff00ffffff00ffffff00ffffffccccccffcccccccccccccccccccccc
  | 2, 11 => 0xffff0000ffff0000aaaa0000aaaa0000cccccccc00000000cc00cc0000000000fafafafafafafafafafafafafafafafaececececececececa0a0a0a0a0a0a0a00000000000ff00ffffffffffffffffffcccccccccccc0000000000000000000000ff00ff00ff00ff00ff00fffffffffffcfcfcfcfcfcccccf0f0f0f0f0f00000
  | 2, 12 => 0xaaaaa0a0aaaaa0a0aaaa0000aaaa00005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5acccccccccccccccc333333333333333300ff00ffffffffff00ff00ffffffffffff00ff00ff00ff00ff00000000000000fffffcfcfffffcfcfffff0f0fffff0f0c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c300ff00ff00ff00ff0fff0fff0fff0fff
  | 2, 13 => 0xffffffffffffffffffffff00aa00ff00aa00aa00aa00aa00aa00ff00ff00ff00ff0000ff00ff00ff00ffaaaa0000aa000000aaaa0000aa000000f0f0f0f0f0f0f0f0f0000000f0000000ffff0000ff000000ffff0000000000000000ffff0000ffffffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0
  | 2, 14 => 0xffccccccff000000ffccccccff000000fcfcfcfcfcfcfcfca0a0a0a0a0a0a0a0fcfcfcfcfcccfcccf0f0f0f0f000f00099999999999999999999999999999999aaaa0000ffffffffaaaa0000ffffffff0000ffff0000ffff0000ffffffffffff0000ffffffffffff0000fffffffffffffcccfcccfcccfcccfcccfcccfcccfccc
  | 2, 15 => 0xff00f000ff00f000ff00f000ff00f000fcfc0000fcfc0000fcfc0000fcfc0000ff333333ff333333ff333333ff333333ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc33333333cccccccc33333333aaaa8080aaaa8080aaaa8080aaaa8080aaaaaaaa00000000aaaa000000000000aaaaaa00aaaaaa00aaaa0000aaaa0000
  | 3, 0 => 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaaaaaaa00000000aa00aa0000000000cccccccccccccccc8888000088880000ffffffffaaaaaaaaffffffffaaaaaaaafffffffffffffffff000f000f000f00055555555555555555f5f5f5f5f5f5f5f00ffff0000ffff0000ffff0000ffff00
  | 3, 1 => 0x5555ffff000000005555ffff00000000cccccccccccccccccc000000cc00000000ff000000ff000000ff000000ff000033333333000000003333333300000000ffee0000ffee0000aaaa0000aaaa0000ffffffffffffffffffff0000ffff0000ffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff000000ff00ff0000000000
  | 3, 2 => 0x55ffff0055ffff0055ffff0055ffffffff0000ffff0000fcfc0000fcfc0000ffffffff0000000000000000ffffffffff00aa00ff000000ff00aa00ff000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fffcfcfcfffcfcfcfffcfcfcfffcfcfcf0f0f0f000000000f000f00000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 3, 3 => 0xfcfcfcfc00000000cccccccc000000005555555555555555aaaaaaaaaaaaaaaaff00f000ff00f000f000f000f000f0000f0ff0f00f0ff0f00f0ff0f00f0ff0f0555555ff555555ff555555ff555555ff55555f5f55555f5f55555f5f55555f5fff00ff00ff00ff00f0000000f0000000fafafafafafafafaaaaaaaaaaaaaaaaa
  | 3, 4 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0aaaa0000a0a00000aaaa0000a0a00000fcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcfefefefefefefefefafafafafafafafafcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfc00ff00ffff00ff0000ff00ffff00ff00eecccccceecccccceecccccceeccccccff0000ffff0000ffff0000ffff0000ff
  | 3, 5 => 0xfefeccccfefeccccfefeccccfefecccc5555555500000000555555550000000000ff00ff00ff00ffffffffffffffffffff00ff00ff00ff00a000a000a000a00055550000555500005555000055550000ffffffffffffffffaaaaaaaaaaaaaaaa00000000ffffffff0f0f0f0ffffffffffcfcfcfcfc00fc00f0f0f0f0f000f000
  | 3, 6 => 0xff00fc00ff00fc00ff00f000ff00f000ffffffffffffffffccccccccccccccccfcccccccfcccccccfcccccccfcccccccfafafafa00000000fafafafa00000000fcfcfcfcfcfcfcfcfcfc0000fcfc0000fcfcfcfcccccccccf0f0f0f0c0c0c0c0030303030f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000ffffffff0000ffff0000
  | 3, 7 => 0xffff00ffffff00ffffff00ffffff00ffffff0000ffff0000ffff5555ffff5555aaaaaaaaaaaa8888aaaaaaaaaaaa8888fffff0f0ffff0000ffff0000ffff0000555555555555ffff555555555555ffffaaaaffff00000000aaaaffff00000000aaaaaa0000000000aaaaaa0000000000aaaa5555aaaa5555aaaa5555aaaa5555
  | 3, 8 => 0xaaaaaaaaaaaaaaaaaaaa8888aaaa88880f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fc0c0c0c000000000c0c0c0c00000000013131313131313131313131313131313ffffcc00ffffcc00ffffcc00ffffcc000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0afcfcfcfcfcfcf0f0fcfcfcfcfcfcf0f0cc00cc00cc00cc00cc00cc00cc00cc00
  | 3, 9 => 0xfff0fff0fff0fff0fff0fff0fff0fff0dddddddddddddddddddddddddddddddd4444444444444444444444444444444433333333333333332222222222222222aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a80f0f0f0f0f0fffff0f0f0f0f0f0fffff55550000ffff000055550000ffff0000afaaafaaafaaafaaafaaafaaafaaafaa
  | 3, 10 => 0xfffff0f0ffff0000fffff0f0ffff0000f0f0f0f0f0f0f000f0f0f0f0f0f0f000fffafffafffafffaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffff00000000fcfcccccfcfcccccccccccccccccccccaaaaaaaaafafafafaaaaaaaaafafafafffff0000ffff0000ffffffffffffffffffffffff00000000ffffffff0000ffff
  | 3, 11 => 0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cccccccccffffccccccccccccffffccccff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccfffffffffcfcccccfcfccccc0000000000000000ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000
  | 3, 12 => 0xcccccccceeeeeeeecccccccceeeeeeee0f0f0f0f0f0f0f0ffffffffffffffffffcfcfcfcfcfcfcfcececececececececffffff0000000000ffffff0000000000ffccfcccffccfcccffccfcccffccfcccfffffffff000f000fffffffff000f000fcfcececfcfcececfcfcececfcfcececffffffffff00ff00ff00ff00ff00ff00
  | 3, 13 => 0xffffffff00000000cccccccc00000000ffffffffffffffff000000000000ffffffccffccffccffccffccffccffccffcceeeeeeeecccccccceeeeeeeecccccccc88888888000000008888888800000000aaaaaaaaa0a00000aaaaaaaaa0a00000aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f
  | 3, 14 => 0xf000f000f000f000f000f000f000f000ff00ff00ff00ff00aa00aa00aa00aaffffffff00000000ffffffffffffffffffaaffaaffaaffaaff00ff00ff00ff00ffaaff00ffaaff00ffaaff00ffaaff00fffffffffffffffffcfcfcfcfcfcfcfcaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0
  | 3, 15 => 0xcccc0000cccc0000cccc0000ccccfff0fff0fff0fff0f0f0f0f0f0f0f0f000ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaa00000000ffffffff0000000000000000f0fff0fff0fff0fff0fff0fff0fff0ff
  | 4, 0 => 0xffffffff88888888ffffffff888888880a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffff0000f0f00000ffff0000f0f00000ff00ffffff00ffffff00ff00ff00ff00fffffffff0f00000fffffffff0f00000ccccffffccccffffccccffffccccffff
  | 4, 1 => 0xffff0000ffff00ffffff0000ffff00ff00ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000ffffffff00000000ffffffff55555555cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff0f0f0f0f0f0f0f0f0f0f0f0f0f00000fafafafaf0f0f0f0aaaaaaaa00000000ececececccccccccececececcccccccc
  | 4, 2 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffffffff00000000ffffff0000000000ccfcccfcccfcccfcccfcccfcccfcccfccccccccc0c0c0c0ccccccccc0c0c0c0c0000ffff00ffffff0000ffff00fffffff3f3f3f333333333f3f3f3f333333333cccccccccccccccc8888888800000000fcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0
  | 4, 3 => 0xfefefefefefefefefefefefefefefefe555555555555555555ff55ff55ff55ffffff00f0ffff00f0ffff00f0ffff00f003030303030303033333333333333333ccccccccffffffff00000000ffffffffaaaaaaaaaa88aa88aaaaaaaaaa88aa88f0f0f0f0f0f0f0f0a000a000a000a000ff00ff00ff00ff00ff00cc00ff00cc00
  | 4, 4 => 0x505050505050505050505050505050500ff00ff00ff00ff55ff55ff55ff55ffaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0af0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c003330333033303330333033303330333f0f0f0f0f0f0f0f0a0a0a0a000000000fc00fc00fc00fc00fc00fc00fc00fc000000f0f00000f0f00000f0f00000f0f0
  | 4, 5 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00000ffff0000ff000000ffff0000ff00ffaaffaaff00ff00ffaaffaaff00ff00aaaaaaaaaaaaaaaaaa00aa000000000055554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 4, 6 => 0x3030303333333330303030333333333aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccddddddddf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f455550000000000005555000000000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0
  | 4, 7 => 0xff00ff00ffffff00ff00ff00ffffffffff0000ffffffffffff0000ffffffffcccccccccccccccc444444444444444433333333ffffffff0000000000000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff5555ffff5555ffff5555ffff5555f0f0f0f050505050f0f0f0f0505050500f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 4, 8 => 0x33333333333333333030303030303030ccccccccffccffccccccccccffccffccfff00000fff00000fff00000fff00000ff00ffccff00ffccff00ffccff00ffcccccccccccccccccceeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0f000f000000000001111111111111111111111111111111155555555505050505555555550505050
  | 4, 9 => 0xecececec00000000ecececec00000000ccccccccccccccccffffccccffffccccf0f0f0f080808080f0f0f0f080808080000000000000000000ff00ff00ff00ffcccccccc00000000ffffffff00000000ffffffffffffffffaaaaaaaa00000000aaaaaaaa000000000000000000000000aaaaaaaa00aa00aaaaaaaaaa00aa00aa
  | 4, 10 => 0xaaaaffffffffffffaaaafffffffffffff0f0f0f0c0c0c0c0f0f0f0f000000000cccc0c0ccccc0c0ccccc0c0ccccc0c0c000055550000555500005555000055550000ffff0000ffff0000000000000000fffffcfcfffffcfcfffffcfcfffffcfcffffaaaaffff0000ffffaaaaffff0000ffffffffffffffffaa00aa00aa00aa00
  | 4, 11 => 0xf3f3f3f300000000f3f3f3f3000000000c0c0c0ccccccccc0c0c0c0ccccccccccccc0000cccc0000cccc0000cccc0000fffff0f0fffff0f0ffff0000ffff00005555555555ff55ff5555555555ff55ff555555555555555555005500550055003333000033330000333300003333000055555555550055005555555555005500
  | 4, 12 => 0xffffffff55555555ffffffffccccccccccccccccccccffffccccffffffaaaaaaffaaaaaaffaaaaaaffaaaaaadcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc00550055005500555555555555555555ccccccccccccccccfcfcfcfcfcfcfcfc0000ffaa0000ffaa0000ffaa0000ffaafcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0
  | 4, 13 => 0xffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f00000f0f0f0f0f0f0000fafafafaaaaaaaaaaaaaaaaaaaaaaaaaecececececececec000000000000000000ff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa00
  | 4, 14 => 0xf0f0f0f000000000a0a0a0a000000000aaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000ffffffffffffffff555555555555555555555555555555550000000000000000ff000000ff00ff00ff000000ff00ff00ffffaaaaffffaaaaffff0000ffff0000ffff0000ffaa0000ffff0000ffaa0000
  | 4, 15 => 0xffffaa00ffffaa00ffffaa00ffffaa00aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a00000000ffff000000000000ffff0000fffffffff0f0f0f00000000000000000f0f0f0f0f000f000f0f0f0f000000000fcfcccccf0f00000fcfcccccf0f00000cccccccc00000000ffffffffffffffffccccccccccccccccffccffccffccffcc
  | 5, 0 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccff0000000000000000555555555555555500003333000033330000333300003333ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000
  | 5, 1 => 0xff00ff00ff00ff00ff55ff55ff55ff55ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffffa0a0ffffa0a0ffffa0a0ffffa0a0aaaaaaaa80808080aaaaaaaa80808080f0f0f0f00000f0f0f0f0f0f00000f0f0ffeeffeeffeeffeeaaaaaaaaaaaaaaaafcfcccccfcfcccccf0f00000f0f00000
  | 5, 2 => 0xfffcccccfffcccccfffcccccfffcccccffee0000ffee0000ffee0000ffee0000aaaa00aaaaaa00aaaaaa00aaaaaa00aaffff8888ffff8888ffff8888ffff8888ffff0000ffff0000cccc0000cccc0000ffffccccffff0000ffffccccffff0000fcfcfcccfcfcfcccfcfcfcccfcfcfcccfcfcfcfcf0f0f0f0cccccccc00000000
  | 5, 3 => 0xf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0ffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfcffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000ccccaaaaaaaaaaaa0000aaaaaaaa00000000fcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f8
  | 5, 4 => 0xccccccccfffffffffffffffffffffffff0f0f0f000f000f0f0f0f0f000f000f055555555777777775555555577777777f0f0000000000000f0f0000000000000ffffffccffffffccffffffccffffffccffaaffaa00000000aaaaaaaa000000000000ffff0000ffff0000aaaa0000aaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 5, 5 => 0xfff0fff0ff00ff00fff0fff0ff00ff00faaafaaafaaafaaaaaaaaaaaaaaaaaaaf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0a000a000f0f0f0f0a000a000f0f0f0f0c000c000f0f0f0f0c000c000ffffffff55555555ffffffff5555555500000000ffffffff00000000aaaaaaaaf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 5, 6 => 0xaaaaaaaaa0a0a0a0aaaaaaaa00000000ff55ff55ff55ff555555555555555555ccccccccffffffff0000000000000000aaaaaaaaaaaaaaaaaaaaaaaa88888888f0f0f0f0f0f00000f0f00000f0f00000ff00ff00ff00ff00ee00ee00ee00ee00ffff0055ffff0055ffff0055ffff005500000000000000003333333333333333
  | 5, 7 => 0xffffffff00000000ffccffcc00000000cfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee00000000000000000000ff000000ff000000ff000000ff00ff005500ff005500ff005500ff005500ffaaffaaff00ff00ff00ff00ff00ff00
  | 5, 8 => 0xff00ffaaff00ffaaff00ffaaff00ffaacccccccc000000008888888800000000fcfcfcfcfcfcfcfcfc00fc00fc00fc00ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffa0a0a0a0ffffffffa0a0a0a00c0c0c0c000000000c0c0c0c00000000
  | 5, 9 => 0xfcfcfcfcfcf0fcf0fcfcfcfcfcf0fcf0aaaaaaaaaaaaaaaaaaaa00000000000000aa00aa00aa00aaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffffffffffffff0f0f0f0f0f0f0f0fffcc0000ffcc0000ffcc0000ffcc00008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
  | 5, 10 => 0xffff0000ffff0000ffff0000ff000000fcfcfcfcfcfcccccfcfcfcfcfcfcccccff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeea000a000a000a000a000a000a000a000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fafafafafafafafa0000000000000000
  | 5, 11 => 0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccfcfcfcfcfcfcfcfcfcfcccccfcfcccccfffff000fffff000fffff000fffff000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffffffc0c0c0c0ffffffffc0c0c0c0
  | 5, 12 => 0xf0f0f0f0f0f0f0f0f000f000f000f00ffffccccccccccccffffcccccccccccc00ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00ffffccccffffccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaffffaaaafffffcfcfcfcccccccccccccccccccccccccececececa0a0a0a0ececececa0a0a0a0
  | 5, 13 => 0xf0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0aaaaaaffaaaaaaffaaaaaaffaaaaaafffcfcfcfcfcfc0000fcfcfcfcfcfc0000fffffffff0f0f0f0ffffffff00000000
  | 5, 14 => 0xf3f3f3f3f3f3f3f30000000000000000ffccffccffccffccff00ff00ff00ff00fcfcfcfcfcfcfcfcffffffffffffffff0000ffff0000ffff5555ffff5555ffffffffffffffffffff0000000000ff00ff33333333333333333333000033330000ffffffff00000000ffffaaaa0000000055555555555500005555555555550000
  | 5, 15 => 0xfcccfcccccccccccfcccfcccccccccccff00f000ff00f000ff000000ff000000ff00ee00ff00ee00ff00ee00ff00ee00555555555f5f5f5f555555555f5f5f5ffcfcfcfcf8f8f8f8fcfcfcfcf8f8f8f833333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 6, 0 => 0xfcfcfcfcfcfcfcfcfcfcfcfc00000000ff0f0000ff0f0000ff0f0000ff0f0000ffffccccffffcccc00000000000000005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fccccccccfcfcfcfcccccccccfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffffffffffffff00ff0000000000fcfcfcfcfffffffffcfcfcfcffffffff
  | 6, 1 => 0xffffffffffffaaaa0000000000000000ecccecccecccecccecccecccecccecccafafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000
  | 6, 2 => 0xffff0000ffff0000ffff00ffffff00fff0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0fcfcccccccccccccfcfccccccccccccceeee0000eeee0000eeee0000eeee0000f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffff0000ffff0000ffff0000
  | 6, 3 => 0xf0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccccccc00000000c0c0c0c000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ffff0000ffff0000ffff0f0fffff0f0ffcecfcecfcecfcecfcecfcecfcecfcec
  | 6, 4 => 0xfcfcfcfcfcccfcccfcfcfcfcfcccfcccaaaaaaaa00000000aaaaaaaaaaaaaaaa0303030300000000030303030000000055555555555555555555ffff5555ffffff00ffffff00ff00ff00ffffff00ff00ffffffffffffffffc0c0c0c0c0c0c0c0ff00fc00ff00fc00ff00fc00ff00fc00ffff0000ffff0000ffaa0000ffaa0000
  | 6, 5 => 0xffff0000ffff0000eeee0000eeee0000aaaaffff0000ffffaaaaffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555ffff0000ff000000ff000000ff000000000000000f0f0f0f000000000f0f0f0f
  | 6, 6 => 0xf0f0f0f0f0f0f0f0fff0fff0fff0ffffffa0000fffa0000fffa0000fffa0000cccccccc00000000ccccccccccccccccfff0fff0ff00ff00ff00ff00ff00ff00ff00c000ff00c000ff00c000ff00c000ff000f00ff000f00ff000f00ff000f00f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f50c0c0c0c0c0c0c0c0000000000000000
  | 6, 7 => 0xffffffffaaaaaaaa0000000000000000aaaaffffaaaaffffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0fffff0f0fffff00000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300aaaaaaaaaa000000aaaaaaaaaa000000fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000
  | 6, 8 => 0xffffffff00000000f0f0f0f0aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffff0000cccc0000ffff0000cccc000000000000ffffffff00000000ff00ff00
  | 6, 9 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f00f0fffff0f0fffff0f0fffff0f0fffffffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaefcccfcccf000f000fcccfcccf000f000fcccfccc00000000fcccfccc00000000
  | 6, 10 => 0xcccccccccfcfcfcfcccccccccfcfcfcff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0f0f0f0fff0fff0f0f0f0f0fff0fff0ffffff00ffffff00ff00ff00ff00ff000f000f000f000f000f000f000f000f000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affff0f0fffff0f0fffff0f0fffff0f0faaaafafaaaaafafaaaaafafaaaaafafa
  | 6, 11 => 0xf0f0f000f0f0f000f0f0f000f0f0f000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff0000ffff0000ffff0000f0f00000f0f0aaaaffffaaaaaaaaaaaaffffaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f00000aaaa0000aaaa0000aaaa0000aaaaaafaaafaaafaaafaaafaaafaaafaaafa
  | 6, 12 => 0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee555555555555555555555555ffffffff3333333300000000ffffffff00000000aaaaaaaa88880000aaaaaaaa88880000030303030f0f0f0f030303030f0f0f0f55555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafaccccccccccccccccc0c0c0c000000000
  | 6, 13 => 0x3033333030333330303333303033333cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fafafafaaaaaaaaafafafafaaaaaaaaa00000000555555550000000055555555ffffffff00000000eeeeeeee00000000ccccccccccccccccdddddddddddddddd
  | 6, 14 => 0xff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000aaaaaaaaaaaaaaaaaa88aa88aa88aa88fcfcfcfcfcfcfcfcfcfcfcfccccccccc
  | 6, 15 => 0xf0f0f0f0000000000000000000000000cccccccccccccccc00cc00cc00cc00ccaaaaaaaaaa00aa00aa00aa00aa00aa00ffffff00ffffff000000000000000000ffffffff00000000ffffcccc00000000aaaaaaaa88008800aaaaaaaa88008800f0f0f0f0fafafafaf0f0f0f0fafafafaff00ff00ff00ff00ffffffffffffffff
  | 7, 0 => 0xaaaaaaaaaaaa0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000ffff0000ffff0000aa000000aa000000f0f0f0f0f0f00000f0f0f0f000000000
  | 7, 1 => 0xffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33f0f0f0f0f000f000f000f000f000f000000f000f000f000f000f000f000f000ffafa0000fafa0000fafa0000fafa0000
  | 7, 2 => 0xff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000fcfcfcfcfcfcfcfcfcccfcccfcccfcccffffffff0f0f0f0fffffffff0f0f0f0ffcfcfcfcfc00fc00fcfcfcfcfc00fc00fcccfcccfcccfccc0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f000000000cccccccc00000000cccccccc
  | 7, 3 => 0xffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c050505050505050505050505050505050ffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00ff0fff0fff0fff0fff0fff0fff0fff0fffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 7, 4 => 0xccccccccccccffffccccccccccccffffffff0000aaaa0000ffff0000aaaa0000ffff0000ffcc0000ffff0000ffcc0000f0f0f0f0a0a0a0a0f0f0f0f000000000ececececececececccccccccccccccccfcfccccc00000000fcfccccc00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0f0f0c0c00000f0f0f0f0c0c00000
  | 7, 5 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c003030303030303030000000000000000ffffff00ffffff00ffff0000ffff000033333333222222223333333322222222aaaaaaaaaaaaaaaaaa000000aa000000ffffffffffffff0000000000000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000
  | 7, 6 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffffaaaaaaaaaa00aa00aaaaaaaa0000000033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000ffff00ccffff00ccffff00ccffff00ccaaaaaaaaaaaaaaaaaaaaaaaaaa00aa0000ff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00ff00ff00aa00aa00
  | 7, 7 => 0xff00ff00ff00cc00ff00ff00ff00cc000000000000000000cccccccccccccccc00000000f0f0f0f000000000f0f0f0f0ffffffffaa00aa00ffffffffaa00aa005555555555555555fffffffffffffffff0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050
  | 7, 8 => 0xfff0fff0fff0fff0ff00ff00ff00ff00aaaaaaaaa000a000aaaaaaaaa000a0000f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00ccf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc00000000333333330000000033333333
  | 7, 9 => 0xcccccccc00cc00cccccccccc00cc00ccffffaaaaffffaaaa0000000000000000fffffff0fffffff0fffffff0fffffff00f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00ff
  | 7, 10 => 0xff33ff00ff33ff00ff33ff00ff33fffffcfffcfffcfffcfffcfffcfffcfffcffffffffffffcccc0000000000000000ffff0000ffff0000fafa0000fafa0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a00000000000000000ffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000
  | 7, 11 => 0xffff0000000000000000000000000000f5f5f5f5f5f5f5f5555555555555555533333333000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000fcfcfcfcececececfcfcfcfcecececec
  | 7, 12 => 0xaaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aacccccccccccccccc0c0c0c0c0c0c0c0c0000000000000000ffffffffffff0000cccccccc44444444cccccccc44444444f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500550055005500550055005500550055
  | 7, 13 => 0xffffff00ff00ff00ffffff00ff00ff000f0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030fcccfcccfcccfcccf000f000f000f000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0fcccfcccfcccfccccccccccccccccccc
  | 7, 14 => 0xffff000000000000fffffcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a055555500555555005555550055555500f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 7, 15 => 0xffffffffffffffffcccccccc00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeecceecceecceecceecceecceecceeccaaaaaaaaaaaaaaaa888888888888888800ff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 8, 0 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffffccccccccccccccccccccccccfaaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffccffccff00ff00ffccffccff00ff00ffccffccffccffcc0000000000000000ffffffffeeeeeeeeffffffffeeeeeeee
  | 8, 1 => 0xffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f0a0a0a0a0a0a0a0a00000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeee
  | 8, 2 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0fffffffffffffffffafafafafafafafaf000f000f000f0000000000000000000ffffffffffccffccffffffffffccffcc22222222222222222222222222222222fffffffffff0fff0fffffffffff0fff0
  | 8, 3 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffaaaa00000000ffffaaaa00000000ff00ff00ff00ff00cc00cc00cc00cc00ff88ff88ff88ff88ff88ff88ff88ff88ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 8, 4 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaaa00aa00aa00aa000000000000000000ff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffffffcccc0000cccc0000fff0fff000000000fff0fff000000000
  | 8, 5 => 0xffccffccffccffcccccccccccccccccceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccaa88aa88aa88aa88aa88aa88aa88aa88ffccffcc00000000ffccffcc00000000
  | 8, 6 => 0xffffffffffffffff8888888888888888ffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 8, 7 => 0xffffffffcccc0000ffffffffcccc0000faf0faf0faf0faf0faf0faf0faf0faf0fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f030303030303030303030303030303030ff00ff00f000f000ff00ff00f000f000
  | 8, 8 => 0xf0f00000f0f000000000000000000000eeeeeeeeeeeeeeeeccccccccccccccccfff0ff00fff0ff00fff0ff00fff0ff00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffaffffffffcccccccc0000000000000000ff00ff00000000000000000000000000ffccffccccccccccffccffcccccccccc
  | 8, 9 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fafaaaaafafaaaaafafaaaaafafaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x60440a80040060340a000400604c09000400604408000400e03c07008400601802800400603406000401602804808400e018028044006008008004
  | 5, 0, 0 => 0x2c0182d01802140000701e03016008500002c0180605600140001e00e00815000500001c1482801801140000b0060181380050000980301802809540002400e08c0602250000780380d01800140000302201806000500002c0182104000140001f03c01c0101d500000c0301800207140000b0060180d800500002c0380f01806940001900c0600b8165
  | 5, 0, 1 => 0x780384007e00140000b00608406035500000c0983e00200140000300c0f41e000500002c0181407600140000700c0601d031500002c0182100200140001e0520e406016500002c0183802a0014000030260dc06000500002c038360180d540000b0060840a000500002c0783401802140003300e0c806031500002c0302f06000140000b0060bc170005
  | 5, 0, 2 => 0x1c0101d09e00140000b00e1380600850000780380209a00140000300c0bc16000500002c0184c09600140000b00c12818000500000c0981802807140000b00601824848500002c0182108e00140001e08c0c80603150000782003403a00140000b00601822800500002c0184402800140004300e0080600050001080301802807140000b0061040a0005
  | 5, 0, 3 => 0x2c0185902800140001e00e0081f800503c01c2005700200180000b00e16006004500001c2000f03a00140000b00c0f428800503c00c2005703a00180001e0ac0d0060085000078038020aa00140000b0060840605450000780380600a00140000b00e01829804500002c0180602400140000b00c1482880050000780385001c02140000b00e03c060085
  | 5, 0, 4 => 0x78038020c80014000070ac03c06008500002c0182105e001400003080018008005000078038630aa00140f0070801880e8006000078038610c000141200308015c06000600002c0180f01802140000700c0f42f804500002c0180605e00140001e00e04408000500002c0385e01802140001e0ba1700605b50000780380201816d40000b0060182d0005
  | 5, 0, 5 => 0x780381102a00140000b00601825000500002c0183202800140001e00e0340a000500000c0880602800140000b0d40840a000500002c0382102e00140000b0061300a000500002c018060d200140000b00e03c34008500002c018210ce00140000b01e02806008500007c0580304205140001e00e04c090005000078038020cc00140006500c0600a0315
  | 5, 0, 6 => 0x78398720180c540001e00e0083880050000780c82101805940000b00608438000500002c378210dc00140006d00e08406004500002c0380f03a0214000030260dc0a000500002c0384e0181b140003300e08406031500002c1480a02800140f0030801880e800600002c0182901200140001e00e08407000500002c0780c0d602140001e00e0080e8005
  | 5, 0, 7 => 0x2c0185002802140000b0420501800050000780180203a00140000b0060183c8005000078230210180c540000b00601829800500002c018210f000141200308018806000600001c3984e0180c540001e00e1dc0e800500002c0182b05c00140000b0060f43b0005000194030180ea0c540000b0e80180a000500002c0181305e00140000b052028048005
  | 5, 0, 8 => 0x78148720180c540001f01600c0302f500002c2081406000140008000608406000500002c0380f0fe02140001e0ba0840605b500002c018290fc00140000b00e03c0a008500002c0380c0fa02140000b00608425800500002c0180202800140001e00e1003e00050000780380200200140000b0060843d800500002c0f0340f40214000030521580a0005
  | 5, 0, 9 => 0x2c0183802000140000b00e03c3d00850000900382101808940000b00e03043008500002c0183d10a00140001e00407435800500000c1081405800140008401601c0780c50000780380210600140001e00e07441000500001c1484e0180c540000300c0f42f800500002c0380f01202140000b0061640600050000900180201800140001e00e008408005
  | 5, 0, 10 => 0xb00618c0a0005
  | 6, 0, 0 => 0x2c0f08b04203000300b00e00c14813028001c0000b03c01c1087a000c0000f00705215806000600002c0f0070a00300430000da01c098180180118058030520180a00004ae0001984600c0600603160000904500603003011300004800c0983e01800180001e00e0181782c000c0000580304205000089600002c018060302200030000160780384c09600180008706601c03018018c00005807006018178006
  | 6, 0, 1 => 0xc0303d0180b00030000160780382110600180000b00e0840604f000c0000580300c0504a000600002c0f0291261ac00300001601c0301807400180000b12401848814000c000058030260f40a00060000780384012007400300006601c0308f0180c580000b00e0a407868000c0000f0070641580600060000780c8060301a00b300003c01c0988e11a00180000b05203c0500c000c0000581e00c230060006
  | 6, 0, 2 => 0x780c8130300300b300000e0180c00c13401180001f01601c0301802ec0001980700c0304c83160000900380603003011300b03c01c39898028001c0000b12e00c03014000c0000581e05202806000600002c0f00304205000300b0060182b818002001c0000b0062580c014000c0000581e00e25406000600002c018130301c00030000060a40301405800180000b0de04c0c06e000c0000f80b03c0a41a00c6
  | 6, 0, 3 => 0x1b40380601826402300013c00c0301800200180006d00e0184e80c008c0000f0560680600609c601600c030980300500038000660180c00c0d60c580001e00e1000301d000c0000180603026c16000600002c0f02103a1ac00300003c01c0300e00002180001e00e0840603c000c0000581e00e0c8340006000078038400ac0300030000160780380201800180000300c0600082c000c0000f80b0d40180c0146
  | 6, 0, 4 => 0x16078018400c40300038000da0180c00c0d601180000b03c01c03012000c0000580300c0505300060000900382900c03011300003c118528180180c580000b0060180c0a4000c0000580302606051800600002c01806030288003000066194030180180c58000a103c01c0100c000c0000f01307c07435800600002c0f00704228000300003200c0301802800180000b00601823800112c0000580313e0600a0006
  | 6, 0, 5 => 0x2c0180607a12400300003c0640300c13205980000b03c01c1080c0a8c0005580b0060180a00060002a80f00700403000300001601c0780c00002180000b00e2a40780c000c0000580603005028800600002c0380c07613c00300003e02c0f0210181ad80001e08c0180c068062c0000580300c1c04c800600002c018060302a000300001600c3980602800180000b0de01837099000c0000581e030030538006
  | 6, 0, 6 => 0x782301303003018b00006601c0301803a0c580000300c0602382c000c0000580316a0600a00060000cc038060180c45a300001600c148b301800180000b0062c80c014000c0000f00716203016000600002c0182101800002300001601c0301400802180001e1600180c00c000c000058af006084060006000078038400a00740030000162b8030180dc00180001e00e2b4030ac000c0000f80b0060181f0146
  | 6, 0, 7 => 0x2c0f00717a030003000016078038bc01800180000b03c01c108bb000c0000581303005018000600002c018060302e800300010e0782300603003180000b0d40181f014000c0000580700c0f80b800600002c570060302e400300003c01c1901d0000c580000b03c1d00300c000c000058b800c0f80a000600002c018060302dc00300001600c0301804000180000b05203c0606b000c0000f0070ac2d8060006
  | 6, 0, 8 => 0x900380618e03011300001600c0300c18c00180001e08c0184780c062c0000f80b03c01c1081d600002c0f0c50420300030000160781900c0d600180001e00c0600e8c4062c000058031860180a000600002c0f00718403036300b03c00c1485703a001c0000b00e03c6080c138c0000581e1802fc0600060001b40380603007402300003c01c3180c0000c580000b00e2f806054112c0000581e00e1700605b6
  | 6, 0, 9 => 0x1b4038cc03003002300003e0780381307c07580000001600c10814000a0000580300c06065800600002c038290f413c00300003c174030180d016d80000b03c0a41a014000c0006502400e084060006000078038210180b000300b03c0a43100c000095c0000b12400c09814000c000058030520181000060000cc0380603032418b00001600c0301802808980000b00601864014000c0000580700c1480b8006
  | 6, 0, 10 => 0x2c0f0210180c000300000e0180c0140be01180000b00601806054112c0000580302826417000600002c0180602800068b00001600c030141a000180000b03c0841a00c000c0000f00704233c16000600002c0180601800024300001600c0981809600180000b00e0a40781d000c0780382903a33800031700002c0f00603033400300003c0640301803a05980001e08c01806099062c02c0f00708015c0a0007
  | 6, 0, 11 => 0x7c0586f00c0603730000060180c0010000c580000b03c01c0c0d6000c0000580300c354238006000078018290ac03000300001600c030d401800180000b03c00c2800c010c0000f0070802f80e800600002c0f00700c16800300003c1740981801816d80000b03c01c060d3010c0000581e00e1640a000600007c0580300c0f40a30000160180a0990600018058d200604c0c014000e02c0f00705215c008007
  | 6, 0, 12 => 0x2c038211b613c0030000163680180602800180000b03c01c3180c000c0000581e00c0606c800600002c3500607a05000300003e02c0382901e03180581e00e0a44c014000e0000f0070521581f800600002c0182101813c0030001b007c0580300c05180000b03c01c3b80c000c0000586f00e0a40a800600002c0f0070640740030000160780382105400180001e00e0f80e8d7000c0000f80b0060180c0706
  | 6, 0, 13 => 0x2c0f00700c0bc00300001600c0303d0dc00180000b00601825899000c0000f0070180ec1600060003800180603000400300001600c6f81802800180000b03c0840a06b000c0000581e0060080600060000900180603003011300003c01c0983e05400180000b0060a448014000c0000580300c0600a000600002c018060180bc003000016078038211bc00180000b03c01c6e80c000c000058031b80600a0006
  | 6, 0, 14 => 0x78230060180c45a300003e02c0f00706403180000b00e0180c00c1c8c0000f0070e630806031600002c0181302800044b01e04801c20057018001c0003300e0181f00c062c0000580300c0dc0a00060000780184000c07400300000e0180c00c1c60c580001e00e0641080c000c0000581e00e03071000600002c0f00701e0300430000162bc018061b600180000b0063840c014000c0000581e00e0086d8006
  | 6, 0, 15 => 0x3ac018130300500030000da01c0303e01801180000b1d40180c014000c000058030520180a000600002c0180603012474b00003c01c200061d000180000b0060181e80c000c0000f0071ce0f8268006000078038500ac03004300b00601873018028001c0001e00e060060e5000c0000385601e0600609c60000782e8060182642db00003c01c2005703a00180001e00e04c0e8d0000c0000f04600c0600e8316
  | 6, 1, 0 => 0x3c80f00706403018b0000161bc0303e0dc00180001e00e0a42b068000c0000580300c0604d800600002c0f0070a01a004300b00604c2b818028001c0000b03c01c060f1000c0000580700c06078000600002c0182103005000300001601c108ef09e00180000b03c10406030000c0000f80b0060180c0ee600002c01806030004003000016078038731da0018058240060a42b80c000e000058ec00e018338006
  | 6, 1, 1 => 0x7c0580303005017300001601c1086809e00180001e0320181f00c02cc02c0f0070521880e800700002c378070420300030001e600c0981801800180001e00e0a41400c000c0001980700c0600a031600002c0f0070420bc00300001600c200060280018000030260600a02c000c0000580300c0600480060000780385600403000300003c118030181920c580001e00e10003001000c0000580300c0f8380006
  | 6, 1, 2 => 0x782e8060300742db0001ee00c0303e02800180000b03c01c01068000c0003680700c0600a004600002c018060303d800300004801c030180d008980581e00e15c0e800010e0000580305201800800600002c0300a03005000300001600c1485002800180001f0160180c014060c0000f0070521e816000600002c018060300301ab00003c064030f501805980000b03c01c148f4000c0000f00700c0080e8006
  | 6, 1, 3 => 0x2c1483401813c00300001600c030181f800180006f00e0180c03c000c0000580700c0607d800600002c0f0fa00c06006300001600c030141f200180001e00e3e00c00c000c0000580300c31c0a000600007c058920060180a3000016078038210ce00180000b0d40600a02e000c0000580703005c17000600007c0581e00e0840a300001600c7381802800180000b03c0a41a07a000c0000581e00e084060226
  | 6, 1, 4 => 0x780c8060300500b30000160788082101805980000b00e0a40607d000c0000f05d00c0600601c600000c030141320b000300001600c0301820000180001f01600c03018096c0000f00304203016000600002c0f00709805000300001600c0301808e00180000b03c0181e8ff000c0000581e00e0183480060000900381303003011300001600c148060180d580000b0060600a0fe000c000058fd0060180a0006
  | 6, 1, 5 => 0x2c0180616c05000300000e410030180180c58000240061000300c000c0000f00700c07400103600002c0180603040800300003c01c2b00c00002180001e00e2a42b00c000c0000f0070420080e800600002c0f0070e61e800300001600c030c102800180000b08601c1080c000c0000f00708004c0e800600002c0f08a04203000300003c01c108db05800180000b03c01c3d0a6000c0000580705203c0a0006
  | 6, 1, 6 => 0x2c0182900c11c00300001600c0302f00022580000b03c01c19014000c0000580601406004800600002c0183800c03000300008601c0983e01800180001e00e4200301d000c02c018060c406000800700002c3500603012c00300003c01c0880602800180001e08c0181f00c062c0000f00700c0601e107600002c0180602841800300001601c1080f01800180000001601c0780c010a0000580720a084060006
  | 6, 1, 7 => 0x2c0f0030c603000300001600c0301821e00180001e00e0180e90e000c0001200700c0304c82260004340f00700c0600630000160788601801800180000b0060a45f014000c000058032160180a000600002c0303e0280c000300001600c0310a01800180000b0061cc09814000c0000581e00e42406000600002c0f00701820800300003c0a42b00c0d600180000b0060f80a02e000c0000581e0a0030358086
  | 6, 1, 8 => 0x78038060304500030000160780100c0d600180001e00e1841080c000c0000f00705230806031600002c018060ce00044b0000480180c00c0d608980000b03c00c0302f000c0000580300c44c0a000600007c0580300c05044b0000160780382119e00180000b03c01c318db000c0000580300c44810000600002c8880603005000300003c01c0100c03a00180000b2200180c00c000c000058210181ac278006
  | 6, 1, 9 => 0x380210060300500030000161a80301400022580000b00e0180b800112c00019807030030170316000078038210d00b00030000160780382109a00180000b0060180c0140b6c0000591600c0600a000600002c0180607c12c00300003c1000301d0d600180011503c01c0100c000c0000f04600c0600a031600002c328060300500030000160780382301808980000b00e0a407809000c00005803026060100006
  | 6, 1, 10 => 0x2c0f0070180ec00300001601c1081d09e00180001e00e04c1f04d000c0000f0071b84700e800600002c0180623605000300001600c1485702800180000b23401c10814000c0000591900608406000600002c0f00704246000300003c1740303e01816d8000030260600a000062c0000581e00e0a476800600002c0180607a45c0030000160780382901200180001e00e0a42b01d000c0000581e00e1400e8086
  | 6, 1, 11 => 0x780380607c47c0030001c000c0981802800180000b00c0f40a030000c0000381307c07427800600002c018060402640030000160780380203a00180001e0520d00602c000c0000580307a0501700060000900380603007411300001600c030180ea00180000300c1580c014000c0000581e00e0a48f000600007c018060300501630000da01c0c00c05c01180000b03c4741080c000c02c0f0290ae050000167
  | 6, 1, 12 => 0x781300603003012b00003e02c0382101813d80001e0320600602e02cc0000581e00e11006000600002c0f0070c61a00030000d40180c01405800180000700c0600b82c000c000058060301c0180006000078030180184800b300001600c0c07005c00180000b00e03c0c00c010c0000586f0301b81700060000780381306e05000300001600c5281802800180001f03c01c14856018c02c0f0030521880e8007
  | 6, 1, 13 => 0x2c0192703004000300001600c030180fc00180001f01607803802018c0000f00724c03016000600002c4900300c1c000300001600c0312502800180000b0060600a076000c0000580705203c3d000600002c0f0070421c00030000160780392401802180000b03c01c10855000c0000580705203043000600002c0180607c48c0030000164880301802800180000700c06006121000c0000f05d00c0600a05b6
  | 6, 1, 14 => 0x2c0f0070521e800300003c1740300c0b64b180000b0060181e868000c0000f05d00c4ac0605b600002c0f07306803000300003e0780384000c07580001e00e04c0c00c038c0000f02600c0600601660000900392a0300301130000160781a00c14c00180001900c0600604f02cc000058030260600a000600002c0382901e03004300003c01c030182520c580000b0060181e84b000c0000581e00e084940006
  | 6, 1, 15 => 0x780307203003018b00001600c0313302800180000b00601825932000c0000180607c0501600060000000580300c0bc00280001600c0301826200180001e00c0600613002cc000058030520309780060000cc038060301d418b0000164b80301802809580001e00e1000e8ce000c0000f0071b80f80e800600002c0380625a03000300003c0840606b05800180000b00e0840a000008c0000581e00e04c178006
  | 6, 2, 0 => 0x2a80f05d042030003000016078038400f400180000b0061400c014138c0000f01900c06050016600002c0f0070524dc9b300003c01c0101d00022580000b0064d40c014000c0000581e00e0ac17000600002c018290260500030000160780383d0ec00180000b00604c1e80c000c0000580300c0609a000600002c0180611e05000300006601c0300c06222580000b00e0c80604f000c02c018131cc0600a0007
  | 6, 2, 1 => 0x2c018060304f40030000060189e01405800180001e00e1004b00c000c0000581e00e0843c00060000780384000c0a80030000160cc0382101800180000b03c01c1093b000c0000580300c0504c80060001b40380601801044b0000160780182101800180000b00604c0c001000c000058ec00608406000600002c018060284e800300003c01c1480c27200180001e08c0600602e062c0003680700c4e0060046
  | 6, 2, 2 => 0x2ca08030420300030000161bc0301828000180000700c1380c00c062c0000580300c1c00008960000900380607c0301130000161bc0306e00022580000b03c01c03079000c000230060300302783160000780382103a0b00030000160783180c0d600180001f01600c03018040c0009f80300c06006000600002c0c01405c0c000300001600c0303d02000180000b03c01c03053000c0000f05d27c0600605b6
  | 6, 2, 3 => 0x780381307c0302db0000160780380603051180001e00e0a42b014000c0000581e00e1400a008600002c0180603050c0030000162480301406000180006d18a0180c00c008c0000580300c05000008600002c490030280b800300001600c5480602800180001e03201806016112c0000580300c35406000600002c0f00605e1ac00300b04800c14862018001c0000b03c01c1080c0b6c000a100300c0f8060006
  | 6, 2, 4 => 0x2c0f0030180ec003000016078038b60f400180000b03c01c1087b000c0000f00704215806000600000c0303d0280b000300003e078038210180b180000b00e0840a04f000c0000580603012c18000600002c0180600226400300001600c0c04b05c00180000b00e5200c00c000c0000586f00c060a3800600051803806030030003000016078038500fe02180013f0060a40300c000c0000581e00c0f4a28006
  | 6, 2, 5 => 0x2c018b50300300030000160780380202800180000b03c01c6d83b000c0000580300c050000b4600002c018062960500030000160783987201800180002400e0180c014044c0000580300c060a5000600002c0f0070c60740030000060180c07005800180006f00c0603702c000c0000f05d0300301705b600002c0181303011c003000016078038211de00180001e00e39c1f01d000c000a480300c0600a0006
  | 6, 2, 6 => 0x1740301801813c2db000016078038290fc00180000b0060a41680c000c00005806030050a7800600002c0f003082030003000016078038210d000180000b03c01c2c00c000c0000382901e03016000600000c098180180c402300001600c0301805e00180000b0060180c14e000c0000589200601825800600002ca680603005000300003c01c0301803a07180000b03c01c1084b000c0000594c0060180a0006
  | 6, 2, 7 => 0x2c0180619003000300003e02c0f0070c603180000b0060181e81d000c0004001e00e084060006000078230060180c444b0000160a40783401800180000b2a20840604f000c0000580300c5400a0006000078038a90260740030000164040301802e05980000b0060181f020000c0000581e00611006000600002c328060301d4003000016078038290f800180001e0840180c00c038c00003806030074718316
  | 6, 2, 8 => 0x2c0180608e2640030000160180a03000022580000b0060180a0002aac000058070e613806000600002c0181405c00044b00003c01c030182a800180001e00c0601e14526cc0000580300c06033800600002c0182902804000300003c01c2001d02a00180001f01600c03018028c000018060300502f800600002c0180623805000300001601c030182a600180001e00e0c80602c000c0000580300c060a90006
  | 6, 2, 9 => 0x2c0f0030521e800300003c01c0981d0002d180001e00c06006159062c0000581e00e56006000600002c0f046042030003000016078038210c800180000b1700180c014000c0000580701e030530006000078018130300300e3000016078039570d000180000b1d800c030db000c0000f80b03c01c0302f600002c0192a030050003000016558030180dc00180000b03c0a41a00c000c0001200700c060008226
  | 6, 2, 10 => 0x1600c1486201800002380003c01c0983e0c800180001f01600c14806028c0000001e00e0080e800500002c0f0070b2030003000016078038210cc00180001f01600c0303d018c0000580300c1ec0008960000781200700403000300000e0180c00c0be01180008401607803850018c0001200700c0301115a600002c019270300540030000161a80301802800180000b00e0180c017000c000058070e603c060006
  | 6, 2, 11 => 0x780382103a00018b0000060600a02e05800180001f01600c03018002c0000f01900c57806016600002c0180609600044b0000160780392601800180000b00e0181e849008c0000f00700c0f42f800600002c0f0072ba57000300008601c2000601800180000b03c1001a00c000c0007b81e00e00806000600056c0f05d00c0600630001e400c030180280c580000b03c01c3403b000c0000f80b1d40180c0146
  | 6, 2, 12 => 0x2c038030420500030000160781080c0d600180000b00e0181e95f000c0000580300c0f41000060160780187313003000380003c01c1483901800180001e0ba0180605b112c0000580300c050630006000078038132380740030000161a81480602800180000b00e0a403017000c000058da00601806000600002c0181802821400300000c0600a03005800180000b03c08406145000c0000f0070260f8330006
  | 6, 2, 13 => 0x2c0180602800024300004801c0301801807180000b0060187a814000c0000596200e0d806000600001c0302803003002300001601c5f00c00802180000b0060181b80c000c0000f0070521583d000600002c0f0070a01e80430000160780396101800180000b0060181f014000c0004900300c05016000600002c0301802e14400300003c01c1081405800180000b03c0a406160000c0000581e0060846d8006
  | 6, 2, 14 => 0x5a43680700c06006300001600c030d402800180000b03c01cb4018018c0000580300c060b3800600002c0f0070305980030000160780382912600180002400e0600602e044c0000581e00e01806165600000c030180960b000300003c0180c00c2c816d80001e2c60180c00c062c000038290ac03027800600002c0385001813c0430000060180c01d06201180000b0060a431014000c0000580300c0f40a8006
  | 6, 2, 15 => 0x2c0f0070420740030000160781487201800180006d0060180c014000c0000581e00e1400601a600002c0180621407400300001600c030182d800180580705215c0a000008e000058032d60600a000600007c0580300c06023b00003c01c2000609a00180000b0060189e014000c0000f00708007417000600002c0f03416c0300030002d401c030180180c580001e00e0180c00e000c0000581e00e0f4428006
  | 6, 3, 0 => 0x78038130aa00044b0000160180c0142dc00180000b00e0a49200c008c0000384000c07427800600001c030180020c40230000164400301803a00180000700c0601e15f26cc0000581e0180ec3580060000cc0380603003018b00001600c0303e00200180000b00601817814000c0000581e00c0600616d600002c018060180100430000160780386302800180000b00e0080604f000c0000581e00e0e0080006
  | 6, 3, 1 => 0xc030182e60b00030000da01c0301801801180000700c06006172062c00003806030030b882260000780987203003018b0000060980301802800180000b0065c003014000c0000581e0060843400060000782e8060300a82db000016078038c201802180001e00e0080c01d000c0000f0070520180700060000780381307c07400300003c00c0301803a07180016f04801c03018018c078038030800180e8007
  | 6, 3, 2 => 0x2c0f00700c06c00300001600c0303d02800180001920a0180c00c02cc0000f80b03c01c1080c60001b4038060305e402300001600c030182f000180006d00e37c0c00c008c0000597700e0180a000600002c0f00704232400300003c0180c00c1880c580000b03c01c06176000c0000580300c4ac0a000600000c0301405800044b0000160780397501800180000b2c400c1080c000c0000581e00e018ba0006
  | 6, 3, 3 => 0x2c0f0071521e800300001600c1080602800180000704c0180c00c008c0006c00b0060180a0006000078038132f819800300001600c0981413200180000b00c06010030000c0000580300c060380006000078038062f60300030000161bc030180dc00180000b0060601002e000c0000580300c060bd000600002c6d06f00c1b800300001601c0780c13822580000b00e0a42700c000c00019807052018060316
  | 6, 3, 4 => 0x2c0f007042080003000016078bf82101800180000b0060a40a015000c0000580300c0509900060001b40382900c03002300003c01c2000c1fc00180000b0060180c014038c02c0f00308015c06000700002c0382901e0300030000160780381d07600180001e0320180c00c02cc000058072fc018060356000078030390300300b300001601c1080c2be00180000b2fa00c03014000c0000581e00e1e8000086
  | 6, 3, 5 => 0x2c0380605e00002300001600c0317c02800180001e00e0440300c000c02c038030520180080070000900380601808844b0000160781487a0d600180018303c01c1081d000c0000581e0526080601660000780c8e10300300b30001e4078038210180c580000b12400c03020000c0000580300c0600b800600001c0984e03003018b00001600c0303e08e00180000b03c01c14981000c00005806030030c00006
  | 6, 3, 6 => 0x2c0f007030030c3300b03c00c14898018001c000eb03c01c0100c000c0000581e00e08438800600007c0581e00e0301db00003c0640301830a05980001e00e1400602c010c0000f01905201806016600002c0384001e03000300001600c0301814600180000b0060181e801000c0000580327c0600a000600002c0301802e1b800300001600c0301430800180000b0060a403070000c0000586f052018370006
  | 6, 3, 7 => 0x2c018060286300030000160780380c26e02180581e0061cc7300c000e0000580300c06077000600000c4b0180280b000300001601c0301831600180001e0521581a00c000c0000581e0a00d006008600002cc5007042030023000016078c48210dc00180000b15e01c03067000c0000382101813c160006000078c400603003018b0000160780398201802180000b03c01cc38a6000c0000580300c0f4468006
  | 6, 3, 8 => 0x2c0f00705a0300430000160180c01406000180001e00e158060a6000c0000f0070265f00e800600002c0f0290681a000300001600c0c01405c00180000b006018c7014000c0000586f00e0603b0006000090018060300300e302400e00c20006018001c0001e08c0180c00c062c0000f00700403016000600002c0f021018634003000016078108db0d600180000b29a04c0c014000c0000581e00e018158006
  | 6, 3, 9 => 0x2c0386301813c00300003c1b40382101800180001f01600c09818028c0000580300c060c9800600002c018210180500030000166480180602800180000b03c01c1782e000c0000580300c08000089601601c0187302605000380001600c1c00602800180001e00e1000300c0b6c0000f0070e61580600060000780c9910300300b30000166403101802800180585d0060a403014000e0000580300c060c78006
  | 6, 3, 10 => 0x2c0380605e13c00300001600c1e80c05c00180000b03c01c1087f000c0000581e0060840e800600007c0581e00e0a43d30000861740301801816d80000b0060180c07b000c000058920060180a000600002c030180dc65c00300001601ccb00601802180001e08c0a40300c062c0000581e00e0840a000600007803806030030cab0000166500301802800180000b00e03c5b00c000c0000580300c4280a0006
  | 6, 3, 11 => 0x2c038180186700030000060180c03c02800180000b0060180c19b000c0000580300c0602580060000780381306e0300030000161a80981802800180000b0060180c19a000c000058070260600b800600002c0f0293320300030000160a40301406000180002400e0180c0de044c0000580607a0301800060000780c8060304a00b3000016078038213300018000330060180c00c062c00005803052050170006
  | 6, 3, 12 => 0x2c039a301813c00300003c0180c00c34400180000b0de0180c145000c0000580300c6840a000600002cd000603003000300003c01c0319f03a00180000b00c06000830000c0000581e00e0180c19e600002c0182900c64c00301e00e0a42b81d0000c5c0000b0060600a0d7000c0000f06500c06006031600002c0f02933a03000300001600c0c00105c00180000b03c01c1c015000c0000f0030260f80e8006
  | 6, 3, 13 => 0x2c0f1a50181ac0030000166500301800200180001f01600c03014132c0000580300c42800800600002c0f00734818000300b03c01c20062018001c0001f01607801821018c000059770060180a000600002c0f15104203000300001601c1485e01800180006d00e0180c13b008c0000581e0421a03580060001b40180603003002300003c1740301801816d80000300c0605b82c000c00001806030080160006
  | 6, 3, 14 => 0x2c0f06a04203000300003c01c0983e00200180001e00e0181e83c000c0000581e00e0501d800600000c1300603003002300003c01c1480c35200180000b03c01cd400c000c0000f00708069c060006000078038ad03005400300001600c1480609600180001f016078038211b6c0000589200601800800600002c0f0340180000430000160785483401800180000b03c01c10801000c0000580300c060d30006
  | 6, 3, 15 => 0x2c0f0070426b800300035a0780c80603003180000b00e0180780c010c0000381303005018804600002c018060305cc0030000160781480c35800180000b03c01c1080c06ac0000581e00e084d5800600002c0180627005000300001600c0983e02800180000b0060181e9aa000c0000f05d0520180605b600002c3500602826400300001601c0301713200180000b00c0600b945000c0000580305203c060006
  | 6, 4, 0 => 0x780384000c19800300006601c030180d00c580000b0060181e940000c0000581e00e01822800600002c0301808e0c00030000160780183201800180001e00e2b414815000c000059b000e0180c00c600002c0181808e0b800300001600cd780601800180000b0060180c123000c0001980714a06006031600002c0301802e1ac00300003c01c200060c800180000b00c050180f9000c0000580300c050000896
  | 6, 4, 1 => 0x2c0f0070426a89b300b03c00c148e6018001c0000b03c6dc1080c000c0000580300c6d80a089600002c0181405c4180030000160780382108e00180000b0066d403014000c000058071be4e0060046000078039b407c05400300b03c34873018018001c0001e00e04c0c055000c0000f00700403000031600002c0f0070520fc00300001601cd980601801180000b03c01cd900c000c0000581e00e030d88006
  | 6, 4, 2 => 0x2c0180600200044b00001601c0301837000180000300c0600a02c000c0000f80b03c01c108686000078038dd0180b000300000e0a42b00f01800180000b00e1400780c010c0000f0070c603016000600002c0f02906807400300006601c098180180c580000b04800c1080c000c0003680700c06034004600002c038df01801044b0000160780382110200180000b03c01c03049090c00005892006018238006
  | 6, 4, 3 => 0x580300c060dc8006
  | 7, 0, 0 => 0x2c0f0060281ac00089700002c0f00700c1a0000b4700002cdf00700c06006000700002c0f00700c0607b000700002c0f0070a00304c89c700002c0f00700c060de80070003c81980700c06006031700002c8d00700c0f40a00070000780303e0181ac16000700002cde00700c06006000700007c0581e00e0a42b80c700002c0f00700c060dd8007000078038210180b000089700002c0f00700c060dd000700002c0f00705201800800700002c0380607c050000047
  | 7, 0, 1 => 0xf00705215806000600002c0f0071ce0600a000700002c038060300302782270000780380603a2640003170000000581e00e14006008600002c0f0060301983580070003dc0f00700c0f80a000700002c0f0060185149d000700002c0f00738201806000700002c018060307000a0007000078018180180b816000700002c0f0070800300a80070000780303403003016000700002c0f00611e03035800700002cdf806030030c6800700002c038c300c030278007
  | 7, 0, 2 => 0x2ca880603007427800700002c0f00700c31c0a000700007c0f00700c1580c00c700002c0f0070183401700070000780381900c03000089700002ce180300c060060007016078018060c40600e800800002c0f007030030e1000700002c5700700c0600e800700002c0f02902603035800700007c0580700c0600a04f700002c0f0060185144c8007000078030180180c016000700002c0f18900c060a2800700002c0f0070a008406000700002c0f101030030170167
  | 7, 0, 3 => 0x2c0f0070300743b000700002c0f00700c0607e000700002c0f00700c030ae000700002c0f00700c060e4800700002c2180703003017000700002c0f00700c060e4000700002c0f0500300303589c700002c0f00700c060e3800700002c018060300302380070002a80580300c0600a000700002c0f06a05201806000700002c0f08a03003017000700002c0f007030030e3000700002c0f0070180b8000d1700002c0f0070e671406000700002c0f00700c030e20007
  | 7, 0, 4 => 0x2c0f007006084060007000078038060300a816000700002c0f007052018d5800700002c0f1cf0ae0304c800700002c3780700c060d500070000000580704203027800600002c0f0060184e835800700002c0f1cf00e08406000700002c0f00700c738e6800700002c0f00700c030e6000700007c0581e00e0180c0ef700002c0f007052018e5800700002c018060302440a000700002c0f007030030e5000700002ca080717c0f806000700002c0f00700c4940e8007
  | 7, 0, 5 => 0x2c0f00714a0606480070002a80f05d00c0f806000700002c0380f03003017000700002c0f00700c06023800700002c0380300c0504c800700002c0f00601826435800700002c0f007026030000b4700002c0f00700c0301d8007000078038960300301600070000780381801835c00031700002c039050300301700070007400f00700c06006000700002c0f0070520180603570005bc0581e00e0180c00c700002c0f0070300507f00070000780301803a1ac000317
  | 7, 0, 6 => 0x2c0f00700c06040800700002cc500300c060060047000078038060282641600070000784900300c03016000700002c0f00700c0608000070003ac0f0070265f006000700002c0f007052018d700070007440580300c06006000700007c0581e00e0180c04b700000c0301801813c16000700002c0f00700c060d5136700002c0f0070524f806000700007c0581e00e2940c00c700002c0f00704203000136700002c0f0070260600e800700002c0f00700c030c60007
  | 7, 0, 7 => 0x2c0f00700c030ec000700002ceb80700c0600a000700002c0380603003043000700002c0f0073ac06006000700002c038060183402780070000780380622423416000700002c0f00700c060ea80070007500f00700c0600e80070000780313c0181ac16000700002cc500700c0609d804700002c1200300c06006000700002c0f00300c0f806000700002c8d06a00c0600a000700002c0f00700c74c06000700002c0f00700c060e9000700002c80806030030278167
  | 7, 0, 8 => 0x7c0581e00e0180c0687000078038060303781600070000000581e00e00806000600002c0f00700c47034000700002c0380601e0603d000700002c0380603003071800700002c0380c1320b82780070007680581e00e01806000700002c4500603003027800700002c0380601813c000d1700002c0f00300c3d406000700002c0f007042030370007000078038060307641600070000001200700c06006022600002c0f00700c0f89d80070003600f80b03c01c0602e7
  | 7, 0, 9 => 0x60c0580300c0600a000700002c0f003052188060007000078038063bc03016000700002c0f00700c06081000700002c0f1dd00c06006000700002c0f0070d00b800089700002c0f00700c7700600070000780389603033c16000700002c01806030050358007016078038131300600a000800002c0f0070e630806000700002c0f00700c030001db700002c0f00700c3040a00070003281200700c0606f000700002c1980700c0f806000700002cdf80700c0600a0007
  | 7, 0, 10 => 0x2c0f00700c05083000700002c0180603005000089700002c0f00725406034000700002c0f1e300e0180600070007880f00702606006000700002c0f0073c201806000700002c0f1e000c06006016700002c0f00703003017000700002c038061de13c00089700002c0f00700c2d80a00070000780381801835c7f0007000078030180281ac16000700002c0f0070c603000089700002c0f0073be0301700070000781200708001806000700002c0f04600c0600e8007
  | 7, 0, 11 => 0x2c0f00700c23c0e800700002c0f0a900c0303580070003dc0f007080018060007000078038063ce03016000700007c0581e00e0189280c700007c0581e00e06006076700002c0c00c05c1ac27800700002c0f0070420300003170007980581e00e1400c00c70000780380607c07416000700002c0f00700c79406000700002cf200300c0600600070000000f0070800180e800600007c0595100c0600604f700002c0f00302606034000700002c0380603012cd58007
  | 7, 0, 12 => 0x2c0f00700c060f5000700002ca080300c0f806000700002c0f08b00c06006000700002c0380603057c3400070000780382912c03016000700002c0f00700c0bc00089700002c0f00700c2d8cc000700002c0f19200e0180600070003600f80b00e0180604f700002c0f00700c0603d0007000078038060300f000136700002c0f0070307a417000700002c0f00700c060d5107700002c0f00707001806000700002c0f0060181ac00008700002c0f007030030f40007
  | 7, 0, 13 => 0x2ca080717c0600a000700002c3780700c0300008970003c80f00714a06006031700002c0f0072ba06067000700002c0f00703033c17000700007c0581e00e04c0c00c700002c0f00707c05017000700002c0f007052018d5136700002c0f00702647006000700002c0f00702606064800700002c038060302800b800700002c0f00705204c0e800700002c0f00700c7b0f580070003600581e00e01806089700002c0f00700c0f80605b700002c0f007052018238007
  | 7, 0, 14 => 0x2c0380603003027800700002c0f0072160180a0007016078038290ae030000048000078038060307bc0e800700002c0f0032d606006000700002c038dc03003027800700002c1200305201806000700002c0f0070a00600e89c700002c0f00300c4f00600070000780380601829816000700002c0180603003097800700002c0f00700c42806000700002c0f00700c060061ee700002c038060d013c00089700002cf680300c0600a000700002c0f0070e604c0a0007
  | 7, 0, 15 => 0x7c0581e00e0a403068700002c018060300508b800700002c0f00700c0749d000700002c0f1f300c060a0000700002c0f0070522f80a00070000780387300c03016000700002c0f09200e01806000700002c0f0073e401806008700002c0f00716c0300a800700002c0f10100c06050016700002c0382912003027800700002c0f00700c060f880070000780381307c03000031700002c0f0073e006006000700002c0f00700c06041800700002c0f17f00c060340007
  | 7, 1, 0 => 0x2cc800300c0600a000700002c0f00700c0744c800700002c0f006030074a280070000783680700c0609d800700002c038df03003027800700002c0f00700c06087800700002c0380607a05000004700002c0f006030030fb000700002c0395d00c060af80070003c80f00700c0603403170007d40f81e00e04c0c00c700002c0381801857c3b00070000783680300c0600600070002a80f05d00c0600a000700002c0f1f400c0603700070000780380603a000188b47
  | 7, 1, 1 => 0x2c038e103003027800700002c0f00700c44810000700002c0f00700c060fd800700002c03813030030af800700002c038060307e827800700007803813030030001f970002ac0f00700c03016000700002c018060260600a000700002c0f00705203017000700007c0581e08c0180c00c700007c0581e00e0180c064700002c0f04600c06064800700002c0f00300c0600a000700002c0f0070420301d800700002c0f1f8030030fb800700002c0f0070c604c060007
  | 7, 1, 2 => 0x78038060ac0f806000700002c0f0070422f806000700002c0f006030030b7000700002c0f00700c0609b936700002c0f00700c030110897000078038180d00b816000700002c03806400030ff800700007c0f00700c0f80602c700002c0f0070527f806000700002c0380603033c27800700002c1980700c0600a000700002c0380607c05027800700002c0f00703013417000700002c0f006030030fe800700002c0f007030030fe000700007803806278074160007
  | 7, 1, 3 => 0x2c01806030030188047000078038060300309c800700007c0581e00e0184780c700002c0f0060181ac000b4700002c0f00700c19c00089700002d0180300c06006000700001c030181de13c16000700002c0f00700c23c648007000078038ad00c06006000700002c0381301813c00089700002c0f1cf0ae0600e800700002c0f00700c44c0a0007000078038060300301e000700002d0100603003027800700007c0581e00e0180a08970008040f007026060060007
  | 7, 1, 4 => 0x7c0581e00e0a40980c700002c8c8030300301700070005a40580300c06006000700002c0f00700c0f877800700007c0581e00e0180c066700002c0f00700c82006000700002c0f00702606010000700081c0f00700c0600e800700002c0f0070300306b800700002c0f00700c06103000700002c0f17f02606006000700002d0280700c06006004700002c0f20400c06006000700002c0f0070520183d000700002c0f00603007435800700002c0f00300c060cc0007
  | 7, 1, 5 => 0x2c0382900c03027800700002c0f00714a0f806000700002c0f00700c0600620d700060c0f0070260600e80070008300f00700c06006000700002c8c8060300301800070002a80f05d00c4ac0600070000780182600c06006000700002c0f00300c1a04c800700002c0f0074160308300070003c80f00702606006031700002c0f00700c68406000700002c0f0032e001806000700002c8d00703005017000700002c0f00741406006000700002c0f00700c061048007
  | 7, 1, 6 => 0x7c0581e00e0180613a70001bc0380603003016000700002c0f11d03003017000700002c0f00700c06050000700002c0380603013427800700002c0f00700c0600a05b700002c0f00700c07400008700002c0f00300c4ac060007000078018060180b000089700002ca080300c0600a000700002c0f0071520180e800700002c0184200c0600a00070000000580300c06010000600002c0f00603003107000700002c0381803a0b827800700002c0f00700c0f8258007
  | 7, 1, 7 => 0x7c0581e00e01806099700007c0581e00c06006145700002c0f1ed38003017000700002cc500700c06034004700002c0f00700c3244c800700002c0f00300c0f406000700002d0780700c06006000700021c7901e00e0180c00c700002c0f00708003017000700007c0f00700c0600e8317000078038290ac06006000700002c0f10100c0300b089700002c0f0070a006006008700001c030180d013c16000700002c0f17700e0180600070003ac03813030030278007
  | 7, 1, 8 => 0x2c0380603003109800700002c8c81e00e08406000700002c0f00742404c06000700002c0f00700c3d434000700002c2180700c03000089700002c0f00700c0300006c70003c80f04600c0600603170000780381303005000031700002c0f08a00c030000897000078038061b60b000089700002c0f00700c0f48b800700002c0f00700c07508800700002c0f00742001806000700002c0f00700c0f834000700002c0f0030520180a000700002c0f0070420d8060007
  | 7, 1, 9 => 0x2ca880607c0302780070008580f00700c060060007000078038c300c03016000700002c01806030030000e97000078038ad05201806000700002c0f0030260304c800700002c038210300302780070000780382900c0301e000700002c0f00700c854060007016090018060c406006000800002c0f0072540304c800700002c0f00742803017000700002c8c89200601806000700002c0f00700c46c0a000700002c0f00705215c0a000700007c0f00700c4f00602c7
  | 7, 1, 10 => 0x2c0f0070520306b800700002c038be03003000054700002c0380601e0300008970003c80f00700c23c06031700002c0f0062380303580070003600581e00601806000700002c0f0072480600609c700002c0f00603032435800700002c0f0070300310c800700002c0f21800c06006000700002c0f02900c07435800700002c0390500c03000089700002c0f00300c06000800700085c0f00708001806000700002c0f0060301a0c6800700007c0581e39e15c0c00c7
  | 7, 1, 11 => 0x7c0f00700c0600a02c700002cc480700c060af800700002c0f00c05c1ac0008970003281200700c06006022700002c8e8060300302780070000780381900c5780600070000780380603003016022700002c0f17d00601806000700002c0f00700c0310d800700002cf980300c06006000700002c0380601857c9d000700002c0f00304201806000700002c0f00707c0303b000700002c0f00700c0610d000700007c058070060180c014700007c0581e00c0600606b7
  | 7, 1, 12 => 0x2c0f00743e0600a800700002cc500702606006004700002c0f1890260603700070160780380308001806000800002c0f00700c0610f000700002cf680638003027800700002c0f0070521403d000700002c0f00700c4ac0605b7000078038060ac0600a000700002d0e80700c06006000700002c0384000c03027800700002c0380601857c4c800700001c0981801813c16000700002c0301801857ca2800700002c0f00700c0310e000700002c0f09223a018060007
  | 7, 1, 13 => 0x2c8d00700c06025800700002c0f00700c0603a800700002c0f0070420186d800700002c0f0030520300a800700002c0f0070260f806000700002c0f12a03003035800700002c9700300c0600a000700002c0f0070520d006000700002c0382d17c06006000700002c0f0070426d806000700002c038b303003110000700002c0f00700c0302d92c70003dc0f00707c03017000700002c0382917c03000004700002c0f00300c0600601c700002c0f00704215c060007
  | 7, 1, 14 => 0x2c0f00705201850000700007c0581e00e2a40300c700002c0f0070263d406000700002c0f00700c074000b4700002c0f00703089417000700002c0f00707a05017000700002c0f00744806006000700002c0f00700c031118007000078039b400c0f806000700007c058070300301704f700002c5780300c06006000700002c0180603005025800700002c0f00736601806000700002c0f00700406006000700002c0f00703007511000700002c0f1ed442018060007
  | 7, 1, 15 => 0x2c0f00704203000016700002c0f00700c4f034000700002c0f0071be4e006000700002c038060304ec00004700002c0f00703005513800700002c0f0071b803000089700002c038290a00302780070002840581e00e0840600070000000f00704203016000600002c0180603003000004700002c0f00705214006008700002c0f00700c0804c800700002c0f00718e03017000700002c0f17f00c0304c800700007c0581e00e01806008700002c0f006030031130007
  | 7, 2, 0 => 0x2c0f00300c5f006000700002c0f00700c06115800700002c0f00300c060d5800700060c0f00700c0744c800700002c0386a00c0600a00070000780384000c0600e800700002c0f0070301c017000700002c0f00700c0611500070002a80f05d27c06006000700002c0390400c0600600070008a40581e00e8a00c00c700002c0180603005034000700002c0f013030030c6800700002c0f00714a0600a000700002c0301801857c3580070003c80f00700c0304c8317
  | 7, 2, 1 => 0x3dc0380607c03027800700002c0395600c06006000700002c0f00603008035800700002c0f0070304a017000700002c0f00300c060d700070000780380601834016000700002c0f00327c06006000700002c0f04600c0f806000700002c0f00700c0f83200070000783680700c06034000700002c0300c0d613c00089700002c0f0071be03000089700002c0f0070528b806000700002c0380603003116800700002c0f22c00c06037000700007880806030030160167
  | 7, 2, 2 => 0x2c0195d00c0600a000700002c0f0074640603400070003c80f00603003035831700002c0f00700c33c00089700002c0380607a05027800700002c0f00700c06118800700007c0581e0520180606b700002c0f0071c203000089700002c0f00746006006000700010c0380603003016000700002c038e70300302780070003281208a00c0600600070000780380c1320b81600070000784500603003016000700002c0f0070528bc060007000078038060180b0000d17
  | 7, 2, 3 => 0x2c0f0070300311c000700002c0f0070260311b80070008d80581e00e0180c235700002c0f00743e0a40a800700001c8280603003016000700002c0f00700c0f833000700002c0f00700c0f891800700002c0180603003000054700002c0f00718203017000700002d1a00700c0600600070002a80581e00e08406000700060c0f00603007435800700002c0f00700c8cc06000700002c0380618e03027800700002c0392e00c06006004700002c0f00700c0605d8007
  | 7, 2, 4 => 0x2c0f00700c4940a000700002c0f0070300503b000700002c0f00700c1a11e800700002ca080717c06023800700002c0f22c00c0605c800700002c5780305201806000700002c018130300300a000700002c0f00700c0300023c700002c038060301c027800700002c038180280b800004700002d1d80300c06006000700002c0f0070264f006000700001c0300f03003016000700002d1d00700c060d5800700002ca880603005027800700002c0f007472060060007
  | 7, 2, 5 => 0x2c0182d00c06006000700002c0f0072e00183400070000783680702606006000700007c0581e00e0180c01d700002c0f0c500c06006000700002c0f00700c4700e800700002c0f0070a00f80609c700002c0182900c03000004700007c0581e00e018060b4700002c0f00700c7b046800700002c038180183f827800700002c0f00716c03017000700002c0f0060300311f800700002c0f00736a01806000700002d1f00300c0600600070000780c00c05c1ac160007
  | 7, 2, 6 => 0x2c0f00700c90c06000700002c0f00703a0b800089700002c0f00700c0f425800700002c0f00700c0603e000700002c0f00748406006000700002c0f00700c0606f022700002c038060304a027800700002c0f15100c06077800700002c0f00700c3043d000700002c0f00724e0600800070003600f81e00e0180602c700002c0f00700c23520800700002c0f00700c06120000700002c0f00700c0603f000700002c0f00700c06024936700002c0f0070180b8830007
  | 7, 2, 7 => 0x2c0f00700c0312380070003ac0f00702603000089700002c0f00700c91806000700002d2280700c0600a000700002c0f00700c13400089700002c0f0c51be0600600070000780380607c074000317000078038290800180e800700002cc500700c0304c804700002c0f18900c1b84c80070002a80f0070260f806000700002c0f0070260600a000700002c0f00727c0600605b700002c0f0070520303d000700002d2200603003027800700001c0300c13213c160007
  | 7, 2, 8 => 0x2c0f00300c060d5136700002d2581e00e0180600070007d40f81e00e0180c01d7000078038dc03003016000700002c0f0030260600e800700002c0f00300c030c6000700002c0f00300c06023800700002c0300f06806006000700002c0f0072540600e800700002c0f00700c0612524970000780189603003016000700002c0f00700c4ac34000700002c0f00607c030a2800700002c0f0070306603b0007000078038060d00b000089700002c0f00700c061240007
  | 7, 2, 9 => 0x60c0581e00e084060007000078038060309280e831700002c0f00700c93c0600070000000580300c0600a000600002c0f00705230806000700007c05a4e03c01c0300c700002c0f14d02606006000700002c0f0070420303580070003281200700c06006000700002c0f00749a06006000700002c0f00700c0f434000700002c03806182030278007000078038291200301600070000000581e00e18c06000600002c0f00603003126016700007803806030030160007
  | 7, 2, 10 => 0x2c0180603005008000700002c0f15100c06034000700002c03806030074af800700002c0f006018264c6800700002c0380616c03027800700002c8d00700c05000089700002c0f00721603017000700007803806030074001f970000180c00c0d613c16000700002d2880700c0600a0007000078038df03003016000700002c8c80300c03000089700002c0f00603003128016700002c0f00700c46000089700002c2180700c06015000700002c0f007026060cc0007
  | 7, 2, 11 => 0x2c0f0070422fc06000700002c0f0070261a04c800700002c0f00700c06098800700002c0380300c0f80a000700002c0f00705203097800700002c0f00607c03035800700002c0f0072e004c0600070002a80f05d03003017000700002c0f00300c63806000700002c0f04600c0600a000700002c0380601841827800700007c0581e0060180c068700002d290072fc01806000700002cc500603003035804700002c0f0072ba0600a800700002c0f1cf0ae0f8060007
  | 7, 2, 12 => 0x2c0f17f00c0600e800700002c0f11d00c03000089700002c0f003030030170007000078038060300304d000700002c0f00700c12c99000700002c0f0070528a006000700002c0f0060680600600070003600581e00e0183400070000780380603033c1600070000780380607c05016000700002c0f0061ea03035800700002c038060300512a0007000078038e10300301600070000000581e00e01817800600002c0180603003000253700002c0380603a13c000897
  | 7, 2, 13 => 0x7c0581e00e0188e00c700007c0581e00e0180c0c9700002c0f00700c0612c00070003c80f00700c030188b4700007c0581e00e0a40301d700002c0f0c505201806000700002c0f00603003018000700002c0f00700c23c0a000700002c0f00700c0612b800700002c0f0070264ac06000700002c0f0070304ec170007000078038130180b000089700002c0f08a00c0606f000700002c0f0074ac06006000700002c0f00704201834000700002c0f0074aa030170007
  | 7, 2, 14 => 0x2c0387302603027800700002c5791d00c97406000700002d2e00717c06006000700007803806030190d7000700002c0f0070260f406000700002c0f00700c0612d800700002ca080300c06023800700002c0f00700c0609a000700002c1980703003017000700002c0f1900c40600600070160782e80305201806000800002c0383e0180b827800700002c0f00700c0612d00070003c80f00700c0600e831700002c0380603012c00004700002c018060300312c8007
  | 7, 2, 15 => 0x2c0390b00c03027800700002c0f00700c0304a000700002c0f19200601806000700002c0f00300c0603d000700002c0f0074c001806000700002c0390500c0609e800700002c0f0130301a0358007016078038030e604c06000800002c0f00705205434000700002c0f00705204c0a000700002c0f0074be01806000700007c0581e00e03017089700002c0f0070260312f000700002c0f00703036c17000700002c018060300500009c700002c0f1ed00e084060007
  | 7, 3, 0 => 0x780381803a0b81600070002a82e8060300302780070000780382900c03016000700007c0581e00604c0c00c700002c0380603003130800700002c0f1ed23a01806000700002c0f06a00c06034000700002c0f0070a00600a09c700007c0581e00e4a80c00c700002c0382917c03027800700002c0f15102606006000700002c018060180504c800700002c0f00705207467000700002cc480300c0600a0007000078038c20260600603170000788081900c060060167
  | 7, 3, 1 => 0x2c0f26500c060a0000700002c0f00700c99034000700002c7601e00e08406000700002c0f00704236c0600070000780380603013416000700002c0f00700c06131800700002c0f00700c0509d0007000000058030520180a000600002c0f19400c06006000700002c0f00712c0600600070000783680700c0304c800700007c0581e00e9880300c70000783680700c2740600070000000580300c0f406000600002c0f00700c06015000700032812007052018060007
  | 7, 3, 2 => 0x7c0580700c0600615f700002c0f0070525740a800700002c038060304ec27800700002c0f00700c0504c800700002c0f00704204c06000700002c0f09200601806000700002c0f006030050a2800700002c0f00712e01806000701600c0306203003000004800002c0f00700c5f0340007000078038060300313380070003600581e00e04c06000700002c0f00700c99806000700002c018060300302780070003ac0f00708001806000700002c0f007026060008007
  | 7, 3, 3 => 0x2c0f00700c0300026a700007c0580700c03027889700002c0380603036c27800700002c0f00700c060ec800700002ca080603003018000700002c0f00300c0744c800700002c0f0071ce03000089700002c0f00603003134800700001c0c90500c06006000700002c0f00727c06034000700002c0f0070a0060cc09c700002c0f00627803035800700002c0f0070300301705b700002c0f00712003053000700002ca080303003017000700002c0f26800c060060007
  | 7, 3, 4 => 0x783680603003035800700002c0f00705203136800700002c0f00305203017000700002c0f0070300313600070004fc0f00700c0600600070004680380603005016000700002c0f02900c0d00600070000780382900c33c16000700002c0f00700c0f408000700002c0f00700c0606f0007000464018060300301600070000000580300c06000800600002c0f0070e624006000700002c0f00702606135800700002c0f00700c0609e800700007803806278050160007
  | 7, 3, 5 => 0x2c0f00700c15400089700002c0f26e00c0600600070003c80f00700c06064831700002c0f00603005035800700001c0301803a13c16000700002c0f06a02606006000700002c0f00700c77806000700002c0f02900c03018000700002c0f00700c6604c800700002c0f1cf0ae0600a000700002c0f00702606076800700002c0f00712c06067800700007c0581e00e0180c02070000780382103003016000700007c0581e2fe0180c00c700002d2880700c060008007
  | 7, 3, 6 => 0x2c0f00700c79c06000700002c0f00713e060060007000078f680638003016000700002c0f007026060d5800700002c0f0030300306b80070000780384000c03016000700002c0f0070183f800089700002c0f00700c0f80e800700002d3800700c0600600070000780380603003137800700007cc181e00e0180c01d70000788e80603003016000700060c0f00700c4700e800700002c0f00700c1c000089700002cc500700c0600e8047000078018060300301e0007
  | 7, 3, 7 => 0x2c0f00705201815000700002c0f00300c68406000700002ca089200601806000700002c0f00700c0613a27370000793900603003016000700002c0f0070180ec00089700002c038060300302785b70000780381900c06006000700002c0f00700c4a000089700002d3880700c0600a0007000078038060720600600070005080f00700c0f806000700002d2e00300c06006000700002ca081e00e08406000700002c0f00700c3d40e800700002c0f0070265f0060007
  | 7, 3, 8 => 0x2cde007026060060007000078038180180f13b800700002c0182900c03027800700002c0f006030074c6800700002c0f00700c0613b000700002c0f1cf2e015c06000700002c0f05703003000275700002c0f00700c0500000870000780385603003017000700002c0f0071520180a000700002c0f00705225806000700002c0f007026060d7000700007c0f0070300301702c700002c0f00603066035800700002c0f00700c35406000700002c038180280b8278007
  | 7, 3, 9 => 0x2c0f0074f401806000700002c0f00700c1fc00008700002c0f17700601806000700002c0f0070303bc17000700002c0f00700c1a0c6000700002c0f00300c06050000700002c0f00700c060a1800700002c0f00700c03053000700002c0f0060d0264358007000078038960301a016000700001c0981801813c00031700002c0f17000c0303580070009e40581e00e018060007000078038290a003016000700002c0f27800e01806000700002c0f006030030b00007
  | 7, 3, 10 => 0x780300c0d60b000089700002c0f00300c0f834000700002c0f0070520186f000700002c0f00705260806000700002c0f0070309f817000700002c0f0070e601806000700007c0581e006018060997000078038060ac0603d000700002c03806028000020897000078038191c206006000700002c0f0073680600a800700002c0f15100c0304c80070008f8038060300313e8007000078038130300300027c700002c038290ae03027800700002c0f0074f6060060007
  | 7, 3, 11 => 0x2c018060c40600a000700007c038060300302782c700002d4000700c06006000700002c0f0290a00d006000700002c0f00603028037000700002c0f02900c050358007000078038e703003016000700002c0f0072240603b000700002c0380300c0f40a000700002c0f00607a03035800700002c0f00700c0044c800700002c0f00703012c17000700002d3f80300c0600600070004fc0f00705201806000700002c0f00625603035800700002c1200300c060340007
  | 7, 3, 12 => 0x2c0f00700c5f03300070003281200700c31c06000700002c0f00700c0f864800700002c0f0070180540000870000780380618e03016000700002c0f0071520300a800700002c0f00700c4f00e800700002c0f00700c06142136700007c0581e3120180c06e700002c0180603003141800700002c0f00700c06094800700002c0f00700c06006282700001c0305603003027800700002c0f0070306a83b13670000780380607a05016000700002d4080700c060060007
  | 7, 3, 13 => 0x7c0581e00e0187a80c70000780381905201806000700002c0f01301826435800700002c0f0070c606006000700002c0f00700ca2006000700002c0f00700c06049800700002c0f18900e0a40a800700002c0380300c060380007000a1c038060300314300070003280580300c0600a000700002c3780700c06037000700002c0f0070520309b800700002c0f0070301a017000700007c0581e00e0181f00c700002c018060300740a000700002c0f00700ca14060007
  | 7, 3, 14 => 0x2c0f00700c050000b47000078038180183f816000700002c0f00700c52c0a000700002c0f06a00c0304c800700002c0f00700c060a500070003600581e00c03035800700002c0f00700c0614480070000780381900c060c2800700002c0f007026060d5136700002c0f006030004358007000078038060301c016000700002ca080717c03000089700002c0f007026030c600070000783680700c0600e800700002c0f00702606023800700002c038060303bc278007
  | 7, 3, 15 => 0x2c038064ba03141800700002c0f00743e01856000700002c0f08a00c06006022700002c0f00704203034000700002c038a503003027800700002c0f00700c06145800700007c0581e00c0600618d700002c0f00716a06006000700002ca88180180b827800700002c1200302606006000700002c0f0030260f806000700002c0f00716406006000700002c0f0072540f806000700002c0399600c06006000700002c0f00751406006000700002c0f02100c030358007
  | 7, 4, 0 => 0x2c0f00700c06017800700002c0f00700c060a7000700002c0f00700c67c06000700007c0581e00e04c0c068700002c0f00700c6ac4c800700002c0f00700c4e09d800700002d4600700c0600a00070000000580300c06023800600002c0f00724a030170007016078038290ae0300003180002a80f05d00c030000897000078038060304a016000700002ceb8070260600a000700002c0380603012c2780070000780381900c06006016700002c0f00300c4e0060007
  | 7, 4, 1 => 0x2c0f00700c6b84c800700002c0f0070a003053000700002c3780700c06006000700002c0f00727c0304c800700002c0f0060180c07c800700002c0380607c030af800701601c0305703005000004800002c0f00300c03000089700002c6d06f00e01806000700002c7600300c03000089700002c0f0073ca0303b000700002c0f02901805435800700002d4700700c06006000700002c0f28d00c06006000700002c1980700c0603a800700007803813030030188047
  | 7, 4, 2 => 0x2c0f0072ba08406000700002d4900700c0600a000700002c1980700c03000089700002c0f00752201806000700002c0f0070520b406000700007803806030074d7000700002c0f1f300c06037000700002c0f0060e406006000700056c0581e00e0180c00c700002c0f09200e0183400070003ac0f0070e604c0600070000780380618203016000700002c0f00700ca4006000700002c0f28f00c06006000700002c038060301a027800700002c0f00700c4ec000897
  | 7, 4, 3 => 0x780380601841816000700002d4b00700c06006000700007c0581e00e0189e00c700002c0f0062f803035800700002c0f0060306ac3580070000780380616c03016000700002c0f00700c0f810000700002c0f006030a5435800700002c0f17f00c0f80600070000783680719806006000700002d4a00700c0600a000700002c0f0072e00180e800700001c030180280b000004700002c5780300c97406000700002c01806030a4c06000700002c0f0070e6140060007
  | 7, 4, 4 => 0x2c0382900c3bc27800700002c0f0060306b835800700002c0f00718601806000700002c0f00700c4ac0e800700002c0380624a03027800700002c038180181d82780070000780380603a0b000089700002c0f13e03003035800700002c0f00753001806000700002c0f1fe0ae0600600070003c80f00700c0f806031700002c0f0070260603d000700007c0580300c06006014700002c0192700c0600a000700002c0f29700e01806000700002c0f0070521a0170007
  | 7, 4, 5 => 0x2c0f00700c060a900070002a80f006030030b2000700002c0382932c01806000700002c0f00700c320060007000078038060300f034000700002c0f00700c0f40e800700002c0f04603003017000700002c0f00700c0614c800700002c0f00606830406000700002c0f00703019017000700002c0182900c0600a000700007c0f06d00e0180c00c700060c0f00700c0f80e800700002c9700300c06006004700002c0180607a06006000700002c03806248060060047
  | 7, 4, 6 => 0x2c0f00700c06033800700002c0f00700c0302d889700002c0f00700c0614d800700002c038060301240a00470000780383e0180b816000700002c0f0070301a06b800700002ca080300c03000089700002c0381303003027800700002c0f00705205008000700002c0180603007400800700007c0581e00e0180c0147000078038060300502f800700002c0380653403027800700002c8090500c06006016700002c0f00700c4700a000700002c0f00700c060060227
  | 7, 4, 7 => 0x2c0f00711e03017000700002c0f00300c6d806089700002c0f0030180b88300070000780389602606006000700007c0581e0060180c01d700002c0f00700c6a89d136700002c0f006224060a2800700002c0380653a03027800700002c0f15100c0600e800700002c0f0070280b800089700007803873026030160007000a700f00700c060060317000504038be03003016000700002c0f09200e04c06000700002c0f00700c31c6f000700002c0f00336a018060007
  | 7, 4, 8 => 0x780382917c03016000700002c3780705201806000700002c0f00703019817000700002c0f0072540600a000700002c0f00700c6a84c936700002c0f0060306a8a2936700002c0380603003150800700002c0f0070260744c800700002c0f0c500c0609d800700002c0f00700c11c4c80070000780390b00c03016000700002c0f00700c06150000700002c0f00753e018060007000078038960182641600070000780381932206006000700002d4f00700c060060007
  | 7, 4, 9 => 0x2c0f00700c06152800700007c0581e00e0180c198700002c350060300300a000700002c7601e00e0186d800700002c030180180c0c6800700002c038060300300b80070003600581e00e0180e800700002c0f0070e6a900600070000780395d00c0601e000700002d5180300c0600600070000000581e00e08406000600002c0f00700c06151000700002c0f0030260600a000700002c0382900c1a0278007000078038180180f03b000700007803813018000188897
  | 7, 4, 10 => 0x2c0f00700c06157000700007803aad03003016000700002c0f0075580600600070003281200300c06006000700002c0f00755606006000700007c0581e00e5c00300c700002c23006030030278007000aa80f00700c060d700070000780180603003016000700002c038060301902780070000780380603003154800700002c0f007052aa0060007000a9c0581e00e01806000700002c1200300c0304c800700002c0f0070420180e800700002c0f00754c060060007
  | 7, 4, 11 => 0x2c0f00724e0600a800700001c0303e01813c16000700002c0f01303007435800700002c0f00601863035800700002c0f0070184e817000700002c0f00603011c35800700002c0f0070520740a800700002c0380609c0600600070000784b0180181ac1600070002100581e00e01806000700002c0f10100c06006016700002c0380603057c0a000700002c03806030050d58007000078038060304ec160007000078038130300301e000700007c0581e00e018340997
  | 7, 4, 12 => 0x7c0581e00e0189580c700002d5880700c06006000700007c0f00700c03016089700002c0f08a00c0600600070000780380603036c16000700002c0f00700c030000d1700002c0f0032ba0600a800700002c0f00700c03158089700002c0380602813c00089700002cc500700c0f806004700002c0f18900c0f837000700002c0f0070268200600070000780381803a0b800031700002c0f2af0ae06006000700002c0f0060306a83593670000cc03806030030160007
  | 7, 4, 13 => 0x7c0581e00e0181e80c70160780182900c03000025800002c0f0070e639c06000700002c0f17f00c0600a0007000078038060260f80e800700002c0f00756606006000700002c0f00656406006000700002c0f0070a00603d09c700002c0380611e03027800700002c2180700c06006000700002c0f00700c1ec000897000078038060ac03000089700002c0f06a00c0600e800700002c0f00304203000089700002c0f00701826417000700002c0f018018514170007
  | 7, 4, 14 => 0x7c0580300c0600a000700002cdf80603005035800700007c0581e00c0603406b70000780381900c0609400070000780393c0180b816000700002c03829026030278007000078038060180b0002b570000780180603033c16000700007c0581e00e0a403014700002c0f0070420300009c700002c0f1cf03003136800700002c0380603019827800700002c0f00705201806022700002c0f09200c70006000700002c0f00700c0615a00070000780384600c060060317
  | 7, 4, 15 => 0x2c0f00700c0615b800700002c0f00727c0600e800700002c038500300302789c700002c0f00607c030c6800700002c0f00702606050000700007c0581e2a20180c00c700002c0f00700c1e84c800700002c0380601e06006000700002c0f18900e08406000700002c0f00700c5f00e800700002c0390500c06006000700002c0f00700c0615b00070160780380305204c0600080003c80f00700c0600a031700002c0f00700c3bc00089700002c0f1011c2060060167
  | 7, 5, 0 => 0x2c0380603005018000700007c0581e00e0180c001700002c038060184e8278007000078038060300301605b700002c0f0070260f834000700002c0f09200c24406000700002c038060300515d00070005040180603003016000700002c0f00700c12c00089700007c0581e00e04c06099700002c0f00714a03000089700002c0f2b900c06006000700002c018060300500a800700002c0380303005017000700002c0f0180180b835800700002c0f2b800c060060007
  | 7, 5, 1 => 0x780182900c03016000700002c0f00700c0615e000700002c0f00700c060d52bb700002c018060301a000004700002c0380601826427800700002c0301801851427800700007c0581e00e0840300c700002c0f0070260300006c700001c0301803a13c0003170003600f80b03c01c0300c700002c0f00300c0304a0007000078038180280b816000700002c0f00700c4e03400070002a80f05d00c06015000700002c0f00700c060c0800700002c5780300c060340007
  | 7, 5, 2 => 0x2c0f0070180b800008700002c0f0071b806006000700002c0f0071520301700070160780182900c03000016800002c0f0da00e01806000700002c0f00703005042800700002c0f00312c06006000700002c0f10105201806016700002c0f00700c1a000089700002c0f00717c03053000700002c0f0060301e83580070000780384000c03000031700002c0f00700c0615e800700002c0f00630406006016700002c0f00300c06015000700002c039051c2060060007
  | 7, 5, 3 => 0x2c0f2c400c06161800700002c5780300c44806000700002c0f08a05201806000700002c0f00300c0504c800700007803806030b080e800700002c0f09700601806000700002c0f0070e62f8060007000b040f00702606006000700007c0581e0260600606b700002c0f0070183f9600007000078038290ae03016000700007c0581e00e0a40601570000795f80700c06006000700002c0f00700c05063000700002c0f007018af800089700001c0313c01813c160007
  | 7, 5, 4 => 0x2c0f09200c0303580070006283680700c060060047000078038060180f163000700002c0f00700c060bc800700002c030180181ac27800700002ca880601813c000897000078038060180f09d000700002c0f0071be06006000700002c0f00758a01806000700002c0180607c0300a000700007c0581e0d40180c00c700002c0f00300c44846800700002c2180705201806000700002c5780700c97434000700002ce785703003027800700002c0f00700c0f4100007
  | 7, 5, 5 => 0x2c0f0070264e006000700002c0390505201806000700002c578030260600600070007440580700c0600a00070000000581e00e0301d800600001c0301802813c160007000078038060180f04c8007000078030180180f0a280070000783680700c0f806000700002c0f00700c060f4800700002c0f007018b2017000700002c0f0070181d800089700002d63806030030278007000078c480700c0601e000700002c0f00300c0606f000700002c490070060180a0007
  | 7, 5, 6 => 0x2c0f00700c0f80a000700002c0f0070182646b800700002c0f00700c074c6000700002c0f00700c06166800700002c03806030b3027800700002c0f00759606006000700002c0f0071c206006000700002c0f00603a26435800700007c0581e00e018be00c700002c0382900c03c06000700002c0f00705203165000700002c0f00700c060fd00070000780389603007416000700002cc500700c0600a004700002c57ac900e01806000700007c0581e00e0180c1ab7
  | 7, 5, 7 => 0x78038060303bc16000700002c038a900c03027800700002c0f00700c3d40a000700002c0f0070260300008970160780180613006006000800002c0f007030054002d0700002c0f20200c06006000700007c0581e00e0180c1ae700002c0f00747206034000700002c0f00759e01806000700002c0f00700c06167000700007c0581e00e4f80c00c700002c0f0290180b835800700002c0f00700c0dc06000700002c0f00700c06067800700002c01813030030000047
  | 7, 5, 8 => 0x780c80300c06006000700002c0f00700c0f40a800700002c03806030074718007000078030180180f035800700002c0f006030b4c35800700002ca88060300315d000700002c0380300c06025800700002c0f00313e06006000700002c2180700c060b6000700002c0f00700c05000048700002c0f00700c0601505b700002c0380601813c00008700002c1200300c0600e800700002c0f00300c0f80e800700002c0f00705203169000700002c0f0075a2060060007
  | 7, 5, 9 => 0x2c0f00700c2804c800700002d6b80700c06006000700002c03806030030cb800700002c0f006030280a280070000780380603012c16000700002c0f0075ac01806000700002c0f2d500c060060007000078038a503003016000700002c0f00700c0f8cc000700002c0f00700cb5006000700002c5780702697406000700002c0f00700c6d83408970000780380603007418804700002c0f006030050c6800700002c0f0070d00b883000700002c0f0c500c060340007
  | 7, 5, 10 => 0x2c0f00700c31c060227000078038060180b16e000700002c0f00700c060b3800700002c0f2af13006006000700002c0f00703007417000700002c0f00705201806000700002c0f0075b601806000700002c0f0070180b8000b4700002d6d00300c06006000700002c0f00705237006000700002c0f0075b206006000700002c0f01801835c35800700002c0f0071840600609c7000b600f00702606006000700002c0f00708024006000700007803056068060060007
  | 7, 5, 11 => 0x2c0f00700cb8406000700002c0f007064018060007000078038060301a01600070000780385d00c0600605b70003ac0f00702606006000700002c0f00700cb8006000700002c0f00700c06026800700002d4900300c0f806000700002c0f00700c3500a000700002c0f00300c03053000700002c0f04600c03000089700002c0f00700c19000089700002c0f00700c060c2800700007803806030b7c16000700002c0f2de00c060060007000078038060300316e8317
  | 7, 5, 12 => 0x3280581e00e08406000700002d7300300c06006000700002c0f00603003172800700002c0f0070420300e800700002c0f00603028035800700002c0f0070ae03053000700002c038060300317200070000790280700c06006031700002c018065c606006000700002c0380603005c00016700002c0f0030e601806000700002c0f00700c06171000700002c148060181ac27800700002c0f00705237c06000700002c0f0075b637c0600070003281200700c060340007
  | 7, 5, 13 => 0x5440301801813c16000700007c0581e00e0180c047700002c0f00705201867800700002c8c80300c06006000700007c0581e00c0304c86b700002c0f00700c4f00a000700002c0f00700c0608c000700002c0f0070421a000089700007c0f00712c0600602c700002c0f0070e615c06000700002c0f0075d2018060007000ba00f00702606006000700002c0f00703003173800700002c0f00705238406000700002c0f00603003028800700002c0f00700c0300001a7
  | 7, 5, 14 => 0x2c0380601813c000b4700002c0f15100c0f80600070000780380624a030160007000078038180181d816000700002c0f00700c4280e800700002c0f00700c060b600070007440f80b0060180c00c70002ac0581e00601806000700002c0f00700c06175000700002c0f0070266d806089700002c0f00700c19800089700002c0f00607c1a035800700007c0581e00e04c0c01d700007c0581e00e0180618c700002c0f0c502606006000700002c8d00700c0600a0007
  | 7, 5, 15 => 0x2c0f0060301a018000700002c0f00642a03035800700002c038be03003176800700002c0f00700c03002008703c01c1480601807400031800002c0f0070a00304e089700002c0f09200e0180e800700002d7600603003027800700002c0380603007427800700002c0f0030301a017000700007c058240060180c00c700007c0581e0060181f00c70000783680700c0600a000700002c0f007052bac06000700002c0f00606806034000700002c038290a003c060007
  | 7, 6, 0 => 0x2c0180601826400004700002c0f006030030ac800700002c0f08a00c31c0600070003281200702606006000700002c0f0075de06006000700002c0f007080018060007000078038130300301600070000780381307c0300e800700002c0f0072ba4940a800700002c0f00700c0f800800700002c0f00700c0bc0a000700002c5780300c0304c800700007803aee03003016000700007ced00b03c01c0300c700002c0f11d00c06006000700002c018060303bc278007
  | 7, 6, 1 => 0x2d0e806030030358007000bc40f00700c06006000700007c0581e00e0600602e70003800f05d00c06006000700002c0f00723803017000700002c0f00703032417000700002c0f00601851400089700002c03806224060af800700002c0f00705207417000700002c0f27200c06006000700002c0f00700c0617800070004540581e00e084060007000000058030260600a00060000780380603a00018889700002c0f0060300307f800700002c0f0070301e80009c7
  | 7, 6, 2 => 0x581e00e0a43d000600002c0f00700c060062f3700002c0f00627003035800700002c0f00712c060340007000078038060300f00e800700002c0f0c000e08406000700002c0f00705214006000700002c0f00700c03179000700002c0f01307c03035800700002c0380603005018804700002c0f0b800c0f80600070000780382900c1a016000700002c0f10100c0609401670003ac0f00705204c06000700002c038060306a8af936700002c0f007052018268007
  | 7, 6, 3 => 0x3c80580300c0600a000700002c0f17f00c06023800700002c0f0072e00180a00070000780380603019016000700002c0f0130680600600070000780381303033c16000700002ca08071862f806000700002c018060301a027800700002c0f06a00c0f806000700002c038060300317a000700002c2185d00c06006000700002c018060309740a00070005a40580700c0600a000700002c3780300c0600600070000780387302603000031700002c0f26500c060370007
  | 7, 6, 4 => 0x2c0f01303003018000700002c8d0070520180a000700002c0380300c05000089700002c0f0060181ac0008970000782e80603003018816700002c8c80305201806000700002c0180607a0300a000700002c0f00700c8200e800700002c0f2f600e08406000700002c0f00732206006000700002c0f09200601834000700007c0581e00e0180c07a700002c0f0070300746b8007000bd40581e00e01806000700002c0f1cf0ae03000089700007823006030030160007
  | 7, 6, 5 => 0x2c0f0071ce06006000700002c0381801857c17000700002c0390500c06094000700002c0f00700c4ac0a0007000078038060280b000089700002c0180603005017000700002cb101e00e08406000700002c0f0075f601806000700002c0f00700c0f8d5800700002c0f00705208406000700002c0f00700c0317d000700002c0f00300c36c00089700002c0f2f900c06006000700002c0f0075f006006000700002c0f00700c030002f77000078038060305cc160007
  | 7, 6, 6 => 0x2c0f00700c0f8d7000700002c0f00700c0f40a000700002c0f2fd00c06006000700002c0f006332060060007016078038030520180e800800002c0180603003038000700007c0580700c0600604f700002c0f00727c0f806000700002c578064ba03035800700002c0380623803027800700002c0f00700c060bc000700002c3780603003037000700002c0f00700c0617e000700002c038060303242780070000780380611e03016000700002c0382900c074278007
  | 7, 6, 7 => 0x7803b0012c03016000700002c0f0c500c0304c800700002c0f00700c060bd00070000cc0380603003000031700002c0f00702606015000700002c0f0070306600a800700002c0f0075fe01806000700002c018060300500080070000780382902603016000700002c0380c05c13c00089700002c0f11d0520180600070000780380603019816000700007c0581e12401c0300c700002c0f00318601806000700002c0f2fe00c06006000700002c0f00700c061128007
  | 7, 6, 8 => 0x2c0f00700c060380007000078038500300301609c700007c0581e0060180c014700002c0f00700c0602a800700002c0f1e32fe01806000703c01c0305703007400031800002c0392a03003027800700002c0380601e30406000700002c0180603003176800700002c0f00633a06006000700002c0f15100c0600a000700007803b0100c06006031700002c0f00300c06006022700002c0f00703008017000700002c0f17f03003017000700007c0581e00e0180e8997
  | 7, 6, 9 => 0x60c0f007030074170007000078038060184e81600070000780381900c06034000700002c0f0070300307f00070160780184205201806000800002c0f0070520318200070003c80f00703003017031700002c0f007052a900600070000780380660603016000700002c0f0070260504c800700002c0f09200604c06000700002c0f00708014006000700002c0f0fd00e01806000700007c0581e00e0a40602e700002c0f00760406006000700002c01813030030278007
  | 7, 6, 10 => 0x581e00608406000600002c0180603005046800700002d8300703003017000700002c0f0070260606f000700002c018060300300030570003281200700c0304c8007000078038060182641600070000780301801851416000700007c0f00700c0600603c700002c0f0070300301d800700002c0f0070420180a000700002c0f00700c06094000700002c0f0073040600609c70002a80f0070800180600070003600581e00e0180a000700002c0f007026448468007
  | 7, 6, 11 => 0x2c0f00700c05099000700002c0f0295f201806000700002c0382916603027800700002c0f00700c1a053000700002c0f0070e626006000700002c0f0070527e006000700007c0581e00e060060d770000000580300c0504c800600002d8400300c06006000700002c0f00636c030358897000b040f00700c0600e800700002c1980700c06006031700002c0f00c05c41835800700007c0581e00c0600e86b700002c0f00760e01806000700002c038060bc060060007
  | 7, 6, 12 => 0x2c0f007064030000317000078e785703003016000700002c0f00700c0f823800700002c0f00705239c06000700002c0f0060309203580070000780389607c03016000700002c038060300802780070000000581e00e0846d800600002cbf80603003027800700002c0f0070e601834000700002c0f0072ba0544c800700002c0f0130300503580070001b40380603003000004700074405b0900e0180c00c700002c0f0070520500a800700002c0f0500680600609c7
  | 7, 6, 13 => 0x78030180181ac16000700002c0f00700c4e00e80070003dc0f00700c0f826800700002c5780300c0600e800700002c0f00300c03068000700007c058070520180604f700002c0f00700c0f8d5136700002c0f007030c3586000700002c0380603005000004700002c0f0071c206094000700002c0f06a00c0600a000700002c0f00661603185000700002c0f0070300309b89c700002c0f0070260f80e80070002a82185d00c06006000700002c0f00700c0600b8007
  | 7, 6, 14 => 0x60c0380603007427800700002c1200300c0f806000700007c0581e00e0180c0a0700002c018060300740000470000780381902606006000700002c0f00301826417000700002c0f00700cc3806000700002c0f0060680304c800700002c0f00300c030000d170000780380619e26416000700002c0f0071ce060268007000328120060300303580070003c80380603003027831700002c0f00700c2d806000700001c0180603005016000700007c0581e00e084060007
  | 7, 6, 15 => 0x2c0f00703003188800700002c0f00700c060d52d0700002c018060182652c8007000c401200700c06006000700002c0f0070420300a800700002c0f00700c07400089700002c0f00700c5f00a000700002c0f0060182641800070160786900302606006000800007803806030030d480070000780381311c06006000700002c0f00700c0600630f70002ac0581e00e01834000700001c030180180f0af800700002c0f16300c06006000700002c2180300c060060007
  | 7, 7, 0 => 0x2c0f00702603053000700002c0f00700c06189000700002c0180601e06006000700002c0f0070520307f000700001c0c00c05c13c16000700002c8280300c06006000700002c0f00700c0f400800700002c0f00727c0600a000700002c0f00700c050c2000700002c0f0210181ac0008970000900380603003018804700002c0f00705201838000700007c0581e00e0181f06870006b40581e2020180c00c700002c0f15d03005435800700002c3680700c060060047
  | 7, 7, 1 => 0x2d8b80700c06006000700002cb500700c06006000700002c0f0070300318b000700002c0f00762a01806000700002c0f00705201894000700002c0f00707c0301700070000780301819e1ac16000700002c0180662806006000700002c0f00700c06051800700002c5780700c9740e800700002c0f007626060060007000078038060180b000008700002c0f00700c23846800700002cc500703003017004700002c0f1890301b8170007000078038a900c030160007
  | 7, 7, 2 => 0x2c0f0070522f806000700002c8c80300c06038000700002c0180601826427800700002c0f00700c0618d800700002c0f006030030d600070000780c8060300300001670003600f80b03c00c0300c700002c0f00712c0304c800700002c0180603005018000700002c0f00700c0618d000700002c0f0071ea03017000700002d8c80700c06006000700002c0f00700c0a84c800700002c0f00763001806000700002c0f0070e604c06000700002ca080717c060060007
  | 7, 7, 3 => 0x2c7600300c06006000700002c0382900c05000004700002c0f0031b806006000700002c3780700c06034000700002c2180700c0600605b700007803b1e03003016000700002c018062240600a00070000780389627803016000700002c0f00300c1a00008970002ac0581e00e04c06000700002c0f00700c0f446800700002c0f00700c0f83d000700002c0f0180180b8c680070002a80f05d00c06006000700002c0f007052c74060007000078038060acc70060007
  | 7, 7, 4 => 0x2c0f00727c4ac06000700002c0f09603003035800700002c038130303bc27800700002cc48060301b827800700002c0f00700c0609d800700002c0f0060300a835800700002d9000700c06006000700007c0581e00e0189c00c700002c0f00700c3784c8007000078038a503003000031700007c058af0060180c00c700002c0f0070300318f8007000078148060181ac16000700002c0f00305224006000700002c0f00300c06006000700007c0581e00e04c1f00c7
  | 7, 7, 5 => 0x2c0f00700c0607700070000780389603005016000700002c0f00700c32400089700002d6480700c0600a000700002c0f00700c06192000700002d9180603003027800700002c0f0031be06006000700002c0f007052c8806000700002c1980700c06006000700002c0380607c03027800700007c0580300c06006004700002c0f01900c06006016700002c0f00700c6d80e889700002c0f32100c06006000700002c0f00703a0b883000700002c0f0c500c0600e8007
  | 7, 7, 6 => 0x2c0f00764e4f806000700002c0f0070300313b800700002c0f00700c0601f800700002c0f0031c206006000700002c0f00718601834000700002c0f00622423435800700002c0f00700c06193000700002c0380603000400004700002c0f0060301b800107700002c0f00700c050c6000700002c038061ea03027800700002c0f0071be0609d800700002c0f00700c03192800700002c0f00602826435800700007c0581e00e01806089700002c0f0070a02d8060007
  | 7, 7, 7 => 0x3dc0f0071ce0f806000700002c0f00725403000089700002c03b2900c0600600070003281200700c0600e800700002c030180186342780070000780380603007416000700007c058af00e0192e80c700002c0f00603037835800700002c0f00727803017000700002c0f0070520603d00070000780381303003194000700002c0f00700c030002b5700002c0f00300c06067800700002c1200300c0600a000700002c0f00300c0f80a0007000078038060180b0000b47
  | 7, 7, 8 => 0x2c0f0130e40600600070000783680703003017000700002c03806030cb827800700002c0f00703003196800700002c0301801805018000700002c038130301a027800700002c0f0070802f806000700002c0f00765806006000700002c3780702606006000700002d9580700c06006000700002c0f00302603000089700002c0f00700c06034022700002c0f00700c06195000700002ca08070522f80600070000780381900c0304c800700002c01818018050170007
  | 7, 7, 9 => 0x2c0380601857c00089700002c0f00703005017000700002c0f00702636c00089700002c0f00607c07435800700002c0f0070180b800330700002ceb8075480600600070002a80f05d05201806000700002c0f00700c0600605b700002c0f00704207400089700002ca080300c06006000700002c03806030030b90007016078018061cc0600600080003dc0580300c0600a000700002c0380603005000253700002c0380665e0600600070000780380607c0301e0007
  | 7, 7, 10 => 0x160780385d0520180a000800002c0f00700c060c7800700002c0f33400c06006000700002c0f00303007417000700002c0f0ea00c06006000700001c0305601e0600600070000780c80603003035800700002c0f0060680600e800700002c0f0030520180600070000000581e00e08434000600002c5780300c06010000700002c0f33300c06006000700002c0f00603003062000700002c0f33203003017000700002c0f00766206006000700002c0f00707c0306b8007
  | 7, 7, 11 => 0x2c1980705201806000700002c0f00700c080000897000078018060301a016000700002c0380627803027800700002c0f17f00c03000089700002c0f0070700180a000700002c0f3210520180600070003ac0f00302606006000700002c0f00603007418000700002c0f00300c06026800700002c0f00718604c06000700002c0f007052aa034000700007c0581e00e0199a80c700002c0f0070520189d8007000078038130300300003170002780f00700c0600e8007
  | 7, 7, 12 => 0x2c0f00700c0f850000700007c0581e00e0192180c700002c0f00702606006022700002c4900300c0300a000700002c0f00700c060c9800700002c0f0070520186d800700002c0f10100c0603401670160900380305201806000800002c0f00703066017000700002c0f0070300319b800700002d9b00700c06006000700002c0f0070420300a000700002c0f00705215c06000700007c0581e00e03017106700002c0f00745e0600a800700007c0581e18a0180c00c7
  | 7, 7, 13 => 0xce00f00700c06006031700002c8d00300c0600a000700002c2180700c06034000700002c0f07300c03035800700002c0f0070d026417000700002c0f08a00c06034000700002c0f00700c4280a000700002c0f00700c1a0000d1700002c0f0072e003017000700060c0f00700c07400089700002c5780700c9741000070001b40380603003027800700002c0f00700c1a068000700007c0581e00e04c0c01470003c80f00700c03018889700002c0f006018298358007
  | 7, 7, 14 => 0x78038060ac06006000700002c0f0340300300009c70000782300603003000031700007c6502400e0180c00c700002c0f00304206006000700002c0f00700c0619d000700002c038061de2642780070000780380603019000031700002c0f00705203186000700007c0f00700c0600602c70000780380623803016000700002c0380603005027800700007c05a4b03c01c0300c7000078038060303241600070000780382900c07416000700002c0f00700c060063397
  | 7, 7, 15 => 0x2c03806030cf827800700002c0f0070300319e800700002c01806030074278007000078038130300307f00070000000f80b0060180c014600002c0f00725603017000701601c018060260600a00080000780380c05c0b000089700002c018060300504c8007016078018130ae0600600080000780380603033d9e000700002c0f19400c0600e800700002c0f00700c0603d800700002c0f00700c0319d800700002c0f00712c0600e800700002c0f09200e0180a0007
  | 7, 8, 0 => 0x7803806030031a0000700007c0581e00e0840608970000780392a03003016000700002c1200300c060008007000078038060300740033f700002c0f00700c06077800700007c0581e00e5740c015700002c0f0070520180605b700002c0f00707a03017000700002ca080305201806000700002c0380601e0603400070002ac0581e00c03035800700002c0180603003025800700002c0f0920060180e800700002c0390500c06034000700002c0300f014060060007
  | 7, 8, 1 => 0x2c0f00700c061a1000700002c0f00700c0613f00070000000581e0520d006000600002c0f0070524480a800700002c0f2b900c0603400070003800f00702606006000700002c0f0180d00b835800700002c0380603066027800700007c0581e00c0f80606b70000781980700c06006031700002c0f0070301d800136700002c0f0030800180600070000780181303003016000700002c0f00705205017000700002da080300c06006000700032812007254060060007
  | 7, 8, 2 => 0x2c0f00702603068000700002c0f04600c06006031700007c0581e00e0a51400c700007c0581e00c0d00c00c700002c0f00714a0600600070003600f80b03c01c03068700007c0f00700c0606782c700002c0f00700c060cd000700007803806030d1416000700002c0f15103003017000700002c030181de1ac27800700002c0f006380031a2000700002c0381309c06006000700002c0f34300c06006000700002c0f00603024c35800700002c0f101026060060167
  | 7, 8, 3 => 0x2cc500700c4e006004700001c0301801857c16000700007803806030031a3800700002c0f08a02606006000700002c0f007026030000d1700002c038060d026427800700002c0f00700c061a30007000078038060300f00a000700002c0f00700c060cd800700002c3780700c0304c80070003c80581e00e08406000700002c0397000c03027800700002c0f00700c06025800700002c0f00708015c06000700007c0581e0060600602e700007803829026030000317
  | 7, 8, 4 => 0x2c0f00704203017000700002c0f00601406006000700002c018060306a80a000700002c0f007052018c9800700002c0f0070183f88300070003600581e00e03017000700002c0f0070300506b800700002c0f00769201806000700002ceb80717c06006000700002c5780300c0f806000700002c0f00305214006000700002c0f00703000417000700002c0f00769001806000700002c0f00705203069800700002c2180702606006000700007c0581e00c060060307
  | 7, 8, 5 => 0xd2c0f00700c06006000700002c0390502606006000700002c0f00700c6840a000700002cc500700c03002089700002c0f18900c1b800089700002c0f00705224034000700002c0f007030d2817000700002c0f00700c06034000700002c0180607c0300000470000000586a00c0600a00060000000580700c0600b80060000780381303003018816700002c0380625603027800700002c0380300c06010000700001c0300c09e0b000089700002c0f0071b8060340007
  | 7, 8, 6 => 0x2c0f00717c2d806000700002c0f007052d3806000700007c0f0070520180602c700002c3780603003035800700002c0382900c05027800700002c0f00769a01806000700002c0f18900c060a000070000783680700c0600600470000780381900c0600e800700002c0381301e060060007000078038060302dc16000700002ca0807030031a6000700002c0f0070300315f000700002c0380607a03027800700007803806030080160007000078bf806030030160007
  | 7, 8, 7 => 0x7c0580300c0600604f700002c03806030d4027800700002c0f007052031a6000700002ca880603003027800700002c0f0031ce06006000700007c0581e00e2580c00c70003dc0f00300c0f806000700002c8080300c0600a000700007c0581e00e0180c02a70000780382900c15806000700002c03806030d3c0a000700002c5700700c06006000700002c0f0070a001806008700002c0180603003143000700002c030180d01ac27800700002c0f0071be060340007
  | 7, 8, 8 => 0x2daa00300c06006000700007c0581e00e0180a099700002c0f00601863400089700007c0581e12400c0300c700002c0f0071c206034000700002c0f00700c49406000700002c0f00700c42800800700002c0f0070300303b000700002c0f00300c0f40a000700002c0f007052031a9800700002c0f0061b61ac0008970003600f80b03c01c0980c700002c0f007030031a9000700002da880703003097800700002c0f06a03003017000700002c0f00700c0304c8227
  | 7, 8, 9 => 0x2c0f0070261a000089700002c0f18800c06006000700002c0f00700c061ac00070003600580700c03027800700002c0f00700cd5c06000700002d3f80700c0600a000700007c0581e00e0188908d700002c0f007052d5806000700002c0380603000427800700007803b5503003016000700002c0f00700c060d3000700002c0f00300c0307c800700002c0f00300c31c06000700002c0381301826427800700002c0f00705201877800700002c0f00700c074530007
  | 7, 8, 10 => 0x7803b0000c03016000700002c0f00300c06038000700002c0f00705229406000700002c01806030031ac800700007c0581e00e0180c0de700002c0f06f00c06037000700002c0f0075dc06006000700002c8280603003000016700002c0f0072f803017000700002c0f0c300c03035800700002c01806030050a0000700002c578072fc01806000700002c0382100c03027800700002c0f0070306ac17000700002d8800700c06006004700002c0f0070e60180e8007
  | 7, 8, 11 => 0x2ac0581e00e0180e800700007c0581e00c0600a06b700002c0382901805427800700002c0f00701835d2f000700002c0f18900c060a3800700002c0f00705226006000700002c0f00603003035822700002c0f00700ca7406000700002d3280700c0600a000700002c0f0070306b817000700002c0f0030300307f000700002c01806030050000e9700002c0f0076b401806000700002c0f0fd00601806000700002c0f00705201825800700002c0f007026060060007
  | 7, 8, 12 => 0x2c0f00700c00806000700002ceb80300c0600600070000783680700c4e006000700002c0f10100c0304c816700002c0f00705203c06000700002c350060300302780070007d40f00702606006000700007c0581e00e0181f01d700002c0f0c500c0f806000700002c0f0070520183400070000780180601826416000700002c0f0072540606f000700002cc50c500c06006004700002cf980300c0600a000700002c098180181ac27800700002c0f00300c060940007
  | 7, 8, 13 => 0x2c0f00603051400136700002c0f00700c4e00a000700002c5780300c0600a000700002c0f08a00c0304c800700002c0f00300c3040600070000000581e04203035800600002c0f04600c06006000700002c0f00700c06032000700002c0f00702606067800700007c0f0070320180c00c700002c0f0070260f80a00070000782e8060300300005b700002c0f00700c0f4d500070003ac0f00702606034000700002c0180601805000089700002c03806030d6c278007
  | 7, 8, 14 => 0x780380607c03016000700002c0f00700c060b9800700002c0180603005000004700002c01806030031af000700002ca882900c03027800700007803806030031ae9f970006280380603003016004700002c03806030031ae0007000078c48060301b816000700002c038062f803027800700002c0385001e0600609c70000783680700c03000089700002c0f2a603003035800700002c2180700c0304c800700002c038060306ac27800701607801813130060060008
  | 7, 8, 15 => 0x580300c0f80a000600007c0581e00e018060a6700002c8c80300c06034000700002c0f007026d80060007000078038290a015806000700002c0f007052d7c06000700002c038060306b827800700002c0f00700c05000089700002c0f00705269c0600070009e40f80b03c01c0300c700002c0f0070520303b000700002c0393e03003027800700007c0581e4f001c0300c700002c0f00300c2d806000700002c0f0070307201700070003281200700c0f8060007
  | 7, 9, 0 => 0x2c0f05d00c0600605b700007c0581e00e1cc0300c700002c0f0072ba0f80a800700002c0f00700c06033000700002c0f00700c06091800700002c0f0070ae2d806000700002c0f00300c07400089700002c0f00601834035800700002c01806030030c6800700007803806030d8416000700002c0f00704206034000700002c0380601e0304c800700002c038060306e827800700002c0390500c0304c800700002c0f00300c030830007000078038061ea030160007
  | 7, 9, 1 => 0x2c0f00726a06006000700002c0f0070306a817136700002c2180603003035800700002c0f0070186301700070000780301801863416000700002c0f00700c031b1800700002c0f00703011c17000700002c0f0e103003000016700002c0f00705204c06000700002c0f00735e01806000700002c0f00c1320b835800700002c5780700c9740a000700002c03806030a4c0a000700002c0f00700c061b1000700002c0f0060181ac000d1700002c3780700c0600e8007
  | 7, 9, 2 => 0x2db281e00e01806000700002c0f00700c061b2000700002c0f007026b8406000700002c0f0060680f806000700002c0f007080018340007000078038130301a016000700002c0f0070a00600609c700002c0f00700c0f4a000070000780380607c33c16000700002c0f00702606026800700002c0f00700c66000089700002d2900300c06006000700002c0f00300c06189000700002c0f11d00c0603400070160780382901805400031800002c0f007600258060007
  | 7, 9, 3 => 0x2c0f00700cda006000700002c1200603003018000700002c0f00607c03018000700002c0f00704244806000700002c8280603003035800700002c03806030d9c27800700002c0f0030e604c06000700002ca080317c06006000700002c0f00700cc0c0600070002ac0f80b03c01c0300c700002c0f00700c061b3000700002c018b300c06006000700002c0f0070e603067000700002c0f1ed00c70034000700002c1200303003017000700002c0f00307c030170007
  | 7, 9, 4 => 0x78368c500c06006000700002c8d0070260600a000700002c0f00705201832000700007c0580700c0607784f700002c8c80302606006000700002c0f0030522f806000700002c0f006030030a2800700002c0f0071860180e800700002c0f0071b80304c800701601c0182900c0300000480000780380603007400031700002c0f00321601806000700007c0581e00e0603402e700007803806030075b5000700002c0300f030030358007000078038066d2060060007
  | 7, 9, 5 => 0x2c0f006030031b6b6c700002c0381303007427800700002c0380601863027800700002c0f00700c6d80a089700002c0f0076d606067000700002c0f0070280b883000700002c0380603011c2780070000780380627803016000700002c0f0c500c0600a000700002c0300c1321ac27800700002c0f0071be0304c800700001c4b01801813c16000700002c0f00700c0600e82270003600f80b03c0180606b700002c0f00705214034000700002c0f046052018060007
  | 7, 9, 6 => 0x2c0f0dc03003035800700002c0f0076e001806000700002c0f00700c031b7800700002c0f02906806006000700002c0f1cf0ae06006000700002c0f11d02606006000700002c0f00700cdb806000700002c0f00700c0608f800700002c038060303bdac800700002c0f0060d01ac00089700002c0f00712c0f806000700002c0f11100c06006000700002c0f00300c0609d800700000c0301801805016000700002c038060306a827936700002c0f00700c0f8150007
  | 7, 9, 7 => 0x2c1209200601806000700002c0f0070301e817000700002c0f02912003035800700002c0f37200c06006000700002c0f1ed02670006000700002c0380300c0600a000700002c0f00603003035800700002c0f15100c03000089700002c0f00700c061b8800700002c0f0071c20304c800700002c0f00708004c06000700002c0f0072ba06182000700002c1980300c06006000700002c0180607c030278007000078038062780f806000700002c0f02400e084060007
  | 7, 9, 8 => 0x78038060300501600070000780380603033c0e800700007c0580700c0603404f700002c0f00700c03000103700007c0586f00e0180c00c700002c0f2c700c0600600070000000581e00e0840e8006000dcc0f00700c06006000700002c0f0071ce06034000700002c0f00704200806000700007c0581e006018060897016078018060ae0600e800800002c0f00300c0606d800700002c0f00700c33c4c800700002c0f0070520183300070003dc0f00700c0f8340007
  | 7, 9, 9 => 0x2c018180180b897800700002c0f0070521400609c700002c0f00700c0f86f00070000780380627833c16000700002c0f00700c060dc800700002c0f00700c0616600070003dc0581e00e08406000700002c0f00700c31c340007000078038060ac30406000700002c0f37500c06006000700002d2900305201806000700002c0f00700c00400089700002c0f0df03003035800700002c0380601813dba00070003ac0f0070260603300070003281200700c0600a0007
  | 7, 9, 10 => 0x2c0f09200e0301700070002a80f05d00c0600605b700002c0f007152018060007000078038060306a81e1367000de00581e6ee0180c00c700002c0f00700c06044000700002c0f10100c0600e8167000078038066ec03016000700002d1d00300c06006000700002c038180180b82780070003800f00700c0600e800700007c0581e00e0186d889700002c0f06500c0600600070000001980700c06006031600007801806030074160007000078038062240601e0007
  | 7, 9, 11 => 0x2c0f11600c06006000700002c0f0070301a07f0007000dec0f00700c060060007000078038060303240003170000780380603066016000700002c0f00700c061bd000700002c0f00603033c3580070000780382900c07400031700002c0f00700c07468000700002c0f00607c05035800700002c0f007210018060007000078120070260f806000700002c0f0e103003035800700002c0f00700c03000008700002c0f00704205000089700007803b79030030160007
  | 7, 9, 12 => 0x780397000c03016000700002c0f00700c1344c800700002c0f00700c061be800700002c0f00303005017000700002c0f0060680600a000700002c2180700c0600e800700002c0f00300c0600605b70000000f0070260f80e800600002c0f0130181ac00089700002c0f00703a26417000700007c0581e00e30c0300c700002c018060300300037c700002c0f08a00c0600e80070160780306203003000025800002c0f00700c074000d1700002c0f02900c030a28007
  | 7, 9, 13 => 0x2c0f00770006006000700007c058070260600604f700002c0f00700c44856000700002c0f0071840600637f700002c01806030030b8800700060c0f00700c0603200070000780381900c0f806000700002c0f0060181adbf000700002c0f006030050180007000078038060300741881670003dc0f0070260f80600070003800f04200c06006000700002c0f06a00c030000897000078038060d02641600070003ac0f0070260304c800700002c038060301e8278007
  | 7, 9, 14 => 0x3ac0580300c0600a000700002c0380300c0f40600070000780380625603016000700002c0f00702631c060007000078038180180f017000700002c03806030031c080070000003680700c06006004600002c0f1cf05215c06000700002c0f00763c06006000700002c0380601e0600e80070000780381900c3d406000703c01c0301803a33800031800002c0f00712c4f006000700002c0f0070260f40a000700002c0390500c0600e800700007801813030030000317
  | 7, 9, 15 => 0x2c0f00700c03087000700002c0f00725406006022700002c8c80300c0304c800700002c0f01803a0b835800700002c0f00700c061c2000700002c0f2b800c0600e800700002c038030520180a000700002c0f02900c03035800700002c5780700cc5006000700002c0f0075fe04c06000700002c0f00700c30434000700002c0f00305215c06000700002c8d01e00e08406000700002c0f00700c6ac00089700007803b8300c060060007000079c100700c060060007
  | 7, 10, 0 => 0x2c0f00700c061c380070003600f80b03c01c0301d700002ca880300c06006000700002c0f00770c0600600070003ac0f01303003035800700002c0f0070260603800070000000f80b03c01c1080c600002c0f00700c6b80008970000780382900c050160007000078039a702606006000700002c0f00603013435800700002c0f00727c03000089700002c0f38500c06006000700002c4900700c0302780070000780380607a03016000700002c8d00700c0504c8007
  | 7, 10, 1 => 0x2c01806030050278007000078a880603003016000700002c0f0076940b883000700002c0f00700c1a083000700002c0f007714060060007000ce00f05d00c0600600070160780382900c050000168016078038060ae06000800800002c0380603a26427800700002c0f00712c0600a000700002c0f057030031c480070005240f00700c06006000700002c01b8800c0600600070000000580300c0f40a000600002c0f00700c2d8340007000078030180d01ac160007
  | 7, 10, 2 => 0x2c0f38b00c0600600070000000580300c06038000600002c0f00700c52c0600070000000586f00c06037000600002c0f0071b80600e80070000780381301826416000700002c0f00703003111000700002c0f0920060180a0007000078018060ac06006000700002c0f00702606094000700002c0f00700c6d806008700002c0380300c06000800700002c0f11d00c0304c800700002c038290180b827800700002c0f00300c0619d000700007c0f00300c0600602c7
  | 7, 10, 3 => 0x1c030180180f02780070000780382100c03016000700002c0f02103003035800700002c0f14c00e0180600070003600f00700c03016000700007c0581e00e018060d0700002c0f2ec00c0600600070000780384000c0300e80070003281200700c06000800700002c0f0070522400e800700002c8d00603005035800700002c0380f0300300009c70000780380603000416000700002c0f00703028017000700002c0f00700c0600e800700007803806030e30160007
  | 7, 10, 4 => 0x2c0f00702630406000700002c0f0071be0600e800700002c3780700c0600a800700002c0f0070a003000008700002c0180603005016000700007c0584300e0180c00c700002c0f00707c1a017000700002c0f00715214006000700002c6280603003000004700007c0581e00e0304c82e7000079c780700c06006000700007c0581e1140180c00c700002c0f00700c061c7000700007c0581e00e018060d1700007803b8d00c06006000700002c0f00300c060778007
  | 7, 10, 5 => 0x2c0f00314a060060007000078038060ac0601f80070007d40f00700c0600e800700002c038130300500000470000000f01900c0600601660000780380603026c16000700002c0380607c3bc27800700002c0f0070426a806000700002c018060301240a000700002c0381801835c27800700002c7980300c06006000700002c0f0070e604c34000700002ca080717c06034000700007803806278031c800070003800f00302606006000700002c0301803a1ac278007
  | 7, 10, 6 => 0x2d2701e00e01806000700002c0f0060304a000016700002c0f0070522f834000700002c0f0071c20600e800700002c0f00772206067000700007c0580720a0180c00c7016078038061300600a000800002c0f08a25406006000700002c0f0070262d806000700002c0f04000c030358007000078098180181ac16000700002c0f00300c06025800700002c018060300f80a00070000780382901805416000700002c0f0072160183400070000000580705203c060006
  | 7, 10, 7 => 0x2c0f10100e084060007000e500f0070300307f000700002c0f00702607400089700007c0581e0300301706b700002c0f00700c11c0008970002780f00700c06000800700002c0f007726018060007000078038960180b000089700002c1980714a0600600070000783500603003016000700002c0f00704203000008700002c0f00702603083000700002c0f00700c4ac15000700002c0f00700c0300039270002a80f05d00c06034000700007c0580700c03c0c00c7
  | 7, 10, 8 => 0x2c0380603057c00136700002c0f0071ce0304c800700002cc486f00c06037000700002c0f00719806006000700002c0192700c06006000700002c0f0073480840600070002780580300c0600a000700002c0f00700c20400089700002c0f00772a01806000700002c0f00705215806000700002c0380603028027800700002c0f00300c0603400070000780381900c0600a000700002c0f00700c54006000700002c0f00700c6a844936700002c018060302400a0007
  | 7, 10, 9 => 0x7c0581e00e01834089700002c578030300301700070000780393e03003016000700002c0f00762a04c06000700002c0f00700c06052000700002c1980700c06034000700002c0380607c1a027800700002c0f00702606051800700002c0f12200c06006000700002c0f00700c06051000700002c3780700c0f806000700007c0580700c0304c84f7000078038062f803016000700002c1200300c030000897000078038060306ac16000700002c0f0290a0030358007
  | 7, 10, 10 => 0x7c0581e00e0180c00c700002c018180180b8000047000078038060300302f800700002c5780603003018000700002c0f00773006006000700002c0f00700c06064800700007c0581e00e3700c00c700002c0f0070520180e80070000900380603003000022700002c0f0071b847006000700002c0f39700c06006000700002d4900700c0f80a000700002c0f00700c061cb000700002c0f00700c050530007000078038060306b816000700002c0f007270030170007
  | 7, 10, 11 => 0x3dc0f00607c03035800700002c0f39b00c06006000700002c0f00700c1c04c80070000780382971a01806000700002c0f00772a38406000700002c0f00700c06054000700002c0f0070e60180a00070000000581e00e0c806000600002c0f00300c49406000700002c0f0030300303b000700002c0380603003024804700002c0f39a030031a9800700002c0f00700c06006399700007c0581e00e0a44800c700002c0f00721604c06000700002c0f007052030080007
  | 7, 10, 12 => 0x2c0f00700c4a04c800700002c0f007254060060007000e7c0f00700c06006000700002c0f00607a05035800700002c0f00773c06006000700007c058060300303584f700007c0581e00e37c0c00c700002c0f007550061ce800700002c0f00700c03000155700002c0f0070182647f000700002dce00700c06006000700002c0f0e70300303580070002a80f05d02606006000700002c030180180c00000470003ac0f0070260600e800700002c0f0070180b8000897
  | 7, 10, 13 => 0x2c0f00700ce8c06000700002c1200700c06006022700002c0f00700c0f806022700002c0f00774401806000700002ca080300c06034000700002c0f0070260609d800700002c0f0074c401806000700002c038060300500002570007440f80b00e0180c01470002ac0581e00e0180a000700002c0f007052e8406000700002c578074ba03017000700002c0f0070a03040609c700002c0f00302606006000700002c0f00774006006000700002c0f00618e030358007
  | 7, 10, 14 => 0x2c0f0070a02d80609c700002c0f0060301c035800700002c1980702606006000700002c0381307c0302780070000780380603003125031700002c0f08b00c03000089700007c0581e00e0180c0cf700007c0581e00e0181f014700002c0f00700c061a2800700002c0f00700c18c06000700002c0f00700c0f424800700002c0f00700c1e800089700007c0581e00e3840c00c700002c8c80300c0600e800700002d3280300c0600a000700002c0f00700c0603405b7
  | 7, 10, 15 => 0x2c0f00701805453000700002c0f00305201834000700002c5789200601806000700002c0f0180183f835800700002c0f006030031d4000700002c03806030030af800700002c0180603003010000700007c0581e00e04c06089700002c0f0070260606d800700002c0f00700ce9c06000700002c0380627003027800700002dd300300c06006000700002c5781e00e08406000700002dd280700c06006000700002c0f0070420600e800700002c0f007748060060007
  | 7, 11, 0 => 0x2c0f00700c20c00089700002c0f0071640600a000700002c0380601813c00089700002c0f0070e60300a8007016090018060ae06006000800002c0f11d00c0600e80070005a40598a00e0180c00c700002c0f0060304a035800700002c0380602826400004700002c4900300c030000047000078038130301a000031700002c2e80300c0600a000700002c0380300c06023800700002c0f00704203000004700002c0f00700c061d4800700002ca100300c060060007
  | 7, 11, 1 => 0x2c0f00700c06010000700002c0f00700c061d5800700002c0f17f00c06006000700002c0f1ed00c7000e8007000078038060306a816136700002c0f0070800180e8007000078038130300741600070000780380601863016000700002c0f00300c06032000700002c0f00700c060063aa700002c0f00705215c3400070000780380603011c16000700002c0f00716a0600a000700002c0f12e00c0600602570000780300c1321ac16000700002c0f0070522cc060007
  | 7, 11, 2 => 0x2c0f00300c05000089700002c0f0061820303580070003c80f00700c06006031700002c0f00736c0301708970003801200700c06006000700007c0581e00e0600e82e700002c0f0c503003017000700002c1984600c060060007000078038130300f80e800700007c0581e00e0a40300c7000090018060300301600070000780180607c03016000700002c0f00705201864800700002c0f0293f003035800700002c0f00700c0605b800700002c0f00727c060150007
  | 7, 11, 3 => 0x7c0f00700c0603402c700002dd680300c06006000700007c7581e00e04c0c00c700002c0f0075ac4a806000700002c0f00300c23c06000700060c0f00700c0600e800700002c0f0070260600605b700007c0581e00e0180c04d700002c0f00700c031d6000700002c3780700c0600a000700002c0f30100c06006016700002ca0803026060060007016078018131cc06006000800060c0f0071b80600e800700002c0f10100c0f806016700002c0f00300c4cc060007
  | 7, 11, 4 => 0x2d8300700c06006000700002cc500300c0600a000700002c0f0070524a806000700002c0f00705203067000700002c1208a00c06006000700002c0f08a00c0f806000700002c0f00616c03035800700002c0f00300c06033000700002c0f0076d60600a800700002c0f00700c0605d0007000078038060ac06034000700002c0f10100c3d406016700002c0f0070521400e800700002c030180281ac00004700002c0f00700c030003ae70000000f04600c060060316
  | 7, 11, 5 => 0x2c0f00603a1ac00089700002c0f00717c0300000870003281200703003017000700002c0f0071522f806000700002c0f00326a060060007000078038180180b816000700002c0f33402606006000700002c0f006018418358007000078038060180f000089700002c0f3b000c06006000700002ca080717c0304c800700002c1980700c23c06000700002c0f0076aa06006000700002c2180700c0f806000700002c0f00305204c06000700002dd780300c060060007
  | 7, 11, 6 => 0x2a80f05d00c0304c800700002c0f0071860180a00070003dc0f00700c0f80e8007016078038060c40600e800800007c0581e00e0840c00c700002c0390500c0f806000700002c0f006030031d8800700002c0f12e00c0600601670000000580303005017000600002c0f00760001806000700007c0591a00e0180c014700002c0f0030a00600609c700002c0f00701835c00089700007c059190060180c00c700002c0f0070300306989c700007803806050060060007
  | 7, 11, 7 => 0x2c6280603003027800700002c0390500c3d4060007000078f005d00c06006000700002c0f00714a06034000700002c0f00700c0607a000700002c0f00300c0309d000700002c0f3b400c06006000700002c0f0071ce0600e800700002c0f0070300304280070000000580603005018000600002c0380601e0f806000700002dd980603003035800700002c0f00700c061d9000700002c0180607a0600a000700002c0382900c030af800700002c0f00700c061251367
  | 7, 11, 8 => 0x2c0185000c0600a000700002c0f00700c31c0e800700002c0f00700c0600a022700002c0f00300c0304c800700002ca88060303bc27800700002c0f00700c3200a000700002c0f03e0180b835800700002c0f00700c061db000700002c0f00700c031da8007000078038060301e816000700021c0f00702606006000700002c0380636c03027889700002c0f00700c0306300070000780180603007400031700002c0380c05c41827800700007c0580700c0600e84f7
  | 7, 11, 9 => 0x2c0f00700c28000089700002c0f00705201810000700007c0581e00ebbc0c00c700002c0f17f05201806000700002c0f00700c061dc000700002c0f0340300301700070000780381819e0b816000700007c0581e00e1000300c700007c0f0070260600602c700002c0f00704203030000700002c0f00776e06006000700002c0381303005027800700002c0f00700c4ec4c800700007c0581e23a0180c00c700002c0f07302603035800700002ca08be030030358007
  | 7, 11, 10 => 0xa701200700c06006000700002c0f0290ae03000016700001c0301801813c1600070003c80f0070520180603170003ac0f0070300306b8007000eec0581e00e0180c1aa700002c0301801857c28800700002c0f0180180b818000700002c0f00777406006000700002c0f02917c03035800700002c0f00700c061dc80070000780180627803016000700002c1980700c0304c800700002c0f10b00c0303580070000780385602606006000700007c0581e3da018e000c7
  | 7, 11, 11 => 0x2c0f0060680603d00070000780380607c031e0000700002c0f3bf00c0600600070003600581e00e019df00c70000000581e00e0840a000600002ce780300c0600a000700002c0f00700c06065800700007803896030031de800700002c0f0071b80f806000700060c0f0070520180e8007000ef00f00700c0600e800700002c0f00702606077800700002cc500700c0600600470000784900700c03016000700002c0f18900c06037000700002c0f0070300747f0007
  | 7, 11, 12 => 0x2c0f00700c061b0800700002c0f007026060258007000078038290180b816000700002c0f3c10300303580070000780180603005016000700002c0382101813c00089700002c0180603005000136700002cc50071be06006004700002c0395d03005427800700002ca88060301a027800700002c0f0060304ec3580070000780380603a26416000700002c0382901e06006000700007c0581e00e0a42800c7000000058920060180a000600002c0f32300c060060007
  | 7, 11, 13 => 0x2c0f00778806006000700002c0f00705218806000700002c03806030031e1800700007c0581e00c03035889700002c0f00603036c35800700002c0f00700c06128136700002c0f10100c0600a016700002c0f006030031e1000700002c0f0070300a817000700002c0f00700c49434000700002c0f0070301d834000700002c19806030030358007000bd40f80b03c01c0300c700002c0303e0181ac27800700002c0f0071be0f806000700002c0f00700c030000487
  | 7, 11, 14 => 0x2c0f00315201806000700002c0f0071c20f806000700002c0f00700c061e3000700002c0f08a00c0600a000700002c0f00700c050000d1700002c0180603005037000700002c0f00700c0304c85b700002c018180180b827800700002ca080300c0304c800700002c030340300302780070003800f00300c0600e800700002c0f00700c05068000700001c0301819e13c16000700002c0f00700c3040e800700002c0f006030030c6800700002c0f007030031e28007
  | 7, 11, 15 => 0x2c1986500c0600600070000000580300c0602580060000782e806030031e4000700002c0f11d00c06010000700002c0f00702606034000700002c030180180c027800700002c0f00700c0f867800700007c0581e00e39c0c00c700002c2180700c0600a000700002c0f3c70ae06006000700002c0f00700c0302a089700002c0f00300c03000008700002c0f00721603053000700002c0f00702826417000700002c0f09200603017000700007c7b81e00e0181f00c7
  | 7, 12, 0 => 0x780381301826400031700002c0f00700c35006000700002c5780300c03000089700007c0581e00e0186380c700002c0f00700c07483000700002c0f00715215c06000700002c0f00700403000089700002c0f3c900c0600600070000780381801835c16000700007c0581e00e0181e814700002c0f09200c03018000700002c0f0071c23d406000700002c0f00722423417000700002c0f00700c2d80e80070000780301803a1ac16000700002c0f00700c061970007
  | 7, 12, 1 => 0x2c0380601e0600a000700002c01806018000020897016078018130c406006000800002c0f00705249006000700032803806030030b8800700002c0390500c0600a00070000780380603000400031700002c038060300303e800700002c0f04614a06006000700002c0f00700c35423800700002c0f00703037817000700002c03806030031e5804700002c0f0072ba0603b00070003ac0581e00e08406000700002c0f0070ae03000008700002c0f00700c061e50007
  | 7, 12, 2 => 0x780380603003090000700002c0f00700c0311b800700002c0f007030031e600070000000f05d00c0600605b600002cc500705201806004700002c0f18905201837000700002c0f00702649406000700002c0f00725431c06000700002c038060300a827800700002c0f0180280b8358007000078038500ac0600609c700002c0180603005000031700001c1480601813c16000700007c0581e00e0180c070700002c0f0060300303585b700002ca8813030030278007
  | 7, 12, 3 => 0x2c0f0070e604c0e800700002c03806030050003ce700002ca080717c0600e800700007c0581e00e0180c128700002c018060300300a000700002c0f0070420302780070003600f80b03c01c03014700002c0f00707c07417000700002de680300c06006000700002c0f0072d606006000700002c0f04600c06034000700002c0f00714a23c0600070000780380603028016000700002c0f00700c4f006000700002c0389603003027800700007c0581e00e060060fe7
  | 7, 12, 4 => 0x2c0380622423427800700002c0f0072160180e800700002c0f00679e0303580070000783680700c06006000700007803819030030170007000078038060ac0304c800700002c0f0077220600a80070000780380607c1a01600070003ac0f0070260f806000700007c0f00700c0304c82c700002c0f00700c0f826800700002c0180640006006000700002c0380602826427800700002c579ed00601806000700002c4900300c030278007000078098180181ac000317
  | 7, 12, 5 => 0x2c0f00700c0600a000700002c0f00700c03017800700002c0380603037827800700002c0f02900c030c680070002a80f05d00c0600e800700002c0f00700c23c34000700002c0f00700c061e9800700002c0f0071b80600a0007000f480581e00e0180c00c700002c03806030031e8800700002c0f0070522f80e800700002c2180700c4ac06000700002c0f1900ae06006000700002c0f006030031e800070005240f00300c06006000700002c0f0290ae030358007
  | 7, 12, 6 => 0x2c0f3d644201806000700002c0f00700c4f067800700002c8c80300c0f806000700002c0f00300c030000b4700002c0f00700c060063d570000781200700c06006022700002c0f00700c0301115a70000783680700c060bc800700002c0f33200c06006000700002c0f00700c2ec000897000078368071be06006000700007c0581e00e0186080c700002c0f00700c3bc4c800700002c0f00704203016000700002c0f0070522400a000700002c03bd400c060060007
  | 7, 12, 7 => 0x7c0581e00e0185b00c700002ceb80302606006000700002c0f00700cdd806000700002c0f00700c0603f800700007c0f0060300303582c700002c0f006030031eb800700002c0f0c500c4e006000700002c030180281ac27800700002c0f14c00601806000700002c0f0071be0600a000700002c0f00700c0619f000700007c0580700c0600a004700002c0f00300c0600e800700002c8d00700c0f80a000700002c0f0070180b853000700002c0f00705204c340007
  | 7, 12, 8 => 0x2c0f3db00c06006000700002c0380607c07427800700007c0581e00e01806106700002c0f0070a00603409c700002c0f00700c0f4370007000f680f006030031ec800700002d4600300c06006000700002c0f00700c12c4c800700002c0f0070e603017000700002c0f0077b001806000700002c0f14d00c06006000700002c0f0076f20600600070000780380601886c16000700002c0f00714a0304c80070000780305603003035800700002c0f0077b0370060007
  | 7, 12, 9 => 0x2c0f00700c061ef000700001c0c80603003027800700002c0f0060303bc35800700002c0f00700c4e834000700002c0f11d00c0f806000700002c5781e00e0186d800700002c0f0071c20600a000700007c0581e00e0180e889700002c0f0c500c03000089700002c0f00700c030003dd700002c0f0077b80600600070003800580300c0600a000700002c0f00700c060cc000700002c0f04602606006000700002c1980700c0600e800700002c0f007026060320007
  | 7, 12, 10 => 0x2d4900300c06006000700002c0f00700c0607400070002ac0581e00e03017000700002c0f0070260500008970000780382600c06006000700002c0f00700c1a04c800700002c0f0060305143400070000780380627003016000700002c0f0060301b9f000070002bc0180603003016000700002c0f006030030a7800700002c01806030030003df700002c0f0072e001806000700002c0180617c0600a00070000780381307c03016000700002c0f00700c0dc0a0007
  | 7, 12, 11 => 0x78038062781a016000700002c0f00300c540060007000078038060180b000089700007c0581e00e1cc0980c700007c0594100e2f80c00c700002c0f00702606033000700002c0f0077c206006000700002c0f00603012c35800700002d4a00300c06006000700002c0f0a503003035800700007c0581e00e0f80602e700002c0182900c0300a000700000c030180180b000004700002c0f00702623c06000700002c0f0076e029406000700002c0f0070180b9600007
  | 7, 12, 12 => 0x2c0387300c03027800700002c0f1cf0ae06034000700002ca080300c0600e800700002c0f00700c0f40600070000000580300c05000089600002ca880601826427800700007c0581e00e42c0300c7000f900581e00e0180c00c700002c0f0070181d89d000700002c0f00700cf8c3400070000783680705201806000700002c038181de0b827800700002c03be20300302780070003281200700c03000089700002c0f00705205400136700002c03806018298278007
  | 7, 12, 13 => 0x78038130307bc06000700002c0f0072ba05400089700002c018060300300080070000780380603003098000700002c0f0060301a035800700002c0f15d00c060a280070002bc038064ba03016000700007c5501e0ba0180c00c700002c0f0070181d84c800700002c0f0180185143b000700002c0f0070180b9f2800700002c0f0070520180a000700007c0581e00e0a45f00c700002c0f18900e0603b000700002c0f00700c060248e9700002c0f00700c0600e85b7
  | 7, 12, 14 => 0x160781200705215c06000800007c0581e0060180c00c700002c0f04600c23c06000700002c0f00300c47006000700007803813018000188b4700002c0f00300c06064800700002c0f00700c061a8000700002c0f0070260309d000700002c0f0030520180e80070003ac0f0070260600a000700002c0f15100c06006000700002c0f00764e01806000700002c0f00700cfa006000700002c0f006030f9df300070000780380618406006031700002c0f006030074620007
  | 7, 12, 15 => 0x2c1980700c06064800700002c0f00705215c0e800700002c0f00700c061c6000700002c0f0074ac03000089700002c0f0071ce0f806000700002c0f0030180b800089700002c0f0070260304c800700002c0f00606803000089700002c0f013030030a280070000780380619e0b000089700007c0581e00e0180c13b70002ac0580700c03027800700002c0f0077d206006000700002c0f0070520183f80070000780381303007400031700002c0380601e060048007
  | 7, 13, 0 => 0x2c0f0180181d835800700007c0581e00e0180c0ee700002c0f00704201806000700002c0f00715201834000700002c0f0060180c0000897000090018060300300003170003600581e00e01806000700002d1d00300c06034000700002c038180d00b827800700007c0583300e0180c00c700002c2180727c06006000700007c0580700c0f80604f700002c0f007052018cc000700002c3780703003017000700002c0f00300c03000155700002c0f00700c060008007
  | 7, 13, 1 => 0x2c0f0070420600a000700002c0f0071b60b800089700021c0f00700c0600e800700002df780300c06006000700007c0581e00e0180c326700002c0f007030031653ee700002c0f00700c031f680070000780381327803016000700002c038060303bc0a000700002c0f00700cfb006000700002c0f00325406006000700002c8c80300c0600a000700007c0581e00e0180c0db700002c0f00624a030358007000079f5806030031f5000700002c0f00700c1a0000087
  | 7, 13, 2 => 0x2c0f00700c0f838000700002c0f0070e60306b800700002c0f00700c06135800700002ca097f17c06006000700002c03a8a03003027800700002c0f0077e206006000700002c0f00700c0604d800700002c0f00700c0600601c700002c4900300c0600a0007016078038130ae0600a00080008f80180603003016000700002c0f006030d6035800700002c0f00705201874000700002c0f0070ba08406000700002c0f00700c061f8000700002c01806030050000257
  | 7, 13, 3 => 0x2c0f00700c06076800700002c0f04600c0304c800700002c0f11d00c0600a000700002c0f00700c06004800700002c0f00700c1904c800700002c0f00707c0307f000700002c0f00700c061f90007000078038060ac0600e800700002c038030260600a000700002c0f0130300303580070000780380636c0301608970000780380c05c41816000700002c0f0070520300a800700007c0f00700c0600e82c700002c0f0b800c06006000700007862806030030160007
  | 7, 13, 4 => 0x780380648c03016000700002c0f00700c061ad800700009003806030031fb800700002c0f00700c0f894000700002c0f1ed00c7000a000700002c0f00712c03000089700002c0f06a00c06006000700002c0f0070800180a00070000780381303005016000700002c0f00700c031fb000700002c0f0077ea06006000700002c0f00700c061fa000700002c0f00700c0a800089700002c0f0077e606006000700002c0f00718603017000700002c01806030030af8007
  | 7, 13, 5 => 0x2c03806030031fd253700002c0f00700c0614a800700007c0581e00e0600a02e700002c0f00700c99006000700002c0f02900c1a035800700002c0f00700c3d494000700002c0f00703003017022700002c0f00700c060e5800700007c059410060180c00c700002c0180636c0600a000700002c0180601813c00089700002c0f0060300507f800700002c018060ae0600a00070007d5fc81e00e0180c00c70003cc0f00702606006000700002c0f00700c061fc0007
  | 7, 13, 6 => 0x2c0f0070521400a000700007c0581e1d40180c00c700002c0f00700c1984c800700007c0581e0060a40300c700002c0f00714a0600e8007016078030570300500001680000000180603005016000600002cc501e00e08406000700002c0f00702603000008700002c0f15105201806000700002c0f00700c06006035700002c0f00715204c06000700002c0f00700c060d5800700002c0f00300c06010000700002c0f00300c061d5800700002c038df030030000047
  | 7, 13, 7 => 0x78038560300300009c700060c0f00300c0600e80070000780395d03005416000700002c3780300c0600a000700002c0180603005000016700002c0f00700c0608f000700002c0f00700c060d7000700007c0f00702606006031700002c0f00700c37800089700002c0f00727c0600600070003c80f00300c06006031700002c0f006030031fd80070003801200300c06006000700002c038061b613c00089700002c0f006030190358007
  | 8, 0, 0 => 0x3dc0581e00e0180c06800100000581e00e0a40303e01800200000b03c01c0313c03003000400001601c030181de03027800800002c0f00300c0600614000100000581e00e04c8901801800200000b03c01db580603003000400001607803806030031ae8008000078038060307000602c00100000581e00e0180c00c5a400200000b03c01c03018018f98004000016078038180181a017000800002d3f81e00e0180c00c00100000581e00e0a40300c05800200000b03c090038060301a0004000016078030180180b8358008
  | 8, 0, 1 => 0x2c0f02400e04c0c00c00100000581e00e0180c24a03a00200000b03c01c030df0300300040000160780381303071406000800002c0f0070ba0180c00c00100000581e00e0180c00c7f800200000b03c7b40380601800044c0000160780395d03003017000800002c0f0070520184800c00100006500b03c01c0301802800200000b03c01c030dc0300300040001540780380603003016000800002c0f00700c0600e81400100000581e00e0180c00c000cfe00000b03c9940380603003000400001607803806030031418008
  | 8, 0, 2 => 0x581e0060181f00c000e0007b80b03c01c0981801800200000b1d80780380601800044c000016078038061b603000089800002c0f00700c3840c00c00100000000b03c01c030183544d9c0000b03c00c03018018000024000016078038067fa0600600080000000581e00e04c0c01d000e0000000b03c01c0300c318001c000000160780380603011c00380000002c0f0060182643580070000000f00712c0600602c000e000058af03c00c0301801800200000b00e0180c00c0d013c00400001607803018018234358008
  | 8, 0, 3 => 0x2c0395d00c0600604f00100000598a03c01c0301801800200000b03c01c030184ba07400400000007c0581e00e0180c068700002c0f00700c0603409900100000581e00e019ff01801800200001e00e0180c00c0d60b00040000160780397000c06006000800002c0f00700cbac0c00c0010000058070a00180781801800200000b03c01c0308e03003000400001607803806030031ec800800002c0f00700c04c0600011300000581e00e06403018018002000000016090018060300300038000164680f00700c060340008
  | 8, 0, 4 => 0x2c0f00700c0f40c00c00100000581e00e0180c01d05c00200000b03c01c6101303003000400015402c0f00700c06015000800007c0581e00e0181f00c00100000f80b03c01c0301801805200000b03c01c93806030050004000016079eb00700c0600600080000000581e00e0600602e000e0000598a03c01c6f81801800200001e00e0180c00c05800044c00001601c0301801813d4300080003c80581e00e0180c01d0010000c181e00e0180c00c05800200000b15e078038064ba03000400001607803806030a4c060008
  | 8, 0, 5 => 0x2c0f00700c060d506800100000594103c01c0300c000226000000016078038060301e8003800016078038063d80600e800800002c0f00700c0600e80100100000580700c0600604f6b200200000b234078038130300300040000160780385000c06006000800002c0f00700c0f80601500100000581e00e0180c06e0004da0000eb03c01c030130300300040000160780385d05201806000800002c0f00700c4480609900100000581e00e0a40301802800200000b03c01c030187fe03000400001607803806030c34060008
  | 8, 0, 6 => 0x2c0f0070060180c00c00100000581e20201c030180d000200000001601c0301801813c003800016078038180180b80009c800002d5181e00e0180c00c00100000581e39e01c0301801800200000b03c018890180181ac0040000160780382100c06006000800002c0f0071860185f00c00100006c00b03c01c030180180020000aa03c01c2e80603003000400001607803806030031e580080000000f80b03c01c09818018e0000581e00e04c0c00c13200200001e3da01c030180180b000400080002c0f00700c060060008
  | 8, 0, 7 => 0x2c0f0070520600601500100000f8f2016078038060300320000ca03c090038060300300040000160780380603003142000800002c0f0072ba0180c1aa00100007900b03c01c0301819200200000b03c01dc88060300300040000160780380603003000136800007c0581e00e0180c25d01900000581e00e060d500c0ec00200000b03c01c0301803a234004000016078c480703003017000800002cc501e00e0a40300c00100000581e45801c0301803a00200000b03c0900380601826400400000002c0f09200e018060007
  | 8, 0, 8 => 0x2c0f0070521400300c00100000001e00e0180c00c078001c0000b03c090030180181ac0040000160780380603003182000800002c0f00700ca900c00c00100000f80b03c01c030180180ba00000b03c01c030180181b8004000016078038130306a806000800002c0f00700c0600600080300007b80b03c01c0300c13200200000b03cf580382900c03000400000002c0f00705203017000700002c0f00700c0600632800100000000b03c00c03018028001c0001e00e018098180180b000400000002c0f00700c0744c8007
  | 8, 0, 9 => 0x2c0f00700c0303400011300000581e00e0180c01402a00200000b03c01c0301801800018c00001601c5980603003027800800002c0f00700c0600636a00100000594100e00c0301801800200000b03c01cfc00603003000400001607803806030031fd00080003dc0581e00c0600606b00100000598900e0180c00c09e00200000b03c4040381303003000400000002c0f0070300306b800700007c0581e00e0180c01400100000000b03c0180c01d0d6001c0000b00e0180c00c09e0004e400001607803806030030000228
  | 8, 0, 10 => 0x2c0f0078060180c00c00100000581e00e0a40300c0004da00000b03c01c030180d000002400000002c0f00700c06050000700002c8d01e00e0180609900100000581e73401c0301801800200000b03c01c030e70300300040000160780380305201806000800002c5781e00e0180c06800100000581e00e0180c00c17200200000b03d0080380603003000400000002c0382900c0302780070003ac0581e0060180c00c00100000581e39e01c1480601800200000b03c01c0301801800083c00028207803806030030160008
  | 8, 0, 11 => 0x2c0f00700c0f80601400100000581e00eddc0301801800200000b03c01c030180183f80040000162bc0f00700c44806000800002c0f0070520180606e00100000581e00e0188901803a00200000b03c01cae80601800044c00072802c0f00703003017000800002c0f00300c0600604f00100000581e2020180c00c00005a0000000160780380607c1a000380001607803806030031c480080000000f80b03c01c0300c132e0000581e00e0180c0680009ce00000b03c01e0200603003000400003e02c0f00700c0600608d8
  | 8, 0, 12 => 0x2c0f00300c0601f00c00100000581e00e018d500c13200200000b03c0180c1aa0185140040000160780381303003000004800002c0f18900e0180c1aa00100000581e00e018d500c2740020000e0016078038060300300040000162bc0f00702606006000800002c0f00700c0600618c00100011480b03c01c0301801800200000003e02c0f00603003035b8000160780180603003016000800002c0f0060300304c86b00100000581e00e01a0281801800200000b03c01c0301819e0300040000164680f006030030358008
  | 8, 0, 13 => 0x2c0f10100e0180609900100000581e00e0180c00c09a00200000001600c030180180000238000160780380603003018816800002c0f00300c0604800c00100006500b03c01c0c00c05c0020000d803e02c0f00700c030004000016078038180180741700080000000581e00e0189c00c000e0000000b15e00c03018018001c0000b03c01c03018018db400400000002c0f0070260f806000700002c0f02400e0180c01d00100000581e00e0198e81801800200000b03c01c030be0300300040000160780382900c030000318
  | 8, 0, 14 => 0x2c0f10100c0600606b00100000581e00e0197181801800200000b03c01cbf0060300300040000160780380607c03017000800002c8d00700c0600601400100000000b15e01c0325d018001c0000b5240780380607c03000400003e02c0f00700c4480c00c80003c80581e00e0181f00c001000005ada03c01c0301801800200000b03c0180c1aa0181ac00400001607803806030c8806000800007c05bf903c01c0301801900007b80b03c01c0301803a0020000000160780380601800044b80003c01c030180181a0160008
  | 8, 0, 15 => 0x2c0f00700c060063c000100000581e00e0a4030be01800200000b812078038060300300040000164640f00700c060060008000078038060300301633c00100000581e00e01a0401801800200029c0160780380603003000400019402c0380603003027800800002d7301e00e0180c00c00100000580700c0600601d09e00200000b03c01c034070300300040000165440380603003027800800002c0f00700c0600640600100000581e00e1cc0301301800200000b28201c030be03003000400003c01cae806030030160008
  | 8, 1, 0 => 0x581e00e03017106000e0000581e00e140030c101800200000003e02c0f00700c0600eb80000002c0f0c500c06006000700002c5781e00e0180609900100000581e00e0180c01d13200200000b03c01c030181de13c004000016078c480700c03000089800007c0581e04801c0301801900000591a03c01c0301803a00200000b03c248038060300300040000160793280300c06006000800002e0501e00e0180c00c00100000581e00e0180c00c00009600000b03c01c0300c00027044c0003a207c0581e00e0180c00c8
  | 8, 1, 1 => 0x6502400e0180c00c000e0005080b03c01c0301801800200000003c01c030180180b000380015402c2180700c0600600080000000581e00e04c0c014000e0000581e00e018db0180180020000eb016078038060301a000400003e3dc0581e00e0180c00c800002c0f00700c15c0c00c00100000581e00e0180609900001200000b03c01c148180180b8004000016078038060301a0e6800800002c0f05d0060180c00c0010000fa80b03c01c030180180020000000160780380636c03044b80001607803aa800c060340008
  | 8, 1, 2 => 0x2c8c81e00e0a40300c00100000581e00e0181e80c0280020000000160780395d030054003800016078038060306a80e80080003c80581e00e0180c01400100000581e00c0600606b00001200000b03c01c030180d013c004000016078038060309740a000800002c0f06f00e0180c00c00100000581e00e0180c00c61800200000b03c01c030180180000b40000000000580300c0600a000600002c0f00700d02c0c00c0010000058af03c0180c00c0d600200000b03c01c1497e00c0300040000160780384600c060060008
  | 8, 1, 3 => 0x2c0f00700c060060ac00100000000b03c00c0c00c05c001c0001f0164680f00700c060064000016078038060301a01600080000000581e00c0d00c00c000e0000581e00e0188901802a0020000eb016078038130300300040000000780380603033c16000700002c0f00700c0600a02e0010000058070520180c00c09e00200023603e02c0f00700c0600640000166280f00700c0609d80080000000581e00c0f80606b000e0000f80b03cc240380603003200000b3140780180603003000400000002c0f007042030000897
  | 8, 1, 4 => 0x78c480700c0600602c00100000581e00e0180c00c25000200000b03c01c0301801834c0040000160780382900c15c0600080002a80581e00e0180c00c00100000581e00e0180c03e0d000200000b03c01c03018028004004000016078038060300300040d8000078038060300301600013900000f80b03c01c0301801826600001e00e0180981801800018c00000002c0f00603003018000700007c0581e00e0191401801900000581e00f0300301801800200000b03c4040380603007400400001607803806030030380008
  | 8, 1, 5 => 0x2c0f0070300300a82e00100000581e00e0a40300c00005a00000b03c01c0301869c030004000016078038062240f80600080000000581e00e2580c00c000e0000000b03c01c03018054001c0000b03c01c030180185140040000000780382900c030160007000078038060300301627d00100000581e81c01c0301801800200000b03c01c030181201a000400003e02c0f00703003017000800002c0f0070260600604f00100000581e00e0180c00c5da00200000b03c00c280060300300040000160780382900c6d8060008
  | 8, 1, 6 => 0x2c0f1cf00e15c0c00c00100000000b03c01c0311211a001c0000b03c00c030180180009b400001607803806030031a9800800007c0581e00e0180c1aa01900000581e00e0180c00c6980020000000160780380602826400380000002c0f09200601806000700002d8401e00e0180c00c00100000580700c0600601400001200000b03c01c098180180b000400000002c0180603003027800700002c0f00700c0600a08d00100000581e39e00c0301801800200000b03d03c0380603003000400001607803806030030003058
  | 8, 1, 7 => 0x7c0581e20201c0301801900000581e00e0185281801800200000b03c01c03018018001b6400003e02c0380603003027800800002c5781e00e0180c01d0010000c180b03c01c0301801800200000b03c01c148060182b000400019402c0f00700c0300008980000000581e00e0180c0de000e000c180b03c01c6e01801800200000b03c01c0300c03a00044c000016078038066ac06006000800002c0f00700c0600606b00100007580b03c01c030180cc00200000b03c01c14806380030004000016078038130300f8060008
  | 8, 1, 8 => 0x2c0f0074160600602e00100000581e00e0180c00c4e80020004100160780380603003000400000002c0f00700c0f80e800700002c038060300300a84f00100000581e00e018060994b200200000b03c01c03098030030004000016079e380700c0600600080002a80581e00e0a40300c00100000000b03c0180c0140d6001c0000b03c10c038060300300040000160781200700c0f806000800002c0f00700c0600e80000900000581e00e0180c00c46a00200000b03c01c0981812003000400001607801806030030370008
  | 8, 1, 9 => 0x2c0f00700c0600600079d00000581e3da01c0301801800200000b03c814038060300300040000160780380603003000413800002c0f00300c0600600006300000581e00e174030180d000200000b03c01c0331403003000400082402c0f00700c0600600080000000f0070320180c00c000e0000581e00e018078180180020000f70160780380607c0300040001d602c0f00700c0304c800800002c0f00720a0180c00c00100000581e00e0180c00c5ba00200000b00e0180c1aa01857c00400001607803806030032088008
  | 8, 1, 10 => 0x2c0f00700c0606d80c00100000581e32001c0301801800200000b03c01e0a006030030004000016078038062240600a000800002c0f0070520180606b00100000000b03c01c39806018001c0001e00e14003056030030004000016078038066be0600600080003ac0581e00c0600606b00100000581e00e69c0301801800200000b03c01c030180181d80040000164640f00700c06038000800002c0f00700c0600613b00100000581e00e0180609909e0020000000160780380601829800380001607803b6b026060060008
  | 8, 1, 11 => 0x78038060300300e82c0010001bc00b03c01c0301801800200001f0160780380603003002400b03c01c0301801805400031900002c8d01e00e0181f00c00100000581e00e0a40300c00022600000b314078038060301a00040000160780380601826416000800002c0f00700c04c0c00c00100000581e00e0180c00c7ee00200001f0162bc0f00700c060064000016078038180180b883000800002c7601e00e0180c00c00100000581e5ec01c0300c0002260001830160780382900c03000400077802c0f00700c060060008
  | 8, 1, 12 => 0x2c0f0070a00180c06800100000581e3da01c1480601800200000b03c01c0c00c0280b8004000016078030180181ac16000800002c0f00300c2f80c00c00100000581e04801c0301802800200000001601c030181de13c00380001607a0a80700c0600600080003800581e0060180c00c00100000581e00e018e7018018002000000016078038180d00b800380000007c0581e00e0181f00c70003280f00700c0600602c00100000581e00e1740981801800200000b03c0180c00c0d613c0040000002ac0581e00e018060007
  | 8, 1, 13 => 0x580700c0603404f000e0000581e39e01c030180d00020000000161bc0380603003000380082c02c0f00700c06006000800002c5781e00e0180c02000100000581e00e0181f1aa01800200000b03c01c0301801889c00400000002c0f00300c03000089700002cc501e00e04c0c00c00100000594103c01c0301801800200000b03c01c210060300300040000160782e8060300300001680003dc0581e00e0180c01400100000581e00c0601f00c0d600200000b00e0180c00c09e88000400001607803a1f00c060060008
  | 8, 1, 14 => 0x2a80581e0ba0180c00c00100000f80b03c01c0300c0002260000eb016078038060300740040000160780385002606006000800002c038064000600604f00100000581e00ec040301801800200000b03c4040380607c0300040000160780385000c0600609c800002c038060300300a04f00100000000b03c01c030db000225c0000b03c01c030180d00009b4000016078038a900c0f806000800002c0f0070520180980c00100020b80b03c01c0301801800200000b03c01c018060301a000400001607803018120030358008
  | 8, 1, 15 => 0x2c0f0920060180c00c00100000581e00e87c1480601800200000001607803806030030113800016078030180181adf3000800002c0f00300c0600600004b00000581e00e0180601500022600000b03c01c030181de0300040000164680f00700c0600a000800002c8c81e0060180c00c00100000581e00e0180c06e0d0002000000016078038c300c0300038001e402c0f00703003017000800002c0f0066160600606b00100000f0070520180c00c05800200000b03c01c0c25d0180b80040000160788080700c3d4060008
  | 8, 2, 0 => 0x2c0f34100e0180c00c00100000581e00e0180c00c00016e00000b03c01c098180180009b40000160781200700c06000800800002ca081e00e0a40300c00100000581e00e0180c00c09600200000b3121bc03806030030004000016078038030260600600080003280581e00e0180c0de00100000581e00e4b80301801800200000001601c0981801813c0038000160780380603007427800800002c0f1cf00e04c0c00c00100000001f01607803806030051c0000b03c01c2e806018264004000016078038060300504c8008
  | 8, 2, 1 => 0x2c5781e00e0181f00c00100000581e00e0180c03e03a00200000b03c01c09aa40300300040000000780180603003016000700002c0f0070260600606e00100000581e0ba0180c00c0d60020000f201601c0301801813c0040000160780380603003034000800002c038060309740604f00100000581e00e0180c01d05800200000000002c0f0070420300030000160780180636c06006000800002c0f00300c15c0c00c00100000581e00e0180c0680000c600000b03c73c030570300300040000160780395d00c060370008
  | 8, 2, 2 => 0x2c0f0072ba0180c00c00100000000b03c01c0609905c001c0000b03c01c0301812007400400000002c0f08a00c0600600070000000581e00e018060001a2e0000581e00e0600608d05c0020000000160780380601834000380003e3ac0581e00e0180c00c800002c1200700c0600600000900000581e00e0181f00c00001200000b00e0180c00c05c13c0040000160780397f00c06006000800002c0f00300c0600600002d00000581e00e0180c1aa028002000000016078808060300300b38000166280f00700c0304c8008
  | 8, 2, 3 => 0x2c0f0070a00180609900100000f80b03c01c0301801813e00000b314078030180181ac00400035a02c0f00700c06006000800002c0f0060300303700002d00000581e00e0180c00c14c00200000b03c01c03018018cf00040000160788080700c0600a000800007c0f00700c0600602c00100000581e0060180c1c001800200000b03c01c0981801800018c0000160780380603003158000800002c0f00700c0600628600100000581e00c0600606b7b200200000b8300780380603003000400000002c2180700c060060007
  | 8, 2, 4 => 0x2c038060300304684f00100000581e00e0a40300c0d000200000b03c01c03018018d6400400083402c0f00700c06006000800002c0f00700c0600a14000100000581e0060180c0910180020000870160780380603003000400000002c0f0180180b835800700002c0f00700c2f80c06800100005500b03c00c0301801800200000b03c01c3980603003000400003c01c030180180541600080000000580700c03c0c00c000e0000581e6a801c030180180020004190160780380603003000400000002c0390500c060060007
  | 8, 2, 5 => 0x2c8d01e0d40180c00c00100000000b03c01c6e018018001c0000b03c01c0300c1320009b4000016078f980700c0600a000800007c0581e00e0180c03e01900000000b03c01c03068000225c0000b03c01c030180181900040000160782800603003035800800002c0f0070060180609900100000000b00e0180609909e001c0000b03c01c0301802800074c000016078e780700c0304c800800002c0f00700c1580c00c00100000581e00e01a0d81801800200001f016078038060300301640000003600f80b03c01c0300c7
  | 8, 2, 6 => 0x2c0f00700c0620e80c00100000000b00c0600606b09e001c00000016078038df0300300038000160780385d00c0600e800800002c0f00700c0303709900100000581e39e0180c00c0d600200000b37e07803806030030004000016078c480700c06037000800007c0581e00e0180c09001900000581e00e0180c00c02000200000b03c01c0300c02800044c000016078038292ba01806000800002ceb81e00e0180c00c00100000000b03c01c14890018001c0000b03d0700380603003000400000002c0f00700c060060007
  | 8, 2, 7 => 0x2c0f00300c0600600011300000000b03c01c0303e028001c0000b232078038060301a000400000002c0f0071c206006000700002c0f0060300303580026d0000c180b03c00c0301801800200000b03c01c0301802800002400001607803806030031af00080002a80581e00e0180c00c0b700000581e00e0a40300c14c00200000b03c01c890180180b80040000160780380603003033000800007803806030030160003f300000581e0060180c00c0d600200000b03c01c098be0300300040000162bc0f00700c0600a0008
  | 8, 2, 8 => 0x2cc501e00e0180c01d001000005a5203c01c0301801800200000b03c6240380603003000400003c01c0301801807400031800002c0380603003027aba00100000581e00e0180c00c00027200000b03c01c0300c13200018c000016078038180180b8003ee800002c0f0060300303706b001000005c1e03c01c030180180020000000160780381301800044b80001607803806030030c6800800002c0f00700c06006000493000005b5103c01c0c00c05c0020000000160780380603033c00380001607803806742060060008
  | 8, 2, 9 => 0x2c0f1f800c0600606b00100000581e00e0180c00c6880020000000160780381803a0b800380019402c0f00700c0600602280000000581e00e0a40300c000e0000581e00e0180c00c4fa00200000b03c01c618060300300040001e402c0f00700c03000089800002c038062240600604f00100000581e00e018db0180d000200000b03d07c03806030030004000016078f680300c06006000800002ca081e00e2f80c00c00100000581e00e0182b8180d000200000b03c01c5980603003000400001607812007030030170008
  | 8, 2, 10 => 0x2c0f0070a00180c01d00100000581e32000c0301801800200000b03c01c030180d00000b400001601c018060300300a000800002c0f0073680180c00c00100000f80b03c01c2e80603003200000b03c01c0300c05c00044c000000078038060301a01600070003ac0581e00e0181f00c00100007b80b03c01c0c00c05c002000338016078038060300300040000164640f0070260600600080000007581e00e04c0c00c000e0000581e00e0180c00c000aee00000001607803806030134003800016078030180181ac000318
  | 8, 2, 11 => 0x2c0f00702615c0c00c00100000581e00e0180c1c00d0002000000016078038210300300038000160781980700c06006000800002c1200700c0600604f00100000581e00e0181f00c09e0020000000164680380603005000380001607803806018264c60008000000059190060180c00c000e0000581e0060180981801800200000b03d080038060300300040000160796200700c060060008000078038060300300a02c0010000ea00b03c01c0301801800200000b03c01c0312a03003000400001607803806030030670008
  | 8, 2, 12 => 0x3280581e1140180c00c00100000581e00ee440301803a00200001f0166280f00700c0600640000160780380603007400136800002c0f0070300301712f00100007b80b00e0180c00c09e0020000000160788e8060300300038000169480f00705201806000800002c0f18900e0a40300c00100000581e00e0180c42101800200000b03c01c0180603007400400000002c0380603007427800700002c0f1cf00e0180c01d00100000581e00e04cdb01801800200000b03c01c030be0182640040000160780382900c0300009c8
  | 8, 2, 13 => 0x2c0f42400e0180c00c00100000581e00e0180c00c00108e000394016078038060300300040000160780381801826417000800002c0f00700c4480c1aa00100000581e00e0180c00c00034600000b03c01c098180180000b400001607803c2200c06006000800002d1d01e00e0180c00c00100000000b03c7b4031c0018001c0000b234078038180180b8004000016078038500300300009c800002c0f00700c0f80602c00100000000b03c01c20006018001c0000003c01c098180180b000380015402c0f00700c060340008
  | 8, 2, 14 => 0x7c0581e00e0180c3be01900000581e00e0180c00c2e200200001f0160780385000c060064000016078038130307000600080003c80f00700c0600602c00100000581e00c0600636d0d6002000000016078038290a003000380084a02c0f00700c060060008000078038060309740602c00100000581e00c15c0c00c00005a00000b28207801806030030004000016078038060300300037c800002c0f0030840180c00c00100000581e00e0180c01d0dc00200000b03c0185f0180181ac00400000007c0581e00e0600602e7
  | 8, 2, 15 => 0x2c0f0070306a80602e00100000000b03c01c73818018001c000d803e02c0f00700c0600640000003dc0f00700c0f806000700002c0f00700c1880c00c00100000581e00e0180c0680d600200000b23207803806018264004000016078038060300740003180002a80581e00e04c0c00c00100000591a00e0180c00c09e0020004260160780380603003000400001607803806018000188b480003ac0581e00e0180c01400100000f00700c0600602e0580020000000160780300c0d600044b800016078038060307bc060008
  | 8, 3, 0 => 0x2c0f00700c0603400011300000000b03c01c030c7018001c0000b03d0a00380603003000400019402c0f00700c06006000800007c0581e00e00c0301801900000581e00e0180c00c7c000200000b03c01dc400603003000400000002c0f00700c0f40a000700002c0f00700c0600601d00100000581e2a201c0301801800200000003e02c0380603003027b80001607803c2700c06006000800007c0581e39e01c0301801900000581e00e0180c01d17200200000b00e0180c00c13213c00400030602c0f00700c060340008
  | 8, 3, 1 => 0x79f580700c0600602c00100000f80b03c01c030180181ba0002070160780380603003000400000002c0f0070300307f000700002c0f00700c6d80609900100000581e00e0182b80c13200200000b03c01cf90060300300040000160789700300c06006000800002c8c81e00c0600606b00100000581e00e01892018018002000000016078038060301c0003800016078038060309d034000800002c0f10100e0600602e00100000f80b03c01c030180184da00000b03c01c0301802813c00400001607803806278030160008
  | 8, 3, 2 => 0x2c0f00700c0304c80002d00000581e00e1740303e01800200000b03c01c0301807c0500040000160780180603003034000800060c0581e00e04c0c00c00100000580700c0600604f3fe00200000b00e0180c1aa01813c004000016078038130300303580080000000f00700c0304c82c000e0000581e00e0180c04902800200000b1e607803806030030004000016078f680700c0603400080000000581e00e0180c128000e0000581e00e0188900c00022600001e00e0180c00c11a0b000400001607803806030050160008
  | 8, 3, 3 => 0x2780581e00e0180c01400100000000b03c01c030b6018001c0000003c0180c00c0d60b00038000160780380603003064800800002c0f0070520180601d00100000000b00e0180c014000011c0000b03c01c030181200500040000164040380603003027800800007c0581e00e0180c00c06300000581e00e04c4c01801800200000b03c01c030be03007400400000002c0f00700c30406000700002c0f00636c0600606b00100000581e00e04c0c00c00022600000b03c0182b8180181ac0040000160780386a00c060060008
  | 8, 3, 4 => 0x2c0f1ed00e04c0c00c0010000058af03c01c0c00c05c0020000000160780380603a00044b8000160780382900c060060008000078038060306a80603c00100000581e00c0600606b00005a0002aa0160780380603003000400000002c0f00700c03083000700002c0f0032ba0180c00c00100000581e00e0180c00c3ee00200000b03c0900380601800044c0000160797b00700c06006000800002c0f00700c04c0c06800100000581e00e49c030180180020000ca0160780382900c03000400001607803806030032148008
  | 8, 3, 5 => 0x581e00e0f80602e000e0000f80b03c01dbb80603003200042c01607803806030030004000016078038be0300300009c800002c0f0060307000606b00100021580b03c01c030180180020000f70160780380601800044c000016078038180180b800004800002c0f1e000e0180c00c00100000581e00e7c81480601800200000b03c01c031ce0301a00040000166280f00700c0f806000800002c0f15100c0600604f001000005c2a03c01c030180180020000aa01607803806018264004000016078038067fc0f8060008
  | 8, 3, 6 => 0x5501e0ba0180c00c000e0000581e00e1400303e01800200001e00e018890180180b00040000164640f00700c0600e80080000000581e00e0a45f00c000e0000594103c01c030180d000200000b03c91403806030030004000016078038060300540013680002a80581e00c0600606b00100011481f016078038060300320000000160780390b00c0300038000160780380616c0300009c800002c0f00700cffc1f00c001000005c2d03c01c030180180020000000160780387302603000380000002ca080717c060060007
  | 8, 3, 7 => 0x2c8d01e00e018060001130000c180b03c01c0300c13200200000b4a2078038060300300040000160780384000c0600600080000000581e00e0180c13b000e0000581e00e1740301802800200000b03c01c0300c1321ac00400001601c0301801813c0000480000000581e0060180c00c000e0000594203c01c0301801800200000b03c01c03018018080004000016079d300700c06006000800002c5780700c0600604f00100007580b03c01c0317c01800200001f0160780380617c0600640000160780380685c060060008
  | 8, 3, 8 => 0x7c0581e00e0180c00c00100000581e00e0180c00c79000200001e04801c030180180b00040000160780380607c03000136800002c0f00700c0600625400100000581e00e018db01803a00200000003e02c0f00700c03044b800016078038060ae0600e80080000000581e00e0180c0db000e0000582400e00c0301801800200000b03c01c0180607c030004000306078038060300300e80080000000583300e0180c00c000e0000000b00e0181f00c09e001c0000b03c73c0380607c03000400b03c090038060ae060060009
  | 8, 3, 9 => 0x2dd781e00e0180c00c00100000598a03c01c030180280020000f703c01c030180180b000400001607803806030030002d0800002c0f006030030358006d900000581e00e0180c01d00005a00000b03c01c030180180540040000160780380607c03037000800060c0581e00c0600606b001000005bad03c01c0301801800200000003c01c0301803a0b00038003140783680700c06006000800002ca081e00e04c0c00c00100000581e00e018060998220020001e201607803806030030004000016078038290a0060060008
  | 8, 3, 10 => 0x2c0f00700c061f380c00100000000b03c00c14806018001c0000b03c01c0303d030050004000016078038060307000e800800002c0f00700c6a80600011300006500b03c01c030c7018002000000016078038180280b8003800016078038570300300009c800007c0591903c01c0301801900000000b03c01c0301801816dc0000001650401806030030003800016078c480300c06006000800002c0f00700d0bc0c00c00100000581e3da01c0300c13200200000b03c0180c00c0d600044c000016078018060300300009c8
  | 8, 3, 11 => 0x7c0581e00e0182b8180190000fa81f0160780380603003200000b03c4040380601800044c00086002c0f00700c0600600080002a80581e00e0180c01d00100000581e00e0180980c132002000000016078038290ae03000380001607a0100700c0f806000800002c0f18900c0600606e00100000581e3da0180c00c0d600200000b03c01c280060300500040000160780380607c03000031800002c0f0070521000300c0010001ed00b03c01c0301801800200000003c01c0981801800018b80001607803806030031618008
  | 8, 3, 12 => 0x2c0f0078640180c00c00100000581e00e00c030180280020000eb016078038180180b800400000007c0f00700c0600602c700002c0f43100e0180c00c00100000000b00e0180c01409e001c0001e00e0180c00c1320b0004000016078e780700c0600a000800002c0f00700c0600639d00100000581e00e574030180d000200000b03c01c03018018000fcc0001e40780380603003000031800007c0581e00e0a40300c00100008d01e00e0180c00c05800200000b03c01c0320b03003000400003e02c0f00700c6d80c00c8
  | 8, 3, 13 => 0x2c0f00700c0600e86b00100000f80b03c01c0301838003200001e00e0180c00c058ef40040001e402c0f00700c06006031800002c0f0070300301704f00100000594103c01c0300c13200200000b4e20780380603003000400001601c0301801813c0025380000000581e00e0180c0ef000e0000581e00e04c0c00c0d000200000b03c01c030180280009b400003e02c0f00700c06006016800002c0f0060260600606b00100010080b03c01c0301801800200000b03c01c14806018054004000000078038060ac060060007
  | 8, 3, 14 => 0x7c5500b03c01c0301801900007580b00e0180c00c09e00200000b15e0780380601800044c0000160780395d02606006000800002c0f00700c0600e80011300000f00700c060d500c05800200000b03c01c0313e0300300040000160780380617c0f80600080000000581e00e0180c04b000e0000581e00e0180c00c0009d600000b03c01c0301801888000400000002c0f00714a06006000700002c0f1f400e0180c00c0010000c180b03c01c0301803a00200000b03c01c030b603003000400001607803806030050370008
  | 8, 3, 15 => 0x2c5781e3da01c0300c00100000581e3da01c0301803a00200000b03c00c03062030030004000016078038060300300a000800002de681e00e0180c00c00100000598a00e0180c00c00001200000b03c01c3981303003000400003c4040380603003016000800002c0f0070300f80602e00100000581e00e0180c0140000c600000b282078030180181ac00400000002c0f00700c06034000700002c0f43400e0180c00c00100000581e00e0180600000822600000b03c01c0c00c05c0b000400001607803c3300c060060008
  | 8, 4, 0 => 0x2c8c81e00e0181f00c00100000581e00e0180c06800027200001f0160780380603003035c0000160780380603066006000800002c038060300302782c00100000581e00e0180c00c49400200000b03c01c0301886c030004000016078038060300321a80080000000581e00e0189280c000e0006500b03c00c03018018002000000016078038180181d8003800016078018060300300e800800002c0f0070522f80c00c00100000581e00e0604800c05c0020000000165440301801813c00380001607803806400060060008
  | 8, 4, 1 => 0x16078038060ae060060000092000058af00e00c0301801800200028701601c0301801813c00400003e02c0f00700c06006089800007c0581e00e0180c00c46b000005a8c03c01c0301801800200000b03c01c0300c0d0264004000016078c480700c06034000800002ceb81e00e04c0c00c00100000581e00e0180981803a00200000b00e0180c03e01813c00400001607803818018b281700080000780389600c0600602c00100000f983016078038060300320000000160780381303003000380030602c0f00700c470060008
  | 8, 4, 2 => 0x2c0f00700c0600624c00100000f00700c0600602c0000120000000160782300603003000380001607803c3800c0600600080000000581e00e0180c064000e0000581e00e0180c00c86e00200000b524078038060300300040000160780380636c0f806000800002c0f00700c15c1f00c00100005781e00e0180c00c05800200000b00e00c0301801800002400001607803806030030003df80003c80581e00e0180c00c00100000581e00e0185f01802800200000b00e0180c09001813c00400000002c0f007052018340007
  | 8, 4, 3 => 0x2c0f00700c0f80600002d00000581e00e7f80301801800200000b03c624038130300300040000165040f00700c0600e800800002c0f0070ba0600602e00100000000b03c01c03014000225c0000b03c01c030180189400040000160796200700c0603400080000000f00700c0f80602c000e0000581e00e04c0c00c00027200000b03c01c030180180b800400003e02c0f1ed00e0180c00c800002c0f0072ba01806099001000005a9403c01c0301801800200000b03c0180c00c0d01ac0040000160780382900c0300a0008
  | 8, 4, 4 => 0x781200700c06006000063000005a3a03c01c030180d000200037803e02c0f00700c0600640000160783680700c0600600080000000581e00e1400c00c138e0000f80b03c01c0301303003200000b03c01c14857030030004000016078ae8060300303580080000000581e00e0a40980c000e0000581e00e0180c00c48200200000001607803806030198003800016078038063d806006000800002c0f00700c0600600100100000581e0060a4030180180020000000160780380611e030003800016078038060300321c8008
  | 8, 4, 5 => 0x581e00c06006145000e0007580b03c01c0300c00022600000b00e1740301801813c004000016078038c500c060060008000078808070320180c00c001000005bef03c01c0301801800200000b03c01c098180183380040001e402c0f0070520180600080000000f00700c0600e800062e0005500b03c01c0303e01800200000b314078038180180b80040000160780382900c9740600080000000581e00e0180613a000e0000581e45801c0301801800200000b23207803806030050004000016079f580700c060060008
  | 8, 4, 6 => 0x581e00c0600606b000e0000581e00e1400c00c05c00200001f0165040f00700c0600640000160780380636c0600a000800002c0f00700c060061ae00100000581e00e0180604f000226000000016078e78570300300038000160795780700c06006000800002c0f00700c15c0c01400100000581e00e0618680c05c00200000003c01c0313c0180b000380001607803806030030af800800002c0f00700c060061ab00100000581e00e0a40300c05c00200023e03c01c030180180b000400000002c0f00700c0304c8007
  | 8, 4, 7 => 0x2c0f0070a00180c07a0010000c180b03c01c0303e01800200000b03c01c0300c05800044c0000160780380603005000016800002c0f00700c0f80606b00100000581e00e0180609900027200001f0160780180603003000400019402c0f00700c06034000800002cdf81e00c0600606b00100000581e00e0180c01d0d000200000b03c01c031120301b8004000016628038060300302780080000000f00700c0600a02c000e0000581e00e0180c00c1ae00200000b8740780380603003000400000002c0380300c0600a0007
  | 8, 4, 8 => 0x2c0f00700c060060006ff00000581e00e0180c1c002800200000b03c01c030180180c0004000016078038180180b800136800002c0f0070520180608d00100000581e00e0180c00c57400200000b03c01cb80060ae03000400000002c0f00700c0300000870000000581e00e2a40300c000e0000581e0060180c00c02a00200000b03c01c018180180b80040000160780380606806006000800002c0380617c0600600000900000000b00e0600602e09e001c0000b03c73c038180180b8004000016078c480700c0304c8008
  | 8, 4, 9 => 0x2c0f00700c8b80c00c00100000581e00e04c0c00c03a00200000b03c01c0301801811c00400015402c0f00700c0600a000800002ca081e2fe0180c00c00100007581e00e0180c00c05800200000b03c01c0c00c0dc0b8004000016078c480603003035800800002c0f00700c4940c00c00100000581e00e0188901801800200000b38607803806030030004000016078030180181ac0009c800002c0385000c0600604f00100000581e00e5740301803a00200000b7f207803806030030004000016078030180181acc68008
  | 8, 4, 10 => 0x2cc501e00e0180c00c00900000581e00e0600602e0000c60001d10160780380603003000400003e02c0f00700c060060688000078038060300302782c00100000580700c0600604f0004da00000b03c2480380300c03000400001607803806030030003ee800002c0380300c0600604f00100000581e00e8bc0301801800200000b39e01c0301801813c00400000002c0f02900c03035800700002da881e00e0180c00c00100000581e3da01c0303e0180020000ca01607803813030030004000016078038060306a8061368
  | 8, 4, 11 => 0x2a80581e00e0189580c00100007b80b03c01c0301801800200000b03c01c030180281ac00400001607803806018264000d180010f00581e00e0180c00c00100000000b03c01c0301803a001c0000b00e0180c00c0dc13c00400000002c0f00700c030000b4700002c0f39a00e0600602e00100000f00700c0600602c7d400200000b03c01c0301307c0300040000170ec0f00700c06006000800002c0f0070520180c06800100000581e00e0180c01d0c800200000b03c0900380603003000400055402c0f00700c060340008
  | 8, 4, 12 => 0x2c0f00700c060060004f900000581e00e0a40981801800200000b03c01c0301803a00124c00003c01c0301812003016000800002c038060300302780006300000581e00e0600602e1fc00200000b3c80780380603003000400001601c03018018fe827800800002c0f0070ba0180600011300000581e00e0180c01400022600000b03c01c14806224030004000016078038060300303d0008000078038060300f80602c0010000f300b03c01c030180180020001830160780380603005000400003e02c0f0072ba0180c00c8
  | 8, 4, 13 => 0x2c0f02400e0a40300c00100000581e00e0180c00c25e00200000b03c01c0300c03a26400400001607803806030b0806000800002c0f1ed00e0180c01400100000581e31201c0301803a00200000b03c01c5f0180180b8004000016078038060306a80013680008d80581e00e0180c00c00100000581e87a01c0301801800200000b314078038062700300040000160798480700c0600600080000000581e0060180c068000e0000581e00e0180c01d00027200000b2820780380607c03000400001607803806184060060008
  | 8, 4, 14 => 0x2c0f00712c0600602c00100000000b03c01c0602e000225c000f70160780382900c03000400003c01c03018018d7416000800002c0f00700c0301710600100000f80b03c01c030180d000200000003e02c0f00700c06006380000002c0f00700c47006000700002c0f00700c0600a11700100000000b03c01c03018192001c000000160780382900c0740038000160780380645006006000800002cc501e00e0180600011300000581e0060180c00c02800200000b2340780380603003000400019402c0f00700c0304c8008
  | 8, 4, 15 => 0x2d8801e00e0180c00c00100000581e00f0f80301801800200000b00e0185f01801813c00400001607803806030031de800800002c0f0070a00180600011300000581e00e0180c01d19c002000000016078018130300300038000164040390500c0600600080000000581e00e4a80c00c000e0006500b03c0180c00c0d600200000b03c01c0301802a1a0004000016078038060260600a000800002c0f0060300300e86b00100007b80b03c01c0301809a00200001e00e0189e0180180b000400001607803806030030b20008
  | 8, 5, 0 => 0x2c0f0070420180600011300007900b03c00c0301801800200000b03c01cae8060300540040000160780380603028006000800002c0f00700c4940601500100000591903c01c0c00c05c00200000b03c00c030184ba030004000016078038060301a161800800007c0581e00e0180c00c1390000b480b03c01c0301801800200000b03c01c0301835403000400000002c03806030030af80070000780385d00c0600602c00100005500b03c01c9f01801800200000b03c01c030180180c40240000160790180700c060060008
  | 8, 5, 1 => 0x2c0f0070260600601500100000581e20201c0301801800200000b03c01c0300c0002249b400000002c0f00700c0601000070003c80583300e0180c00c00100000000b03c5fc03018018001c0000b03c01c0303e0181a00040000160780380603003000008800002c0f0071520180c00c00100000591a03c01c1480601800200000b03c01c0180601800044c0000166280f0c500c06006000800007c0581e31201c0301801900000000b00e0180604f000225c0000b03c73c0380601800044c00003e02c0f007026060060008
  | 8, 5, 2 => 0x2c0f006030030359f700100000581e00e5740303e01800200000b03c01c0300c0dc00044c000016078039b60300301700080006280f00700c0600602c00100010b80b03c01c0301801800200000b03c01c2b8180180b800400000060c0f00700c0600e800700002c0f00700c0603439d0010000000f203c01c030180180c5c0000003e02c0f0070520180638000160780382900c0304c800800002c0f00700c0600626d00100000f00700c0600602c72000200000b03c00c030180180b80040000165040f00700c0600a0008
  | 8, 5, 3 => 0x2c0f00300c0600608d00100000581e00e0180600006222600001e00e140030180180b00040000160780382900c6a806000800002c0f00603003035b0a00100000581e3e601c0301801800200043f016078038060300300040000160780389600c06006000800002c0f0070300301730c00100000581e00e0600602e00005a00000b03c01c0301801800074c000016078148060300303580080000000f0070300301702c000e0000581e20201c7081801800200000b23201c0301801813c00400001607803806030030a00008
  | 8, 5, 4 => 0x2c0f00700c0600614700100000000700c0600604f058001c0001e39e01c030180180b00040000160780380603003000004800002c0f00700c0600603c00100000581e20201c1480601800200000b15e078038060300300040000160780380603005025800800002c0f00700c6080c00c00100000581e00e0a40300c00002200000b00e018db01801813c00400001601c0305703003027800800002c0f0070307000602e00100007b80b03c01c738180180020000000160780180601826400380019402c0f00700c0600e8008
  | 8, 5, 5 => 0x581e00e0187a80c000e0000f00700c0600602c0004da00000b03c01c030180281a00040000160788080700c0600601680000000581e00e0181f00c000e0000f80b03c01c0300c13200200000b00e0180c00c09e0000b400042e02c0f00705201806000800002c0f00700c0600600088300000581e0a00181a01801800200000b03c01c0301801800139c00000002cc500700c0600600470000000581e3120180c06e000e0000f0070060180c00c0580020000aa016078038180180b800400001607a2000700c060060008
  | 8, 5, 6 => 0x2c0f00300c06006030001002c0f00700c15c0c00c0000c640000b03c01c0c00c05cd4c00400000002c0f00702606034000700002c0f00700c2f80600011300000581e00e5740301802800200000b03c01c0301801800221400003e02c0f00603003035800800002c0f0074420180c00c00100000000b03c0180c00c31a001c0001e00e0180c00c0dc0b000400001601c0301838003027800800002c0f00700c0300a89900100000581e00e2280301801800200000b03c62403806030054004000016078038060300309b8008
  | 8, 5, 7 => 0x2c0f18900e0181f00c001000005a3e03c01c0301801800200001e00e0180c00c05800018c0000162bc0f00705201806000800002c0f007026060060140010000c180b03c01c0c00c05c00200000b03c01c148060300740040000168ec0f00700c06006000800002c0f00700c0f80600013900000581e00c060060150d600200000b03c01c0c00c05c1ac0040000160780380603003000054800007c6500b03c01c0301801900007900b03c01c5281801800200001f016078038060300300ec00015402c03806030030278008
  | 8, 5, 8 => 0x2c0f00700c0605000002d00000581e59201c030180180020003da016078030180181ac00400001607a2200700c06006000800002c0f44300e0180c00c00100000000b0060180c00c028001c0000b03c0180c3e70181ac00400000002c0f00700c4f0060007000b040581e00e0180c00c00100007900b03c01c030180d00020000ca0160780392a0300300040000160780382d00c06006000800002c0f0070300301700011300000581e00e0a40300c00001200000b03c01c030184ba1a000400001607801806224060060008
  | 8, 5, 9 => 0x2c5781e23a0180c00c00100000580700c0600604f000226000000016078018060300740038000160780380603005008000800002c8c81e00e0180600011300000f00700c0606780c05800200000b03c01c14a2100c03000400030602c0380603003027800800002c0f0240060180c00c00100000000b03c01c03018028001c0000b03c7b4038180180b800400001601c030180181ac278008000eec0581e00e0180c00c00100000001e0da01c03018018001c0000b03c01cae818018054004000016078038060301a0170008
  | 8, 5, 10 => 0x2c0f0075500180c00c00100000581e00e0182b80c0002260000000160780397000c0300038000160780380603023434000800002c0f0070260600602e00100016c00b03c01c0301801800200000b03c01c0344603003000400003c01c030be03003016000800007c0581e00e0a40301801900000000b03c01c03018330001c0000b03d114038060300300040001ee02c0f00300c06006000800002c0f00700c060060004a7000005a5103c01c0301803a0020000f20160780381303003000400001607803813030974060008
  | 8, 5, 11 => 0x2c0f00700c0600e81500100000581e00e0180c0683560020000f2016078230060300300040001d602c0f00700c06006000800002c0f00700c0600a00013900000581e20201c0301825000200000b03d124038060300300040000167b40380603003027800800002c0f00700c0600602a00100000581e00f1200301801800200000b2820780380603011c0040000160780380603003000447800002c0f00700c6d80600011300000000b03c01c03068132001c0001f01607803806030074004000016078038060300312c8008
  | 8, 5, 12 => 0x581e00c0603406b000e0000591a03c00c0301801800200000b03c01c030183300004e400000002c0f0070520180a0007000ba00581e00e0180c00c00100000f0070ba0180c00c0000c600000b03c01c030180d06b800400000002c0f00700c0f406000700002c0f00700c4480608d00100000581e00e0180600002c22600044a01607803806030030004000016078038060180504c80080002840581e00e0180600011300000000b03c01c0312b018001c0000003c01c0300c05800044b800016078c480700c0600a0008
  | 8, 5, 13 => 0x2c0f00700c060063ea00100000581e00c060060140d600200000b23201c018060300300040000160780381303003046800800002c0f00700c0600e9eb00100000001f01607801806030031c0581e00e00c030130300300048000165040f00703003017000800002c0f00300c06006099001000005c4b03c01c03018018002000000016078a880603003000380001601c0301303003027800800002c0f00700c0304cc3500100000581e00e0180c00c09e0020000f20160780380611e030004000016078038060300306f0008
  | 8, 5, 14 => 0x3c80581e00e0180609900100000581e3da01c031c001800200000b03cabc038130300300040000160780391d00c0600600080002a80581e00e0180600011300000581e00e0180c00c0920020000000160780382100c03000380019402c1200700c0600600080003280581e00e0181f00c00100000581e00e0180c00c05800200000b03c01c0303e0180740040000003600581e00e01806000700002c0f0070300300a80013900008c81e00e0180c00c0580020000000160780380603000400380000002c0f0070260304c8007
  | 8, 5, 15 => 0x2780581e00e0180c00c00100000581e00e0180609905c00200000b03c01c0301819e0b000400000002c0f06a00c0600600070000780380636c0600602c00100000594100e0180c00c09e00200000b03c01c0981801835c0040000169700f00700c060060008000078038060ae0600602c00100000f80b03c01c0301801805600000b03c00c0301835403000400001607803806224060340008000a1c0581e00e0180c00c00100000000b03c04c0c00c0d6001c00000016078038290180540038001d602c0f007052018060008
  | 8, 6, 0 => 0x2c0f007026060060006ff00000000b03c01c0301835c001c0000b03c01c0330b03003000400000002c0f00727c06006000700002c0f00700c060062ca00100000581e00e0180606b00022600001e00e0180c00c0580000b40000160788080300c0600600080000000581e00e018be00c000e0007900b03c0180c00c0d600200000b03c01c0301869e03000400000002c0f00700c060d5800700002c0f00700c0304cc3900100000581e00c0612e80c0d600200000b03c01c1480601813c00400089802c0f00700c060060008
  | 8, 6, 1 => 0x30602c0f00700c030000898
  | 9, 0, 0 => 0x78038060300301600070160780380636c060060008016078038060ae0600600080164640f00700c06006000800002c0f00700c0300008970160780380617c0600600080160780380603003000031801607803806030030370008016078038060300300013680160780380300c06006000800002c03806030030278007016078e780700c0600600080160780385000c06006000800002c0f0070300301700070166280f00700c0600600080160780385d00c060060008
  | 9, 0, 1 => 0x16078038060300300e800800002c0f007052018060007016078c480700c060060008016078038060300300009c800002c0f00700c0600600070160780395d00c060060008016078038060300303400080165040f00700c06006000801607803806026060060008016078f680700c0600600080160780380603003000089830602c0f00700c0600600080160780380603003035800815402c0f00700c0600600080160780380603070006000801607803806030030000168
  | 9, 0, 2 => 0x160781200700c0600600080160780380622406006000800002c0f00603003035800700002c0f00700c0304c800701607803806030030468008016078038060300301700081e402c0f00700c0600600080160780380603097406000800002c0f007026060060007016078038060300300a000800002c0f00700c060340007016078038060300300a800803e02c0f00700c06006000800002c0f00300c0600600070160780382900c06006000819402c0f00700c060060008
  | 9, 0, 3 => 0x1607803806030240060008016078038060300f806000801607803806030030160008016078038060300302780081d602c0f00700c06006000800002c0f00700c0600a000700002c0f00700c0f8060007016078038060300300000480162bc0f00700c0600600080160788080700c060060008016078038060306a806000800007c0581e00e0180c00c7016078038060300304c80080164680f00700c0600600081ee02c0f00700c06006000800002c0f00700c0600e8007
  | 10, 0, 0 => 0x2c0f00700c060060007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 48
  | 5 => 70
  | 6 => 81
  | 7 => 92
  | 8 => 103
  | 9 => 92
  | 10 => 81
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 11 0) :: stateWires n (ids >>> 11)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00003fff03ff007f81ff8000ff01fe079e07e3f3cfc00000000000000db6a000001e003fff80000000000000000000000000003ff000001ff8000000000001e07e3f3c0000000000000000db6a000001ffffffffffff80000000000
  | 0, 1 => 0xf001fffc00003c0fc0001f8071c0000000001b6d76aa000000000000000f03f1f9e0001c733336665506db5daab6afffe000000003fffffffe000000000000001e0000000fc0000666600000003600006c00003ffc7ff9f80000000000
  | 0, 2 => 0x199980000036da8001b507e00001fff80000000000000006600cc02800361b146c000033330000006db500036a0000000000003c0fc7e780000000000000001b6d4000000000000000000ffbfffff800000330000000001b0000360
  | 0, 3 => 0x3fffffffffff800fffe00001ffffc000ffc38e0000000000db6bb55001fffc00000000000000000000001e1e3c3ccc36da8000000000ff01fe07800000000003fff800000000ffc01fe00000003c3c78799e71c6e3cf8c
  | 0, 4 => 0x1f9fbc3ccc36da8001b57fff000000001ff80000000000000000000000000000001e000000000007ffff0000000001ffe3fc0f3c0fc7e79f87ffffffe00000000000000000007ff8fff3ff03f1f9e7e000033336061106db5c28b6a
  | 0, 5 => 0x1f9fbc3ccc36da8001b57fff00fe01f861f81c0c303fc007fffff03cf03f1f9e7e00003ffffffff800000003ff000199f803c0c3edb8187b7071c0001999001b6d76aada80007ff8fff3ffe3fdfffff9fffc00000000781f8000000
  | 0, 6 => 0x33efbf1e6000000fff000001e07e0000fc3c007ffffff3f000000000001f800007ffe078000fc03f0f001fffc00003ffff8000000000ff01fe079e07e3f3cfc3fff80000000000000000001ffffffffffff801fffffc00
  | 0, 7 => 0xe3800000000000d86c500000000000000019c71b8f30000007e7ef0f33cfbefc79fddfffc0000000006db5daa800fffe001c003003f0381860780000000000001b6d4000003fff800000000f0001f800000003fff7ff9fffdfffffffe
  | 0, 8 => 0x1999b300a036daec51b507e00001fff81ff803fc0003fff81810f0ccf2495fff92a0003ffc7ff9ff81f8fcf3f0f000000000003ffff8001ff8000000000001ff8000000000007ff8fff3ff03fdffffe00000000000007f1fefffc00
  | 0, 9 => 0xffe0003ffffc00007ffe007800fffe00001e07e000000038e6060c0c220db6bb556100003fcc7ff9ff91fafffff4fffe6667fffffc9257ffe4a8000fcfde1e661b7df8f3dabffffffffffff0db6a0006d40003f3f7879980000000000
  | 0, 10 => 0x3fc003c0007e01f87fff000000001e07e3f3c00038e0000000000db6bb55001e003fffff81e000000000000001fffbffcfc36da8001b50000fcfde1e679f7df8f3fb80000000000000d8000006d5fffffffffffff81f8fcf3f0
  | 0, 11 => 0xfffe00000000036da8000007800fffe00001e0000000fc03f0000000000ffc01fe00000003fc07ff9e781f8fcf3f0fffe0003fff0000000000000000fcfde1e661b6d70a2da80007ffefff3ff03f1f9e7e00003ffc7ff9ff81f80003f0
  | 0, 12 => 0x1f9f80000036da8001b5071ccc01980501b6d76aad80000000000000ffc00000001e38ffffffffff924a2557ff0001e1e3c3ccfc0fc7e78000000000000001e0000000fc038e000000000fdbfbfdf000000333066615001b0d8a360
  | 0, 13 => 0x1999800003ffda8001ff87000001999001b003680dabfff800000000ffffe0000000003c3c7879980000000000f03ffffc000fc00ff807e000700000199901ff803680ffc0007e7efcf3b0db6bb146d5e38cccc999aaf924a255495
  | 0, 14 => 0x19983330abc0fc7e79b00000ff01fe078006c3628d800006666000000db6a0000000000000000007fe000003ff0001e1e3c3ccff8ff7fffc607e00001fff81e0003f0000038e6660ccc2a0db6bb556c01c033336664006db5da036a
  | 0, 15 => 0xe39fffbffefc36daed55b50000cccd98050006c3628d803ff8000fffff0fc0ffff81e1c7330066014001b0d8a3600001999b0308836da8001b5071ccccd99954006c3628d800006666000000db6a0006d400033336661506db5d8a36a
  | 1, 0 => 0x1ffffffffffffffffffff800fffe00000006c0000d800007f80ff03c003600006c1fffc003800607ffffffffff0e3981830308836daed54007fffffffffffe1f81c0c3ffc38e7878f0f330db6bb55001e000000000007fffffcf000
  | 1, 1 => 0x1e1e3c3ccf38e371e600071c0000000019f7dfefb0000006060c0c220c309851611e07c3c3f878667039e3338c00000003c3c03ff000001ff87e0000000001ff803fc0ffc0007878f0f33000000000001f833337ffe006db500036a
  | 1, 2 => 0x1e1e3c3ccfff000001ff8000fffffffffe07e3f3cffc0007e78fcf3bf03f1f9e6c1fffc3c387866000391c30000039999b300a800daec55b00000f0f1e1e67fff1b8f3ffc000000000000ce0000007180003c0078018601c0e0c380
  | 1, 3 => 0x3c0fc7e79f87fffcccc00001ffffffffda8000000000000ce38c0000000003fc07f81e000000000000001999b332a836da8001b50000ffffffffe00003fffffffff87870f0cc31c723860e600000000000078000fc0000
  | 1, 4 => 0xfc1fe0003ff03ffc01f807ffff000e001800380400000c0007f80ff03cf03f1f9e0001c033330000006db5da036a000199980000036daec51b50000c0c0000001b6d4000c23ffff878f0f33ffffffff8001ff33337fff506db5daab6a
  | 1, 5 => 0xf001ffffc3ccffffff1e7ff8000000000001ffed4000ffc38e000000000ffbfffff800000333066615061b4daab68fffe1e1c3c333ffffffffffffff0001fff81ffffffffffc0007f80ff03cfe3fdffffe000000000000006db5c28800
  | 1, 6 => 0x1fffc0000036da8001ff8000fff1ffe7f9c71b8f3e300007fe6ff03cf03f1f9e7e0000000000000000000000000ffffe03fffffc0fc7ffff80000cc0000001e07e3f3cd800007ff8fff3ff03f1f9e7f81f83fff8001fffe00ff0000
  | 1, 7 => 0x3ffc03c0007e01f80000ff0000001e07e0000fc00007ff8fff3ff03f1f9e0000003ffc7ff9ff8000fc03f0f1c7e7e7cfddfc92512aa4a8000cc01980501b6d7628d803800000000000d801b400000000000000007fe00e303ff
  | 1, 8 => 0x1e1e00000338e371e7c67fff03021e1986082070c0443f00000fffc0ffc000007fe1f800007ffe006c00da00000001ffe3c3ccff8ff71e7fe7ffffffffffffe07e3f3c0000007878f0f33c0381c187001f83ffc7ffffffff8fff3ff
  | 1, 9 => 0xe39ffffffffc36daed55ff8000000000000006c362800007e66663336af276a4b512a000000000000781f80000000e01999b3320036006d01b57ffffffe00001ffffffffffc38e6666cccaa0db6bb5500000033330000067df7e3cf6a
  | 1, 10 => 0xffffffffffffc3f038187fff8e3cc33986d204ecb669d940007e7efcf3bcfbeff7dfdc0003f3f78799e71c6e3cf8c00000000000003f038186078000000000001fffe3f3cffffff87870f0cc00000000001ffffffffffff98e391c33ff
  | 1, 11 => 0x1fe03fc0f3c0fc0001f8071ccccc000001b6d76aada80007fffffffff03f1f9e7e0000330066014781f8fcf3600e39f9fbf3eec36daed55b50000fcfde1e67fffdf8f3ffff819999ccc950d895b4aed40003c3c78799fffffffffff
  | 1, 12 => 0x1e003c00c3c0fc7e79c00000000000001e0000000003fffff80ff03c0fc0e061fe1e003fff8000000000fffc00f001fffc0000036da8000007fff0f0e1e1981f81c0c3ffc0007f80ff03cf0001f807e1fffc000000007ffffffffff
  | 1, 13 => 0xfff999bffffc36daffffb50000cccc000001b6d76aada838e6666cccaa00361b14001e003ffff8799fffff0003fffffffe03fc0f3fffffffff80000000000001ff803fc0ffc000666600000000000000001c733306661506db5daab68
  | 1, 14 => 0xffffe1e3c3ccfffffffffc60000cccd980001b6d7600da80007878f0f33ce001c607181c733336665500000d80360f000000000003fffff1e6007ffffffffffffffffffff003fff8000000000fc0e061801fffccccffffff924afffc95
  | 1, 15 => 0xfc00003fff0036000001b57fff0000000001f81c0c3000000000000000fff8dc798001c000006664006db5da036a0001ff980000036da8001b5781ffffe0007fff803fc0ffc0007878f0f330038dc79800000003f807e1f81f8fcf00f
  | 2, 0 => 0xff9999bfffa80000000000000000f001e061c0180c3033c007fff00000ffc000007ffe003fff800007fe00000000000000000000000000000000000c0c1818441b6d70a2c23ffffffffffffffc01fe07fffffffffffffff924affffff
  | 2, 1 => 0x36daec50007fffffffffffe03804000ffc0007ffffffffffffffff801e07c03fff801f8007fc0ff0fffffe1ffc3f3c7fcfe79f98000f0f1e1e679f7df8f3e300007ff800000f03f1f9e7e00003330666157f1feffff68
  | 2, 2 => 0x181800000030c20001840000000181801ff803080fffffffff8fff3ffffffffffe01c70ccc999aa86db5daa895ffff9f9c3c330f7de8e19bd871cfcfdf9f779f7dfefbfb83800000ccc80ffc000007fe0000000000007fe000003ff
  | 2, 3 => 0xe3800000000036daed5400071ccccd99954006c0000d800000000f0f00ffc01c607fe000303060611671c6e3cf08000181800000338e371e7847f1cffff99955fffff6aafffff07ffffffc0ffffffe07ffe38c0c0818227924a255495
  | 2, 4 => 0x1ff9bfc0f3f6fefe79fd0000fffffffffe07e3f3cffc0007e78fcf3bce3edf7dfd9fffffffffffff81f80003f0000199980000036dae145b50000000198001ff803600ffc3ffffff0000000001fffffffffc0000000006c00da0000
  | 2, 5 => 0xf00001fc000003f03800007fffffffffffffff800000ffc3fff8780f0ccce38c3867180000000787800000000000000000003c3c0338e371e7c60000ff0000001e07e3f3cfc03fe0000fffc00db6bb550001c733336665506c00da036a
  | 2, 6 => 0xffffffffffffc00d86c51b0071ccccd99954000000000000007f80ff03cf03f1f9e7e01c033336665406db5daa36a000000000000338e371e7c600003031e1e678410b8f32100007fe6000000db6a0006d40003ffffffff801ff00ffff
  | 2, 7 => 0xf000000000003fffffffe0000000001fe001e07e3f3cfc00006666000000d8000006d40003ffffffffe71c6e3cfff0e39999b332a836da8001b50000f0f1e1e66186130a2c23fff80000000000361b140000003c3c78799e71c600038c
  | 2, 8 => 0xf1fffffcccdffc9ff92fe4af8000001fffffffffc0000003f00000fffc00d801b406d41c73333666557924a2554950e01999b3328836daed45b57800000000001ffffff3c003c007fffff03cffffff9e7fe00000000000006c0000036a
  | 2, 9 => 0xf1fffffcccdfc00ff92fe000000cccd818001b6d7080da8000000000000ffc01f807fe0003c3c78799fffc6e3cf8c0001f9e3c3ccf38fb71e7f60000ffcdfe0781b6d4000dabfff800000000ffffffff8001ffffc0007e1f81f8030ff0
  | 2, 10 => 0x1ffe3ffcffc8fd7efbfa0000cccc00001ff800000ffc0007878f0f3300000000001e38f333666557924a25576afe386667332abc9256d544affff33327e7bbe4928f5d2543ff8000fffffffc01fffffe0003c3c78799e71c6e3cf8c
  | 2, 11 => 0xf001fffc0000036da8001b500000000000019c0038c000038e7fe6ffcbefdbfbfdf7f40003f3c7e79d801b0d8a3600001fffc000ffffffffffff8000f0f00000000000000003c0fffff0003f003fe01fffe0003ffc78799f81f8fcf3f0
  | 2, 12 => 0x1999b300a036da8001b5071c33cc6792dfb1349962680007878f0f3331c723860e7e07fffffffff801ff00ffff0fc00003fff03ff000000007800ffffffe7fffffff3cfffffff807f00f0c1f83c18707e07ffff8001f87fff03fc0f
  | 2, 13 => 0x3fffffffffffffff87000001999001b003680da83f00000fffc0003fe01f80000000000000006db500036a0001fe03fc0f3c0000001f87800000000001ffffc0000003ff8000fffffffffffffffffffc03f807e1f81f8fcf3f0
  | 2, 14 => 0x3ffe371e7ff8000fff1ffe7e006c3628d800007878fff33f03f1f9e7e1e38f0f0e1e331e38cc69b190001ffffffffc36da8001ff87ff0001ffffe00003fffffc3fffffffffff00001fffffe0003c3c7ff99ff1c6ffcffc
  | 2, 15 => 0x3fc003ff007e01ff8000fff000001fc7f8000ff3fff87870f0ccffc723867fe0003c0078018671c6e3cf8000001e1c3c33338e371e6398000cccd800401b6d7020da838e0000000000db6a0000001c033336664006db500036a
  | 3, 0 => 0xe39981b302a006d8ec51b10000ff01fe0781f81c0c303c38e0000000000d801b400000003c3c7879986184000308ffff999b332abffffffffb57ffffffffffffe0003f00fc3c71999933355ffc9e4eb93fff83ffffffe0001ffff0000
  | 3, 1 => 0xfffe000000003c9257ffe000000f0f1e1e679c000000e33c007fff00000003fe000001fffc0000000018e391c30000001f9f80000036da8001b57ffffffffffffffffc000ffc3fe6666fffeafff6bff57fe1f80000000007fe00ff0000
  | 3, 2 => 0xfffe6667ffffc00257ffe007800fffe00001fc7f8000ff3fff800000000000000007fe1c00000000007fe00da03ff0001999b330a836daed55b50000fff1ffe7fffffbfffffc000000000000f0001f800000003fc07f81e7fff8fcf3ff
  | 3, 3 => 0x338e371e60078e33332666aa1b6d76aada80000000ff000f0001f807e1e00003fff81e07e07fcf00ff1fe6664ccdffc92512fe4affff333267fafe49289d72543f00000fffc0f00000007e01c73ff37fe5f06db5daab6a
  | 3, 4 => 0xfffffe03fc0f3c0fc7e79f80000cc00000001b6d4000d800007ff8fff3ff03fdf9ffe01c73fff7ffdffedfdfefbfa0001ffe3ffcffc0fc7ffff8781f0001fff80007fc03fffc0007878f0f33cfb8dc79fdc007c0000001fffe0000ffff
  | 3, 5 => 0x1fffbc3ccffefff1e7ff78e3000000001e4928955003c0fffff0003fffffffffffe1f800007ffe000000d80360f000666400003c92500004affffffffffffe1b6d76aada80007ffffffff0fc0e061ffe00000007ff80781f8fcf3f0
  | 3, 6 => 0x3ffc03ff007e01fffffffffffffff9c71b8f3e300007878f0f33fe38dc79ff81c70000000007edfdfef8000001ffe3ffcfff8ff0001fe0000f0f1e1e67e07e3f3ce03fff807f00fc30fc0e06181e1ffc0007fffffffff0003ff
  | 3, 7 => 0xf03ffffc000ffffff807ffff800fffe00001ffffc955ffc38e6666c0c220db6bb556d5e003fff800007ffff0003fff1c66667fffffc92512aa4a87ff0000000001b6d7fff0003800000000000db6bb40000038f333199aa86db525576a
  | 3, 8 => 0xe39999b332a836dae145b57fff00fe01f87ff93c9d727c000000000000c0381c18001fffc0c38186218e09041013f001ffffc3c03fffff181ffffff00fe01f861b0140820280007ff8ff03cfe3fdfffff800000007878067000e3038c
  | 3, 9 => 0xfc1fe03ffff3fffc7ff9fff8e3f3f3e7eeffcf3b9f7e74000181830311c2084428909fffc3c38786600c311820620e39999b332a830da6d55b47fff00ffffffe1f81c0c303fc007fff00000f24940007fe1ff3333667f507fb5dbab6f
  | 3, 10 => 0xf001fffc00003fffffe79ff8000ff01fe001e07e3f3cfc03fe7fe6ffffe0db6bb556d5ffff333666557fffffffc000001ffe3c3ccf38e371e7c6071cccff99fd61b6d76aadbfc007fff00000ffffffffffffffc000000007fffffffc00
  | 3, 11 => 0x1e3c3c0f38037187c60000ffffe1e679c71b8f3ffc3f0000000000ffc000007fe0003c3c78799e71c6e3cfff0001ffe3c3ccc00000000000000f0f1e1e67ffffffffe3038e6666fffea0db6bb557fffffc3c38000018e391c3073
  | 3, 12 => 0x1f9fbf3eef38e371e7f77fff00fe01f87ffffffffffc0007ff8fff3fce3edf7dfd9ff80000000007ffffff00000001e1e3ffccfffe37fe7ffffff0001fe001fffffffffc00007ff8fcf3bfe3fdf7dff9fffc0007ffe07fe00ff03ff
  | 3, 13 => 0xfffe00000000338e371e6007fffffffffffe000000000003f07878ffff3fff8dff9ffe1c73c3c78799e7df7fbef8c000000000000030c2614400071ccc00000001b6d76aad8038e006600c820db6bb55015fffc3ff87fe787e07030c7f
  | 3, 14 => 0x1fe00000f000fc007800781ffffe0007e006d402a003fff800000000ffffffffffe1ff33337fff57fe00ff03ff0fc1999bfff03ffdaff81ffffffffffffffffc7fbfffff038e6666ccc800db6bb556d40003fc07f81e781f8d8a3f0
  | 3, 15 => 0x3c3ccc000071e60007e0ff01ffff9e07e3f3cfc3c0fffff0003f003fffff801fffc03f807e187e07030c000e39ff9b332a836daed55b507fccccdfffd41b6d7feada80007ffffffff00000000001e07ffffff81ff81fffcfff0
  | 4, 0 => 0xffff81830308bffffffff84071c00cc019041b6d76aadabffffffffffffffffe0000001ffc0007ffe1ffe00ff0ffff001fe0000003ffff8001f807ff0001fffffff803fc0ffffffff8000000fffffffffe01fffc3c7ffffe71c6ffff8c
  | 4, 1 => 0xf001fffc000ffffff8001fffffffffe01ffe007fc0ff003fffffffff03c00000000001fffc000000007fffffffc95ffffe1ffc3fcf3fe3f1e7c78000ff01fe079e07e3f3cfc038e7f80ff03c0db6bb550000003c3c78799e71f6fbef8c
  | 4, 2 => 0xffffffe3ffcfffffffffffe7fff000000001ffffffc00000007ff8f0f3fce3fdc7ff18000003c00781e71c6e3cc0c0fffffffffffc00007ffe007fff0f0e1e199e3fe7f3c1cc0007878f0f330c3098510000003ffc7ff9fff1fefcf3fc
  | 4, 3 => 0xe39fffbffefffeffffffff78e33332666abe4ffc97f257c007fff0003cffffe01e7fffffc0038006018e391c30730001ffffffffc00000001ff871cc0c1999441b6d76aada80007f80ff03c00001b006c01f800007ffe07fe00e303ff
  | 4, 4 => 0xf1c6006400d040901008202f81ffffe0007fe4ffc97f25438e0066ccc820d80bb416d40003fc078018781f8fcf3f0fffe1e1c00330071c8018018000ff01fe078006c36280000000000fff00fe001fe07f800000007f81e00000fcf000
  | 4, 5 => 0xe39ff9bff2fbc0fc7e79f80000cc01fe051e06c3f28fc03ff8000fffc000001fff8001ff00007ffe07ffb5ffabff0e39999b332a836006d00007800333260623e49288512540007f80ff03cffffffffffe000000000000781f8fcf3f0
  | 4, 6 => 0xfffe1e1c3c3300700800039871ccccd99955ffffffffffc0000000000000db6bb556d5e003fff800007fff80003ff0001e7e7cfddf38e371e7ce8000ff31fe67be47ebf7dfd3c00000000000f24940000000003f007e01c781f8fcf3e0
  | 4, 7 => 0xf03fffffffffc00ff807e007800fffffffffffffc000ffc0007878f0f33c2084428909ffffffffffff80000000000f001fe03fc0f3fffffe79f878e3fffe666abffffc955ffc000198033014f03f1f9e121fffc03f807e187e0700000f
  | 4, 8 => 0xfffe1e1c3c330c01c0e18380000f0f1fffe79c71b8f3ffc0007f8000000ffff00007fe1f800007fff9ffe00ffcfff0001e1e3c3ccf3efbfdf7f70000ff01fe079e0003f00003c7181810304430410082023e38ccc01980a7924a255490
  | 4, 9 => 0x338fb7df6000000f0f1e1e67fffff8f3ffc0006000c0020f03f1f9e600000000000000001ff00fc000000000000003fffffffe007fffffffffffe1b6d76aa00038e000000000000000000001c733330001506db5daa800
  | 4, 10 => 0xfffffffffffc36daffffff8000f001e0061e07e3f3c000000787800f03ce38c061f18038c000199aa800002554000ffe0003ffffc00000000007800ffffffe7fffffffffffff8e7fff00000fffffb557ffffffffffffff86c00da036a
  | 4, 11 => 0xfffe000000003c7fcfe78000000f0f1e1e661c0180c3e30000787800000ce38c000719e003fffff81e7ffff0003fff1c7fffcccdffc92512aa4af8e33332666abe4800940257c0007870000031c720000e7e38c000199a07924a255495
  | 4, 12 => 0x1fffffffffc92512abff8000f0f1e1e679c71bfffe3038e6666cccaafff6bb557fe0003cfc79f9bff1cee7df9cf006666400057c92512aa4a8000f0f1e1e67fc7fbfffff03fe0000fffea00001ff50000003ffc7ff9fff1f8fff3fc
  | 4, 13 => 0x1ffffffffc00000001ff87e00001fffffff803fc0ffffffffff00fff0fffe07f81ffffc03f8000007e07030c0f0e39999b332a836daed55b50000fcf1f9e7600000000003c007fff0003c003fe01e0001c000007fe407fe00fe03ff
  | 4, 14 => 0xd86c5000071ccccd999541b7ff6bfda83f07f80ffffc00000000001fffffffffffff924a255495f1c66664ccd54000000000000000001fff81ff800000ffff8e7fffcccaaffffe0007ffe003333000007ffff0003ff
  | 4, 15 => 0xfe01ffff33203ffffed01ff871ccccc019041b6d4082da80007fff00000000000007fffffffc07f81e0000000000000000003fc003c0fc7e78000000ff0000001fc7fb8f3fc0000000000000ffffffffffe0003c3c78799fffc6ffcfff
  | 5, 0 => 0xfffe0003ffffffffffffe0007ff00000000000003fff0000007ffff0f3fce38dc79f180000000000007924a2554950ffe00003c33000000e18007fffcccdfffd400000000003c007fff00000ffffe0006d5e003fc0000007ffff0003ff
  | 5, 1 => 0xfc00003fff03ff257fabfff800fffe00001ffffc000fc03f00000ff000ffc01fe07ffe003fffe60147ffffd8a3ff0e3980030008036daed558000000001fe079e07e3f3c0003fe7e7effffb0db6bb556d40003ffc78799f81f80003f0
  | 5, 2 => 0x1ffe3c3ccfffff71e7ff8000fcfc00001fffdc000ffc00e66660002a0db6a0156d5e003fffe06117ffffc28bfff001fffc0000338e30001c67800fffe00001fffff8f3ffc0007ff8fff33fe3fdff9ff80003fc07f81e671c6e3cc00
  | 5, 3 => 0xfffffe03fc0f3c7fcfe79f87800fffe00001ffffc000e300007878fff3fce38dffff19fffffff800007fffffffc000fff999b33fac36daedd7b500000001e1e679c71b8f300038e6666000000db6bb550000003ffc7ff9ffe1fcfefbf8
  | 5, 4 => 0x1fffffffffffffffffff8000ff0000079e07e3f3c003c719f9f3f3ddf24944aa9ee000000000000781f8000000ffc1fffffffcfffffffe7ff87fc0000000001b6d76aa0003ff8000fffff00001b550001c733f3e7e7706db5daab7b
  | 5, 5 => 0xfc00003fff03fffc7ff9ff871ccccdff9541b6d76aada80007ff8fff3ff03f1f9e7f8000000066000781f8fcf36000000003c0003c0fc7e79c07fff3332666abffffffff2540007ffffffff000000006d5e38ffccff9bef93fafdf7f5
  | 5, 6 => 0xe399803300a036daed54007fe33333fffabe49289552540007ffffffff000000000001c733336665506db5daab080001fe0000003c0fc0001f807e00001fff819f003ec0fbbc01ffff00015ffffe00affe00000000000018e391c3073
  | 5, 7 => 0xfffe000000003ffe37fe6007ffff0ffe1fe61f81c0c303c38e6666cccaa0db6bb146d41ff33336665506db5daab6a0e39f9fbf3eec000000000007e00001fff8000003fc0000070000033340ffc004a07fe1ff00007ffe07fe00ff03ff
  | 5, 8 => 0xff80003fffabff007fd5ff8000000000000186130a20000007ff8fff3ffe001fe07f9ff8ccccfffeaffe4aff57ff01c00000ccd03c90012804affffcccd999541b6d76aadabfffe600cc028ffffffffec000000000000007006030c00
  | 5, 9 => 0x1fe03ffcf3f8ff7ffffe071ccccd999541b6d400000000e66660002a0db6bb556d41c700006665506db5daa8000001fe03fc0f3c0fc7e01f87fffffffffffe1f81c0c303c000787800000fff8c0007fe000303c6079187186c38f0c
  | 5, 10 => 0xf001fffc00003ffff8001ff8000fff1e1e67fc7fbfffff03f18000fffd5ffc01feaffe0003c3c78799e71ffe3ff8c0e39f9fb332ec36fbed77b5000000019800000003600d800007f87ff0fcf03f1f9e7e61c73ff37fe5f00000000000
  | 5, 11 => 0xe39f9fbf3eec36daed55f707e00001fff81ff803680ffc000000000000000000007fe0003c3c787998000000038c0001ffe3ffcfff8ff71e7fe7800fffffe001ffffff00ffc0006600ff028f03f1f9e7e1ffffc00780187ffffffff80
  | 5, 12 => 0xfffe01fc03f0c3f00018007f800f0f1e1e67fffff8f3e33c0e7fff0002a003fe0150001ffc0007ffff80000ff0000f001ffffc3ccf38e371e7c6071ccccd999541b6d7fffda80007878f0f33ce38dc79f18000330066014671f6fbef60
  | 5, 13 => 0x3c0fc7e79f80000fffffffffe07e3f3cfc03ff800000fc3000000618001f800007fffe7fe00fff3ff0001f803f00e300f87c71f0071fcccd9997e1b6d76bfda80007ff800000fe3fdfffff9fffffc07f81e7fffffffc00
  | 5, 14 => 0xfffffe1ffc3f0000000000007e0f0f1fffe7ff803fc0ffc0007ff8fff3fffffffffffe1ffc0007fffff924afffc95ffffffffffffc00000000007fff0f0e1e198638e40001cffff800000000fffffb55001e38cccc800007924a255495
  | 5, 15 => 0x1e1e3c3ccff8e37fe7c600000001fe001ff800000ffc3800000fcf80ffc01f607ffe38ccff99febf924a25549f0001ff83ff0fbf8ff7ffffc7fff0f0e1e198638007001cc3f00000fffc0fe001fe07f80003fffff81ff81f8fcf3f0
  | 6, 0 => 0x1ffe3ffcfff8ff7ffe00780000fe00001ff81c000fffc007ffff0f3300000000001fffccff99febffe4f275c9f0001ffe3ffcff38e371e7fe0000ff01fe079e07e3f3cfc3ffffffffffffffc01fe00000003ffffffffff1feffffff
  | 6, 1 => 0xffffffff332a800000000000000f0f1f9e679c71bef3fb3fffe67fccfeb0ff6fb75ede1c700330064106c0502080af03fffffc3cff38fff1ffc60000f0f00006600718033000000000000000ffffe0007ffff83fff800007ffffff03ff
  | 6, 2 => 0xf001fffc00003ffff807fff8000cc0198050006c3628d800007878f0f33fe3fdc79f180003f3f0000067df70003ee0001fe03fc0f3c0fffe7ff8071ccccd999541b6d76aadabfff807800f030fc0e061819fffffff800007ffff0003ff
  | 6, 3 => 0xfffe000003f003f038186078000fffffe079e07e3f3cffc0007f80f0030f03f1c187e0000000000000601c0e0c0000e39999b332a836daed55b5071ccccd999541b6d7680dabc007fff00000ffffe061ffe0003f3c7ff9dff1f6ffeffc
  | 6, 4 => 0x1e1e3ffccff8ff7ffffe071c0000000001b6d76aadabfff80000000001c02000001e38cccc999aaf924afffc950ffe0003fff03ff007ffffffffffffffffff80703830e000000000fff00ffc01fe07ffe003fff800007ffb50003ff
  | 6, 5 => 0xf001fffc000033efb8001f707ff0001ffffe1b6d7fff003fff807f00fc30fc0e061ffe0003fc07fffff81f8fcf3f0f001fffc00003ffff8001fff8e3003200683e4928955257c00000000000ffc000007fe000003f807e18000000000f
  | 6, 6 => 0xfffe01fc03f0c3fff81fe078000ffcc00001ffff4000ffc000000000000ce38dc79f181f800007ffe07fe00ff03ff00000003c0003ff007001ff87e0000001f81ff8000c0ffc0007f80ff03cf27f5fbefea000003c0078180000000000
  | 6, 7 => 0xffff999b332a8000000000007ffcccdffffe1b6d76aadabfff807f00fc30fc0ffff81e0003333666550000000036afffe00003c300c71c8e1839871c0000000001b6d76aadabfffff80ffffc00000000001fffc0007ffe07fffffffc00
  | 6, 8 => 0x1ffffffffc00000001f8071ccc01999501b6d76aada838e7fffcccaa0db6bb557ffe07c3c380006000390030000fc00003fff03ff007f81c6071ccccd999541b6c36a8dabc00787800000ffffe0007180003ffffffff800000003ff
  | 6, 9 => 0xfe39ffff332a836daed55b50000ff01fe07980703830e03fffff87ff0fcf03f1f9e7e1fffc03ffffff87e07fffc0ffffe000000003fffffe7800071cccfd99f561f6df6ebdb80000000ff000fe38dff9fe00000000000007f1c6ffcc00
  | 6, 10 => 0x1e1ffc3fcf38e371e7c78000f001fe061e0703f30fc00007f80ffffcf03f1f9e7ffff83ffffffe07fe00ff03ff0fc0000003f003f00018007ffff00cc019041f81c0c302bfffffff00fc3ffffe061ffe1c733337fe5f06db5fefb6a
  | 6, 11 => 0x1fe03fc003c0fc7e01f8001f00000007e0000003f003ffffffffffff000000007fe1ffc0007ffff80000fcf0000fff999b332a836daffffb50000fff1ffe7ffc7fbffffc038e0000cccaa00001b550001c73ff36665f06dfddafb6a
  | 6, 12 => 0xe39999bf3eec36dafdf7b578e33332666abe4928955ffffff800000000ffffffff8001c730300000006db5daab08fffe01fc03f0c0700800007f8e33332666abe012091424038e7fe6ffcbe0db6bb557f40003c3c78799e01c0e0c000
  | 6, 13 => 0xfffe001c3c33007008e18018000f0f1e1e679ff1f8f3e3fffffffffffff003fe01f801e07ffff8001f800000000000e39999b332abf6feff7db500003332666aa00000000257fff800000000cfbeff7d8000003c3c78799ff3cee7df9d
  | 6, 14 => 0x3ff007f81ff8000fffffffff9c71b8f3e303f00000fffc0ffc01fffffe0003c3c7879980000e3cc00fffe000000003fffffffe0007e00001fff81ff803f00ffc38e6666cccaa0db09b516d40003ffc7ff9fff1feffff8c
  | 6, 15 => 0xf0f1e1e660071803300038e0000ccc800d801b406d5ff83ffffffe000000000000fffe000000003fffff1e600071c0001818001b6d76aac200007fe6ffcbef03f1f9e7f41f800007ffe07ffffffffff
  | 7, 0 => 0xe3999980000036da8001b50000ff01fe079807c3e38f803f00000fffc0ffc01fe07fe1c733336665506db5daab60fffe000000003f6feff7c007fff000000001ffed7fea003c007fff000000d8000006d40003fc000000781f8fcf000
  | 7, 1 => 0xfffe000000003fffc7ff800071ccccdffffe1b6d76aadabfff800000000fe3fdfff8001c73ffffffff86db5daab6a0ffe0003fff33ff007f99ff80000001fe001e0003f00fc3c0f807f000030000e0018000003ff3000007edfd0003fa
  | 7, 2 => 0xfc00003fff03ff03ff87fff8e33332666abe49289550000007ff8fff3ffe38dff9ff9fffc03f807e1ffffffffc0f00000003ffc03f8ff7ffffe0000f0f1ffe660000000000038e7f80ff03cfdbfbfdf7e00003c3c787998000000038c
  | 7, 3 => 0xfffe000000003fffffffe078000ff01fe079e07e3830fc0000198033014f009048a121e003fff800007ffc60003ff0fc0000333203ff007f81ffffff00fffff87ff81ffc3fffffff878ffff3000000000000003fc07f81e781f8fcf3ff
  | 7, 4 => 0x1e1e3fffff38e371e7c67800cccc00001ffffc000dabc00787800000ffffe0007fe000330066014781f8fcf0000001f9e3f3cef38e371e7c60000000000001fc7fb8f30000007f80cc028f03f1b147e00003c0000000781f8fcf380
  | 7, 5 => 0xf001ffffc00c3fffff061ffffff000e0018000000000003ff07ffffffc0ffffe0007fffffc3030604418e391c30620e39999b332a836000001b57ffffffffff8000000000003c71981830311f24944aa909e07ffff8001f801ff000000
  | 7, 6 => 0x1fe03fc0f3c0fc7ffff8071c0001999001b6d76aa003fff87870f0cc31c723860001f800007ffe07fe00ff03fff001fffc000cfffff8067ff871ccccd999541b6d76aadabc0fffff00000003fe01f8001f800007ffe07fe00ff036a
  | 7, 7 => 0xfc00003c3c03ff007f81ff80000000000019c71b8f3e300007f80ff03c000000007e1fffc000666407ffffffff6af1c66664ccd57ffffffffff8000ff01fe079e07e000000038e6666cccaa0db6bb557ffe000ccc9980a7924a245095
  | 7, 8 => 0xfc1fe03ffff3ff007f81ff871c0001980001b6d76aad83fffffff00fff0fc0e06181e0003c007f818781f8fcf3f00ffe0003ffffc00fffffe007800fffe00066007fc0330000007ff8ff03ff03fdf9ffe000003c38786600000000073
  | 7, 9 => 0x1e1e0000cf38e371e6007f1cffff9995400000000003ff07fffffffcfffffffe7fffffccff99feb87e07030c9f000000000000000007ffe00071ccccd999541fedf6ebdbc3f00000fffc0fd801fc07f40003fff8001f80000000000
  | 7, 10 => 0xfffffffc3c3fc00ff8e7e0007e0fff1fffffffffbffffffffffffff0f3300000000001e003fff800007edfd0003fa0e39999b300a036daed55b50000000000001ffffffffffc3ff8000fffff00001fff801e07ffff8001f801ff00fc00
  | 7, 11 => 0xf000000000000000000000078e3ff33fe6fbe4928955257fff800000000000000000000003fc07f81e781f8fcf3800fc00003fff03ff007f81f87ffffffe0007fffffffff003c0f800000000003fe01f8000003f3c7e79dff1feffffec
  | 7, 12 => 0xfe3fffff332fc36ffed7fb5001ccccc00054006d402a0000007878f0f330e00c0618180000000000007ffffffffff00006060c0c4738e371e6420000ff01ffe7fe07e3ffffc00007f99ff37df03f1f9e7ebe00cccc8000a8004a005400
  | 7, 13 => 0xffc00003fff03ffffff81ffffff00fe01f8600000000003fff87800f00c31c723860e00003c3c7ff99f8000fc03f00fc1fffffffffff007f81ff80000001fff8000000000ffc0007f80ff03cf0381f987e00003c3c7ff99e71c6e3cf8c
  | 7, 14 => 0x3ffffc00000000000000fff1ffe7e186d36aada00007f80ff03cf0361f947e1e38cccc999aaf924a0000950001fe03fc0f3c0fc7e79b078e0333266681e49289402540007f80cc028f03f1f9e7e01c73fffe665f86db5daab6a
  | 7, 15 => 0xfffffffffffff38e371e600071ccccd999559f7dfefbda83807878fcfb3cfb8df79fdc1c733336665506184c28b08f03ffffc000fc00fc0078007fffffffffffe00003fff000000000000000ffffffff8001fff33367e7706db5debb6a
  | 8, 0 => 0xe39f99bf32eb36fafd75f50700cc01999501b6c36a8dabffff878f0f33ce38dc79f181c733337fe557edb5feabfa0001ff83ff0fbf0fe7f7dfc07e00001fff81fff1bff3ffc3f07878ffff300000000001fffff3f7e7ddfffffffffee
  | 8, 1 => 0xff9f9fbfffeffffbfff7ff87e0ff01fe079fffe3ffcfc00006600cc028000000000000003ffc7f81e7f1fefcf3fc0e39f9fb332ab3efbed55f77ffcfffffffd5ffffffeaffffffffffffffffffffb557ffffffffffffffe7df7fbefee
  | 8, 2 => 0xffffffffffffffffffffff87ffffffffffffffffffffffc3f07800ffff0fff81ff87fffffffffffffffedfdfefbfa00000003fc00000000000007ffff0f1fffe7ffffffffffc38e06060c088018623040c5fffffc07fffe7ffffffffff
  | 8, 3 => 0xff9999b332abffdaffd5b57f1c000000001fffff6aa0003f00000fffc0ce001c607181f830307fff17ff84ff8bff0e000003f3e033e007d81f77fffffffe1e67ffffffffffffffffffcccaaffffffffffffc73333666557ffffdaab6a
  | 8, 4 => 0x1fe03ffcf3f8fc7ff9fe7fffcccdfffd5ffffffffffffffffe6ffcbeffffffffff5fffffffffffffffb5ffabff0e00000333200000000000007e0000199901ff803fc0dabffffffffffffce38c0007181f80000000007fff8fff000
  | 8, 5 => 0xfc1e1e3fffcf38e371e7c6071ccccdf9f559f6d7eeafbbf8e7fffffcbeffffffdf7fffffc000787807ffffffff8cfffffffffffffffffffffb57fffffffffffffffff8f3ffc3806060ccca20db09b516d41f80000000007ffc6ffcc00
  | 8, 6 => 0xffffffffffffc30c26145847ffffffffffff9c0038c0e303f000000f0c031c003800e61f83c3c7ffe07ffc6ff03ff0e000003ff203f6007f01fd07e00001e1e01ff803fc0e33fffffffffffffff8dff9fffffffffffffe07ffffffffff
  | 8, 7 => 0xffffe1e000003ffffffffc60700ff01ff979fb7e3fbcfebffffffffffffffff1ffe7ffffffffffffffffffffffffffe39fffff3eeffffffdf7fffffffffffffffffffff3cffc00007800f00c300703860e01f800007f8007fe00ff03f0
  | 8, 8 => 0x1fe00000000000000000071cfcfdf9f779c71b8f3e303f07f80fffc0ffff1fe07fe1f833007fff47ffb0ffa3ff0ff9ff9bffffbfffefffdfffffff0f1e1e66000000000003f0000000000000000000001f83c3c78799fffc6ffcf8c
  | 8, 9 => 0x1fffffffffffffffffffff8cfffffffffffffffffff81fffffffffffe079ffffffffffc3fe000000000fff6bff50001c73ff3666557edfddaabfa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8fc0aaaffff03ff487f81ffa24aff01fe079e97e3f3cfc1fbfd554aaa3fffbfffffa41f243fffaaae055b6f0002df8900aaad55703ff482401ffb36faaa15547ffd7fbfff4806084444000005db6a900241ffffffffffffd5b6fb7fedf
  | 0, 1 => 0xf921fffd55703ffffa401ffbf7faaa95547fff7fffff481fbfd554aaa3fffbfffffa403c73333666552edb5daab6affff5552aa8fffffffffe9044805556aab81ffa41200ffc6086666444805db6a9006d4cdbfffc7ff9fd516eb7fedc
  | 0, 2 => 0x9921bbbd55703ffdaa401ffc7e05557fff8156802dc0b7c1046600cc02854b61b146c03043333222402edb548036a44955402a80f3d2fc7e78901d35a8a941467bf7dfaf3481fbfd554aaa3fffbfffffa400003300220002a5b0480360
  | 0, 3 => 0x152482400907c90fffeaab81ffffd200ffc78e44448882a5db6bb55241ffffffffffffd5b6fb7fedf3a6bf1f3c3ccf7efbf5e7d6336fffa1ff47f545badffb43fffd554aaa3fffffffffa404497c3c78799e71c6e3cf8c
  | 0, 4 => 0xbb6bfbffd7fcffffbf5e7ffffffaaa95547fffffffff4822402aab555c0ab4000005bff242aaa000007ffff48012066dfffe3ffcfffaff7ffffe7ffffffffffff56dbedffb7d9b7fff8fff3ffebfdfffff83453333626512edb5ca8b6a
  | 0, 5 => 0x3a6bf9fbd3ecf7efbf5e7f75db500fe01f861681c0c303ff6d7fffff5fcffffff9e7fe0001555aaae0000000002df3a6b99f913e0d7edba587b70f1ccccd99954bb6d76aada99b7fff8fff3ffebfdfffff9fffeaaa5551fffffffffd20
  | 0, 6 => 0x3a6b5152828cf7efbf5e6903000fff0aaa01fd7f9200ff3ffffffffffffab6df6ffdbf1f81555fffe07fe90ff03fff921fffd55703ffffa401ffb36fffa1ff47ffd7fbffffc3fffd554aaa3fab6df6ff800edfeaaa5551f8016fb7fc00
  | 0, 7 => 0x1e391112220a976daed54901125a0a1414679c71b8f3400e9afe7ef4fb3dfbefd79fddfffeaaa5551fffffffffd209920001c003000500800001cc90dddeaab81ffed5200ffffffd554aaa3fffffffffa40fdfffff7ffdfffdfffffffe
  | 0, 8 => 0x1c31999b312a176daec51b547e05557fff81ffa43fc0fff16501810b04c20410286023dfbfffdfffffffffefffffff921fffd55703ffffa401ffc480000000001ffa412004819b7ffd0ffa3ff4bfdffffe0cdbeaa85551fff5fefffd20
  | 0, 9 => 0x6de0002aa8fc00005bfe007c90fffeaab81ffffd200ffc78e6464c8c2a5db6bb55650cdbffcc7fd9ffb5fafffff4e7de6666eedfe89255bfe4a9d35ecedc9d66bb7dfaf3dabffffffffffffffffffffffe74d7f3f7a7d9c5967a3cece
  | 0, 10 => 0x480aa03fc003d2487e01f87fffaaa95547fffffffff480f9ed454a8a3bdfbeff7da41fb6bfffffafe55b6fb4f2df7efffffbffefffeffffffff5db5fdffebfe7fffdfaf3ffe2402aab555c0ffd209007fffffffffffffffffffffffff
  | 0, 11 => 0xffff5552aa8fffffffffe907c90fffeaab81ffffd200ffe3f00000aaa00ffd21fe0240cdbfffc7ff9fff5fefffffcffffffffffffeadb7dbff6f9d35fcfde9f67bf7dfaf3fb9fbffffefffbfffbfffffffccdbfffc7ff9fff5fefffffc
  | 0, 12 => 0x3821f9f9516037efba401f70f1ccc8999054bb6d76aad822402aab555c0ffd209007ffc38ddddbbbead124a2556df66dff5e3ebcfffaff7fffd600005500aa001e9241200fc1fbfd554aaa3fffbfffffa400c33330666152e5b4daab68
  | 0, 13 => 0x9921bbbd55703ffdaa401ff8700444599900bb243680dabfffd554aaa3fffffffffa40cdbfebc7d79fd516eb7fe8c703f5550000fc00b7807e0047805557bbb81ffa43680ffcf9efe7efcfbbdfbeff7dfddc38cccc999aad124a255495
  | 0, 14 => 0x66dfddc3bb8fffaff7fffb4224aff01fe079e97e3f3cfc06086666444805db6a9006d55697d7dfaff9fffd6ebcfff66dff5e3ebcfffaff7fffd647e05557fff81ffa43fc0ffc78e6664ccc2a5db6bb556d03c43333666402edb5da036a
  | 0, 15 => 0x7efffffbffefffeffffffff0e18cccd98950bb6d7628da81b78000aaa3f000016ff8003c73322664152edb5daab601a29999b1328976dae545b50f1ccccd99954bb6d76aada8e9af676e4eb3dfbefd79ed43c73333666552edb5daab6a
  | 1, 0 => 0xaaad5570152482401fffc90fffeaab81ffffd200ffd1257f80ff03cf4bf1f9e7e13240003800602ae914801231e399193230a976daed55944c90555eaab8002804000b7cf9efc7cf8f3bdfbeff7df59fffeaaa5551fffffffffd20
  | 1, 1 => 0x224be1e3c3ccf38e371e7c61f3da8a951477bf7dfefb4800826060c0c224c309851610a4e969678786670a9e3338c8b40aaafd7f03ff487581ffc7e05557fff81ffa43fc0ffc892f878f0f338a28d479d193fc3777fffe07ffb5ff03ff
  | 1, 2 => 0xab4bebefd7fcfffeb75e7ffa24aff57febf9e97e3f3cffd9b7ff78fef3ffebfdffffd8a968282050060002914300014399913300a952daec55b055a5f5f7ebfe7fff5baf3ffc000282850500ce1008007180003c0078018621c0e0c380
  | 1, 3 => 0x4495fe03fc0f3d2fc7e79f87fffeeedddd7fffffffffda8892d050a0a33ce38dc79a00892bfc07f81e50168b4f2d0182199991120176daa401b500005556aab8000000000b7f76d07870f0cc31c723860e60900000550007a490fc0120
  | 1, 4 => 0xcb5554ac03ff02db401f807cc90000e001800280400000d1257f80ff03cf4bf1f9e7e03c43333666402edb5da036a1c31999b312a176daec51b50c10c8c880800bb6d5200ca3ffffd7cfaf3ffffffffff593ff3777ffff57ffb5ffabff
  | 1, 5 => 0xfb6bffffd7fcffffff5e7ffcc90dddeaab81ffed5200ffdfbfd554aaa3fffbfffffa400c33330666152e5b4daab68ddb41e1c3c331d75cae18b9fffffffffffffffffffffffd9b7ffd0ffa3ffebfdffffe03452222404112edb5ca8920
  | 1, 6 => 0x1821bbbd5570176daa401ffb36ffff1ffe7fdc7bbdfff7172d7fe6ff4bcfdbfbf9e7f4449682850519c5146a3cc0046dffe03fe8ffd2fc7ffff8224aee01dc079e97e3f3cd819b7fff8fff3ffebfdfffff91f80000555007fe90ff0120
  | 1, 7 => 0x6c0aaa3ffc03fa487f81fe2000ff00aa001e97e1200fc19b7fff8fff3ffebfdfffff8cdbfffc7ff9fff5fefffffce3cfe7e7cfddea9a753ef4e8e18cc8998050bb6d7628d803800000888005d921b402411681555fafe07fe90eb03ff
  | 1, 8 => 0x224be1e3c3ccf38e371e7c662ca0302160984082050c0463f02aabfffc0ffd21fe07ff1f81555fffe07fe90ff03ff624bffe3d7ccffaff75e7fe7ffffffffffffffffffffffc892f878f0f33ce38dc79f19dfbfffdfffffffffeffffff
  | 1, 9 => 0x1e39bbbf777a976daed55ff8208880110050a96c362848247e4ccd3336aa264a4b512a892aa805501e7a5f8fcf1201e21999b3320176daed01b57ffffffffffffffffffffffc78e6666cccaa5db6bb556d474d7b3b72759efdf7ebcf6a
  | 1, 10 => 0xbb6aabfd57f0c2d0381876fd2a9cc33986d2adecb669d94f9efe7efcfbbdfbeff7dfdc74d7f3f7a7d9e79e7e3cfce0000000000000000000000066caff57febf9fffe3f3cfff76d07870f0cc214522860a7bb697d7afae618e391c32ff
  | 1, 11 => 0x4495fe03fc0f3d2fc7e79f80f1ccccd99954bb6d76aada99b7fffbffffffebfdfffffe892bb807701e7a5f8fcf3603e7bf9fbf3eef7efbfdf7f75db5fdffebfe7fffdfaf3ffdb81b332ccc955d9b5b4aed44497c3c78799ef5d6ebcfac
  | 1, 12 => 0x4495f403e80f3d2fc7e79d00000000000001e9241200482edaaad455a030b40e061da1f243fffaaae055b6f0002dff921fffd55703ffffa401ffcc90050e0a1800280400014d1257f80ff03cf4bf1f9e7e1fffffffffffffffffffffff
  | 1, 13 => 0x1eff999bbbafd76daffffb50c10cccc88900bb6d5200da878e6666cccaa5db6bb556d5f6d7ffffaff9fffffebcfffffffff53fe8fffffffffff844805556aab81ffa41200ffc6086666444800924a0004943c73332666152edb5daab68
  | 1, 14 => 0xfffff5f3ebcffffffffffd60e10cccd98900bb6d7600da8892f878f0f33ce38dc79f183c73333666552edb5daab6afb6b5552828cffffff5e6907ffffffffffffffffffffffe64800040000001402000000cdbc8885551f8004ab7fc00
  | 1, 15 => 0x8fc0aaaffff03ff487f81ffddb500a8014061681c0c3002ad2d050a0a33fffadd79a403c43333666402edb5da036ad921ffbd55703fffea401ffb81faaa80007ea97fd23f480892d050a0a330028d479800892aa95d52fe7a5f8fcf12f
  | 2, 0 => 0x9ff9bbbffffaaad92dbd56f912500f001e06140180c3033e487fff555c0ffffe9007fff243fffaaae07ffff4803ff66df5542aa8fea8b75bfe000d14c8c981844bb6d72a2ca3fffffffffffffffffffffffcfbddddfffffd124ab7fedf
  | 2, 1 => 0x1c311112200a176daec50904c90555eaab8002804000b7c0002aab555c0549209007fe695556a7f801fa497fc0ff0ddb5fe1ffc3f3d7fcfe79f99d35f8f9e1e67bf7dfaf3eb19b7fff8fff3ffebfdfffff8cdbfbb87771fff5feffff68
  | 2, 2 => 0x181810100130c220018445805557abb81ffa43280fffffffffcfff3fffffffffff83c72666cccb52edb5daa9b5ddb59f9d3d331f7deae19bd9f3dfcfdf9f77bf7dfefbfba3c02aabdddc0ffd21b407ff3243777aaae07ffb54803ff
  | 2, 3 => 0x5ebd5512aa0fbf6feff7c900f1ccccd99954bb6d76aadaa2d02aabf5fc0ffd21d607fe449783870719e71c6e3cf08224bc1c3838cf38e371e7847f9cffffbbbd5fffff6aafffff87ffffffc0ffffffe07ff83080c08182210208041011
  | 2, 4 => 0x5cb5ff9bfd2f3f6fefe79fd336ffff7ffffffd7fbfffffc996fe78fcf3bdebedf7dfd9fffffffffffffffffffffff1a29999b1328976dae545b546805557bab81ffa43600ffc1b7aaabfffff000016ffdbffffeaaa5551fffffffffd20
  | 2, 5 => 0xb92001fc017002d03800007fffffffffffffffffffffffc92578785a50cce38ca867184497c3c78799c5146a3ce8c224be1e3c3ccf38e371e7c6224aff01fe079e97e3f3cfc27fe6eeffffeafff6bff57fe3c73333666552edb5daab6a
  | 2, 6 => 0xfffffffffffffffffffffff8f1ccccd99954124964aa92b3657fabff5fcffff1f9e7fe3c63333666542edb5daa36a224be1e3c3ccf38e371e7c611253031616670410a8f32116087fe655480fdbfa9007f40001555aaae0000000002df
  | 2, 7 => 0xffff5552aa8fffffffffe90224aff01fe079e97e3f3cfc06086666444805db6a9006d44497d7dfaff9e71c6e3cfdf1e39999b332a976daed55b51125f0f1e1e679c71b8f3e33fffd554aaa3fffffffffa404497c3c78799e71c6e3cf8c
  | 2, 8 => 0xf1ff7774ccdfe89b792fe4afc90aaa800001ffffd2004823f02aabfffc0ffd21fe07fe3c73333666550492592aa4a1e29999b3328976daed45b57edaaaa954079ffffff3c483f6d7fffff5fcffffff9e7fe1001111222402ec9048036a
  | 2, 9 => 0x70ff5550888fc00b792fe000d10cccd89900bb6d7280daa3602aabff5c0ffd21f807ff5697c3c78799fffd6ebcfac224bf9e3d3ccf7afb75e7f62e5affcdfe979fb7f7f3cfebffffffffffffffffffffffe8497fc02ad01fa5f84b0ff0
  | 2, 10 => 0x66dfffe3ffcfffaff7ffffe4c90dddeaab81ffed5200ffead2fafbf5ff3ab68d479dbfc38d9993334ad124a25564ae7186666665aa892549544af2eb3332766bb44928d5d2563f7aaabfffffffd21ffffff5697d7dfaff9f7bc6e3cfdf
  | 2, 11 => 0xf921fffd55703ffffa401ff9125a0a1414679c71b8f34017af7fe6ffcbefdbfbfdf7f44cb7f3c7e79def5f6fbefec000000000000152482400901125f0f1e1e671451a8f3a31c0fd5540003f002de01f800cdbfffc7ff9fff5fefffffc
  | 2, 12 => 0x1c31999b312a176daec51b52d5633cc6792d52134996268892f878f0f339aaad579d58e07ffffaaaff8016f00fedf8fc0aaaffff03ff487f81fffffffffffffffffffffffffe6487807f00f0c5783c18706e07eaaa0001f8016f00fc00
  | 2, 13 => 0x1524824009047805557bbb81ffa43680ffe3f02aabfffc0ab4016e05be3043333222402edb548036a4495fe03fc0f3d2fc7e79f87c90fffeaab81ffffd200ffc1b78000aaa3f54921fffa4176d403f807e1afe974b0d2f
  | 2, 14 => 0xab4bebefd7fcfffeb75e7ffb36ffff1ffe7ffd7fbfffff19b7fff8fff3ffebfdfffff9871b0f0e1e333638cc69b191821bbbd5570176daa401ff836f00015547e00002dff0001b7aaabfffff000016ffdbe4d97d7c7ff99ff5d6ffcffc
  | 2, 15 => 0x8d80aaaffd703ff487e01ffb000fff0aaa01fd7f9200ff376d2faf5f5ccffd72b867fe4497c2878519e71c6e3cf80224b4b4e96bcf38e371e6a98c10cccd88940bb6d7220da878e44448882a5db6bb552403c43333666402edb5da036a
  | 3, 0 => 0x1c31981b302a156d8ec51b1224aff01fe079405a2d3cb4078e44448882a5db6bb552404497c3c78799e71c6e3cf8cffffdddbbbaffffffffffb57fffffffffffffffffffffff871999933355a24944aa92aedc2aaa555000016fb70000
  | 3, 1 => 0xe7de4442aa8fe89255bfe001125f0f1e1e679c71b8f3e31c08555400000002de000001bb682820500618e391c3020b921fbfd55703fffba401fffffffffffffffffffffffffe7fe6eeffffeafff6bff57ff1f81555fffe07fe90ff03ff
  | 3, 2 => 0x66de4442aa8fc00255bfe007c90fffeaab81ffffd200ffffffd554aaa3fab6df6ff8011e01555eeee07fe90da03ff1e39999b332a976daed55b577effff7fffffffffbfffffd1255500aa03cf4bf1f9e2419b2bfd5ffafe7fff8fcf3ff
  | 3, 3 => 0x66df5542aa8ffb8f77bfe8070e33332666abedb69b556d63602aabff5c0ffd21f807ff7b6803fd52fe05a07b4f00fe1de6664ccdfe892512fe4af1e73332676af449289d72563f02aabfffc0ffd21fe07febd7bff37fe5f7edfdfefbfa
  | 3, 4 => 0xffffff53fe8fffffffffff80c10cc8888000bb6d5200d819b7fff8fff3ffebfdfffff8fdfffff7ffdfffdfffffffe66dfffe3ffcfffaff7ffffe381ffffeaabfe005bc03fb7ca92fa7af4fb3dfbadd79fdd123d555aaaffffe9048ffff
  | 3, 5 => 0x7a6bfffbd7ecffefff5e7ff70e322204442b44928955001c0fd5540003f54bfe91fa411f81555fffe07fe90ff03ffe100666444502892500004afffffffffffffffffffffffc0002aab555c0000000005becdbfffc7ff9fff5fefffffc
  | 3, 6 => 0x8fc0aaaffff03ff487f81fffffffffffffffdefbfdfff7c892faf8f5f33febadd79ff8bd7aaa25541f7edfdfef92066dfffe3ffcfffaff7ffffe336ffaf1f5e7ffd7fbfffeb2648002f005c00140200001e0dbc0005551faa490fffd20
  | 3, 7 => 0xf93ffffd557ffffffa47ffffc90fffeaab81ffffd200ffc78e6666cccaa5db6bb556d5fb6bfffffafe7fffffcf3ffe1c66664ccd56892512aa4a8f7f88895547ebb6d7fff4807884444888005db6bb4024031cf3333334aaedb56d576a
  | 3, 8 => 0x1e39999b332a976daed55b55db500fe01f861681c0c303c0005000a0030c4381c18201b3480c38186210a09041013fb61ffffd7f03fffff581ffddb500fe01f861681c0c303d9b7fff8fff3ffebfdfffff804814147878067080e3038c
  | 3, 9 => 0xcfd5feafffff3fffc7ff9fff1e7f3f3e7eefdcf3b9f7e7481098183031182084428909bb683c38786618e391c30731e39999b332a976daed55b55db500fe01f861681c0c303f8403bbb555c0a24940005bf3ef3337e67f52ffb5dbab6f
  | 3, 10 => 0xfdb5fffffd7f3fffffe79ffa24aff01fe079e97e3f3cfc37ff7fefffffeffffbfff7ffffffbbb7775ffffffffff6a624bffe3d7ccfb8f771e7ee0f1cccdf99bd4bb6d76aadbfe487fff555c0ffffe9007fffffeaaa5551fffffffffd20
  | 3, 11 => 0x224aa1e3c3c0f38437187c61125f5f7ebfe79c71b8f3f7e3f02aabfffc0ffd21fe07fe4497c3c78799e71c6e3cf8c624bffe3d7ccea8b751e76e1125f0f1e1e67bd75baf3eb078e6eefdddea5db6bb557ffbb683c38786618e391c3073
  | 3, 12 => 0x224be9ebd3ecf38e371e7e75db500fe01f86bfa5d2c34bd9b7fff8fff3ffebfdfffff9ffc2aaa555007ffffff0120afcbebeffffcfffeb7fe7ffffffffa9ff47ffffffffffc1996fff8fdf3bfebfdf7dff9fffffffffffffffffffffff
  | 3, 13 => 0xffff5552aa8ffbdf7fbfe807ffffffffffff56dbedffb7ebf2fafbffff3fffadff9ffe7cf7e3e7c79defdf7fbefac020901020208930c26144800f1ccc8999054bb6d76aad8078e446688caa5db6bb5525576d417f82fe185a07030c5f
  | 3, 14 => 0x40155400000f000b4007800381faaa80007e005bc03f003fffd554aaa3fffffffffa413ff3777ffff57ffb5ffabff9fe1bbbffff03ffdaff81fffffffffffffffffffffffffc78e6666cccaa5db6bb556d4892bfc07f81e7a5f8fcf3f0
  | 3, 15 => 0x24a0002828cc000051e60067eaff57ffff9fffe3ffcffdc0fd5540003f002de01f80176d403f807e185a07030c0f5e39ff9b772abf6feed55fd0f7ccccdddd54bb6d7feada80002aab555c0000000005bee97ffea7f81ffa5fffcfff0
  | 4, 0 => 0xffffd5d3ab8ffffffffff940d1400cc01904bb2552824abfffffffffffffffffffffff1f95555fffe1ffe90ff0ffff921ff5154003ffffa401f847ef5557fffffffa43fffffffffffd4ffa3ffffffffffe04dbfc3c7d79fe71c6f7ff8c
  | 4, 1 => 0xf921fffd55703ffffa401ffb93faaa80147e005bc0ff003ffffffffffffab6df6ffdbffffeaaa5551fffffffffd20bb6be1ffc3fcf3de3f1e7c7a24aff01fe079e97e3f3cfc17af7fc4ff83efdbfbfdf7e04cb7e3c7c79def5f6fbefac
  | 4, 2 => 0xfffffff3ffcfffffffffffe7fffaaa95547fffffffff481897fd78f0f3fce3ddc7ff18449683c50799e71c6e3cd0c06de0002aa8fc00005bfe006edaaf0f5e1f9ebfe7f3c5cc892f878f0f33ce38dc79f18cdbfffc7ff9fff5fefffffc
  | 4, 3 => 0x7efffffbffefffeffffffff70e33332666ab44928955257e4d7fff555fcffffe91e7ff32400038006008e11080023224bebefd7fce28a351e76f8f1ccccd99954bb6d76aada91257f80ff03cf4bf1f9e7e11f81555fffe07fe90ff03ff
  | 4, 4 => 0xa142006400d040901008202b81faaa80007e005bc03f00078a2266ccc825d92bb416d4892bfc07f81e7a5f8fcf3f0d934141c003300514801801a24aff01fe079e97e3f3cfc01b02aa8fff00fe921fe07f809280005501e00000b4f000
  | 4, 5 => 0x5ebdff9bff2fbf6feff7dfd0248dd01fe051e96c3f28fc01b78000aaa3f000016ff8013ff3777ffff57ffb5ffabff1e39999b332a976daed55b570a13332626a3449288512551257f80ff03cf4bf1f9e7e00000000000002a490480120
  | 4, 6 => 0x99200a1c1430005008000298f1ccccd99954bb6d76aada800000000000054920900241f243fffaaae07ffff4803ff224be3e7c7dcf38e371e7ceb26bff31fe67bed7ebf7dfd3840111000000a2494000000892bf807f01e7a5f8fcf3e0
  | 4, 7 => 0x703f5550000fc00b7807e007c90fffeaab81ffffd200ffc892f878f0f338a28d479d19bb697d7afae610a291432dffdb5ff53fc0f3fffffe79f87cf3fffeeefabffffdb55ffd1255d80bb03cf4bf1f9e36176d403f807e185a07030c0f
  | 4, 8 => 0xddb41e1c3c330c71c8e18399125f5f7ebfe79c71b8f3f7f2407fab555c0ffff09007ff1f95555ffff9ffe90ffcfff224be1e3c3ccf7aeb75e7d6224aff01fe079e97e3f3cfc306101810304420410082023c38ccc81990ad124a255490
  | 4, 9 => 0x265b5142a28ef7afb7df6901125f0f1e1e67bd75baf3eb11257500ea03cf4bf1f9e64000000000000000000000000224b4142828cf7aeb75e6907ffffffffffffffffffffffc78e44448882a0924b2550003c72222444152edb5daa920
  | 4, 10 => 0x1effbbbfffffd76daffffffa24afa01f4079e97e3f3ce80892f87850f03ce38c861f18018c0001110a8000025540006de0002aa8fc00005bfe007ffffffffffffffffffffffffce7fffdddeafffffb557fffffffffffffffffffffffff
  | 4, 11 => 0xddb55412a80f3d7fcfe7890112550f0a1e06140180c3a30800787850500ce38c800719fb6bfffffafe7fffffcf3ffe1c66664ccd56892512aa4af0e33332666ab449289552576480787050c031c721000e7c38cccc999aad124a255495
  | 4, 12 => 0xaaad55700000000016f9125f0f1e1e679c71b8f3e327ce6eefdddeafff6bb557fec59fcfc79f9bf71cee7df9c60064440000540025002a001125f0f1e1e67bd75baf3eb01b60000aaa2a000016f5000cdbfffc7ff9fff5fefffffc
  | 4, 13 => 0xaaad55700000000016fc7e05557fff81ffa43fc0fffedfd57f00fff0b6de07f81f76d403f807e185a07030c0f5ebddd9bbb2fbf6feff7db5132dfcf1f9e771459acfbb31c0d55540003c002de01e0011f01555ffee07fe90fe03ff
  | 4, 14 => 0x44955402a80f3d2fc7e78900f1ccccd99954bb6d76aadab3f57fabffffcab6d16fe5bfffffffffffffd5b6fb7fedfe1c66664ccd56892512aa4ac4805556aab81ffa41200ffffce7fffdddeafffffb557fff243fffaaae07ffff4803ff
  | 4, 15 => 0xff21ffff77703ffffed01ff8d14cccc89904bb6d5282da80002aab555c0000000005bffffffea7fd1fd5b6fb7fed04495fe03fc0f3d2fc7e79f83125ffa1eb467fd7fbaf3fc0892d050a0a33debadd79a404497c3c78799ef5d6ebcfac
  | 5, 0 => 0xffff5552aa8fffffffffe90036f00015547e00002dff000892f878f0f33ce38dc79f1800000000000000000000000049400002803000000a18007ffffffffffff56dbedffb7fe487fff555c0ffffe9007fff243fffaaae07ffff4803ff
  | 5, 1 => 0x8fc0aaaffff03ff487f81fffc90fffeaab81ffffd200ffe3f02aabfffc0ffd21fe07fffa63fffeeaf47ffffd8a3ff1e399113220a976daed5590224aaa0154079e97e3f3c482ffefeffffffbfffefffdffec497ffc7af99ff5feebcffc
  | 5, 2 => 0xeb4bffefd7fcfffff75e7ffdc90fdfeaab81fffdd200ffc60e6666444aa5db6a9156d5f653fffeaef17ffffca8bfff921fffd55703bdf7a001effdb5ffffebfe7fffffaf3ffd9b2fff8fff33febfdff9ff8cdbffe87fd1ff71eef7ffd0
  | 5, 3 => 0xddb5fe13fc0f3d7fcfe79f87c90fffeaab81ffffd200ffc9b7f878faf3fce38defff19fffffffffffffffffffffff1e7b999b33aad76daedd7b51125a0a1414679c71b8f340078e6666cccaa5db6bb556d4cdbfffc7ff9fff5fefffffc
  | 5, 4 => 0x224bebefd7fcf7aeb75e7ffa24aaa0154079e97e3f3c4838719b9b373d5a24944aa9ae8002a80000007a5f8480120ffebfffffffcfffffffe7ffcffc888955455ffed7fea4801b78000aaa3f000016ff8003c73373e6e752edb5daab7b
  | 5, 5 => 0xcfd5feafffff3fffc7ff9ff8f5cddcdff955fb6d7faafe91257fa8ff53cf4bf1f9e7f8892bb807701e7a5f8fcf3604495f403e80f3d2fc7e79d07fffbbbb776ffffffffff6d40002aab555c0000000005bfcbaffccff9befb7fafdf7f5
  | 5, 6 => 0x1e399913320a976daed55b077e37777fffab5692add5b7c892fafbf5ff38a28d479dbe3c73333666552edb5daab6a4495fe03fc0f3d2fc7e79f847e05557fff81ffa43fc0fffe49ffff555d5ffffe90affe00000000000008410080020
  | 5, 7 => 0xffff5552aa8fffffffffe905db5f0ffe1fe716d1e8f3a3c78e6666cccaa5db6bb556d53ff3333777557ffb5ffab6a3e7bf9fbf3eee2cb3d9f767036000015540000002dc00022702aab777c0ffd20da07ff3ff3777ffff57ffb5ffabff
  | 5, 8 => 0x8fd8aaaffffabff487fd5ff9125a0a1414679c71b8f34019b7fff8fff3ffebfdfffff9df8ddddfffeaffedaff57ff81c02224ccd02890012804affffeeedddd7fffffffffdabffff754eea3fffffffffec044940280050185006030c00
  | 5, 9 => 0x66dfffe3ffcfffaff7ffffe0f1ccccd99954bb6d76aada840e44440002a54b6a9152403c72222444152edb5daa9204495fe03fc0f3d2fc7e79f87ffffffffffff56dbedffb7ea407afb555c0fffac9007fe449703c60791a7186c38f0c
  | 5, 10 => 0xf921fffd55703ffffa401ffb36ffff1ffe7ffd7fbfffff23f1aaabfffd5ffd21feaffe4497c3c78799e71c6e3cf8c3e3bd9db332ed76fbed77b50200440198000a9243600d811257f83ff0fcf4bf1f9e7e6bd7bff37fe5f5496db6fada
  | 5, 11 => 0x1e39b9bb736a976daed55f747e05557fff81ffa43fc0ffc000000000000000000000004497c3c78799c5146a3ce8c66dfffe3ffcfffaff7ffffe7ed0fffffeb81ffffff00ffd1257f80ff03cf4bf1f9e7e1ffffeaa7d51ffffffffffa0
  | 5, 12 => 0xbb6a01fc03f0c2d03818607fdb5faf9e1e67fffffaf3eb1c0e55540002a002de0150000dbc0005551f80000b7fc00fb6bffffd7fcfbdf7f1e7ef8f1ccccd99954bb6d76aada99b7fd78faf3fee3ddefff184cb7b287651def5f6fbef60
  | 5, 13 => 0x44955402a80f3d2fc7e7890224aff57febf9e97e3f3cffc092800000a03000000618011fa9555ffffe7fe90fff3ff0411f803f00e352f87c71f00f1fcccd9997ebb6d76bfda99b7fff8fff3ffebfdfffff9fffffea7fd1fffffffffff0
  | 5, 14 => 0xddb5fe1ffc3f285b4da7969d7e5f5f7fffe7fff5bff3ffd9b7fff8fff3ffebfdfffff80dbc0005551f80000b7fc00ffffffffffffeadb7dbff6feeda0f0e1e198638e470c1cffffd554aaa3fffffffffa41c38cccc999aad124a255495
  | 5, 15 => 0x26cbe1e3ebccffaeb7fe7d646c05557feb81ffa43f00ffe3d02aabfdfc0ffd21f607ffc38ccdd99bead124a25549f66dfffc3ff8fffaff7ffffc6eda0f0e1e198638e470c1ce3f02aabfffc0ffd21fe07fe892bfc07f81e7a5f8fcf3f0
  | 6, 0 => 0x66dfffe3ffcfffaff7ffffe5c9055feaab81ffa5d200fffedafffff5ff3ab6df479dbff7dccff99febd5a4f275c9f224bebe3d7ccf38e371e7ee224aff01fe079e97e3f3cfc3ffffffffffffffffffffffecdbfffdfffffff5feffffff
  | 6, 1 => 0xffffffffffffeadb7dbff6f9325f4f1f9e67bd75bef3fb2fdee67fccfeb5ff6fb75ede3450033006410480502080a727ff5f3c3cff38f7f1ffc61005a0a0000660051803300000000000000054920900241ffc3ffffffe07ffffff03ff
  | 6, 2 => 0xf921fffd55703ffffa401ffa24aee01dc079e97e3f3cd81892fd78f0f33febfdd79f587043f3f2a2c06fdf74803ee4495fe03fc0f3d2fc7e79f84f9cdddfbbbd5ffed76aaffeeda807c00f030b40e061819fffffffffffffffffffffff
  | 6, 3 => 0xbb6a01fc03f0c2d03818607a24aff57febf9e97e3f3cffd0007f80f5030f4bf1d187e0449682850519e71c6e3cd001e39999b332a976daed55b50f1ccccd99954bb6d76aadabe487fff555c0ffffe9007fe4db7f7c7ff9dff5f6ffeffc
  | 6, 4 => 0x66dfffe3ffcfffaff7ffffe0f1c888911054bb6d76aa48264800040000001402000001c38cccc999aad124a2554958fdeaaaffffffff487ffffffffffffffffffdefbfdfff7e3f02aabfffc0ffd21fe07fff243fffaaae07ffff4803ff
  | 6, 5 => 0xf921fffd55703ffffa401ff8f7f88895547ebb6d7fff482eda807f00fc30b40e06181e892bfc07f81e7a5f8fcf3f0f921fffd55703ffffa401ffd0a100320068204808041017e487fff555c0ffffe9007fe0000015802e00000000000f
  | 6, 6 => 0xbb6a01fc03f0c2d03818607ec90ffdeaab81ffff5200ffc892d050a0a33ce38dc79a019fabfd5ffffe7fff8fff3ff8900aaafd5703ff487401ffc5a05556abf81ffa412c0ffd1257f80ff03cf4bf1f9e7e0449403c0078185006030c0c
  | 6, 7 => 0xffffdddbbbafeadb7dbff250f7fcccdddd7ebb6d7fffdaaeda807f00fc30b40e06181e0001111222400000000024addb41e1c3c330c71c8e18398f1ccccd99954bb6d76aadabffffffffffffab6df6ffdbffffffffffffffffffffffff
  | 6, 8 => 0xaaad55700000000016f8f1ccccd99954bb6d76aada878e6eefdddea5db6bb557fea06828200006000290030008fc0aaaffff03ff487f81ff8f1ccccd99954bb6d76aadabe487d7c50500ffffe9007580001555aaae0000000002df
  | 6, 9 => 0xff39ffff777abffffed55ffa24aff01fe079c87a3d3cf4376d7f87ff0fcf5ff3f9e7e77ffc03fd57ff85a07b7fc0fffff5552aa8fffffffffe901f3dccfd99f56bf6df6ebdb89b2fad0ffa33febadff9fe04d9682855519ff5d6ffcd20
  | 6, 10 => 0x224be1efc3fcf38e371e7c78240f501fe061e9743f30fc11257fabff5fcf4bf1f9e7ffffc3ffffffe07ffffff03ff8b4000ac03f002d00018007ddb500ec01d061681c0c302bedaffff55fc3ffffe961ffe3d7b3337765f2edb5fefb6a
  | 6, 11 => 0x4481fe03fc003d2fc7e01f8000f00000007e0000003f003ffffffffffffab6df6ffdbe0dbc0005551f80000b7fc001eff999bbbafd76daffffb5336ffff1ffe7ffd7fbfffff018600008882a00001255000bc7bbb36665f2edfddafb6a
  | 6, 12 => 0x1e7b999bb3aed76dafdf7b570e33332666ab4492895525776d05040a00c75d72b862403c73232646152edb5daab28992000bc017000500800007f0e33332666ab4492895525478e6ee6ddcaa5db6bb557f44497c3c78799e71c6e3cf8c
  | 6, 13 => 0x9db4001c2833005008a18019125f0f1e1e679c71b8f3e33ffffffffffffab6df6ffdbee07eaaa0001f8016f00fc005ebddd9bbb2fbf6feff7db5000011122228000000000257fffd554aaa3fffffffffa404497c3c78799e71c6e3cf8c
  | 6, 14 => 0x152482400901125f5f7ebfe79c71b8f3f7e3f02aabfffc0ffd21fe07fe4497c3c78799c5146a3ce8cffff5552aa8fffffffffe9047e05557fff81ffa43fc0ffc78e6666cccaa5db6bb556d4cdbfffc7ff9fff5fefffffc
  | 6, 15 => 0x44955402a80f280b45a78001125f0f1e1e671451a8f3a3078e6666cccaa5db6bb556d5ffc3ffffffe055b6fb702dfffff5552aa8fffffffffe900f1cc8c991854bb6d76aaca11257fa2ff4bcf4bf1f9e7f51f81555fffe07fe90ff03ff
  | 7, 0 => 0x1e39999b332a976daed55b5224aff01fe079e97e3f3cfc23f02aabfffc0ffd21fe07fe3c73333666552edb5daab6affff5552aa8fffffffffe907fffaaa95547fffffffff483e487fff555c0ffffe9007fe892bfc07f81e7a5f8fcf3f0
  | 7, 1 => 0xffff5552aa8fffffffffe900f1ccccd99954bb6d76aadabfffd554aaa3fffffffffa403c73777eeef52edb5daabff8fd4aaaffff33ff487f99ffa24aff01fe079e97e3f3cfc0c0a8054000030000e001800b043ff32aa407edfd4803fa
  | 7, 2 => 0x8fc0aaaffff03ff487f81fff0e33332666ab449289552559b7fff8fff3ffebfdfffff9fffeabfd57ffffffffffd2f66dfffe3ffcfffaff7ffffe1365f5f1ffe675451adf3b717af7fc4ff83efdbfbfdf7e00001414282800000000028c
  | 7, 3 => 0xffff5552aa8fffffffffe90224aff01fe079e97e3f3cfc1021198033014a009048a121f243fffaaae07ffff4803ff8fc0aaaffff03ff487f81ffdff555fffff87ffa5ffc3fffffffffffffffab6df6ffdbe892bfc07f81e7a5f8fcf3f0
  | 7, 4 => 0x224be1e3c3ccf38e371e7c67c90eeec88901ffffd200dabe487fff555c0ffffe9007fe892bb807701e7a5f8fcf360265bf9e3f3cef38f379f7e63125aaa141467fd7fbaf34811047f80dd028f4bf1b147e0892be807d01e7a5f8fcf3a0
  | 7, 5 => 0xf921ffffd57c3fffff461ffcc90000e001800280400000fff87ffffffc0ffffffe07ffbb683830704618e391c30621e39999b332a976daed55b57ffffffffffff56dbedffb7f871991832315a24944aa908e07eaaa0001f8016f00fc00
  | 7, 6 => 0x4495fe03fc0f3d2fc7e79f80f1ccccd99954bb6d76aadab76d07870f0cc31c723860e71f81555fffe07fe90ff03fff92bfffd557cfffffa467ff8f1ccccd99954bb6d76aada9c0fd5540003f002de01f8011f81555fffe07fe90ff03ff
  | 7, 7 => 0x8fc0aaaffff03ff487f81ff8000000000000882010004000002a8055000000000005a1ffffbbb7775ffffffffff6ae1c66664ccd57db6d36aadaa24aff01fe079e97e3f3cfc078e6666cccaa5db6bb556d5c308ccc998aa5124a245095
  | 7, 8 => 0xcfd5feafffff3fffc7ff9ff8f1ccc8999054bb6d76aad82eda807f00fc30b40e06181e892bfc07f81e7a5f8fcf3f006de0002aa8fc00005bfe003815aaa800066005bc033001927ffd0ff03ff4bfdf9ffe000001418286000000000053
  | 7, 9 => 0x224b4142828cf38e371e6807f9cffffbbbd556dbe4aab7fffd7fffffffcfffffffe7ff76d447f88fe185a07030c9f000000000000000000000000f1ccccd99954bb6d76aadaa3f02aabfffc0ffd21fe07fe00000000000000000000000
  | 7, 10 => 0x74bf5550280fc00b78a7e0077effff7fffffffffbffffffffffffffffffab6df6ffdbff243fffaaae07ffff4803ff1e39999b332a976daed55b50000000000000a92412004801b78000aaa3f000016ff800e07eaaa0001f8016f00fc00
  | 7, 11 => 0xf921555000002adb780000072ebff33fe6fb44daad7db5776d05040a00c21452286000892bfc07f81e7a5f8fcf3f08fc0aaaffff03ff487f81ffffffaaa95547fffffffff481c0fd5540003f002de01f800cdbffbc7f79fff5feffffec
  | 7, 12 => 0x7e3fdddb332fd76ffed7fb5081c8888000540049402a000892f878f0f338a28d479d180000000000002a490480120224b6162c2ccf38e371e6c2236fff01ff47fe97e3ffffc11257f89ff17cf4bf1f9e7eac00c8880000a8004a005400
  | 7, 13 => 0xffe1fffffff03ffffff81ffddb500fe01f861681c0c303f76d07840f00c31c723860e04d97d7c7ff99ff5d6ffcffc8fc0aaaffff03ff487f81ff80005556aab8000000000b7d1257f80ff03cf4bf1f9e7e04d97d7c7ff99f71c6f7cfdc
  | 7, 14 => 0x336ffff1ffe7ffd7fbfffff11257f80ff03cf4bf1f9e7e1c38cccc999aad124a2554954495fe03fc0f3d2fc7e79f870e0333266681449289402551257f80ff03cf4bf1f9e7e03c73333666552edb5daab6a
  | 7, 15 => 0xfffffffffffffbdf7fbffef9f3decedd9d77bf7dfefbda8b92fa7afcfb3dfbadf79fdc3c7333366655269a5d2ab4a703f5550000fc00b7807e007ffffffffffff56dbedffb7c000000000000549209002403d7b333676572edb5debb6a
  | 8, 0 => 0x1e39f99bf32eb76fafd75f50708cc4599950bb6c36a8dabffffd7cfaf3fef7dfefff183d737737fe557edb5feabfa469dff83ff0fbf2fe7f7dfc57e5f5f7fffe7fff5bff3ffebf2fafbffff3ab68d6f9dbffffffbf7f7dffffffffffee
  | 8, 1 => 0xbffbfbfffffeffffbfff7ffe7eaff01ff479fffe3ffcfc01046600cc02800241214480c92bffc7fa9e7f5fefcf3fc3e39f9fb736ab7efbed55f77ffcfffffffd5ffffffeafffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffe3f07aabffff0fffa1ff87fffffffffffffffffffffffff0480aa03fc00280005a01687ffffffffffffffffffffffc70c06060c088118623040c5fffffffffffffffffffffff
  | 8, 3 => 0x9ff9999bbbaabffdaffd5b57f9caaa911055fffff6aa4823f02aabfffc0ef501ee07bf1f93575ffff17ff94ff8bff0e40a8abf3e037e487d81f77fffffffffffffffffffffffffffffffffffffffffffffffe73bbb666557ffffdaab6a
  | 8, 4 => 0x46d5fea3ffcf3fafc7ff9fe7fffffffffffffffffffffffffffff6ffebfffffffffff5fffffffffffffffffffffff0e00888b33200240049012547e04445ddd01ffa43fc0dabffffffffffffef7dfefffbf9faaa805551e7fff8fff120
  | 8, 5 => 0xafcbebeffffcfbde37be7ef8f3cdcddf9f55bf6d7eeafbbfef7fffffdfeffffffdf7ffffffebe7d79ffffffffffacffffffffffffffffffffffffffffffffffffffffffffffc3826262ccca25db29b516d55f9682855519fffd6ffcd20
  | 8, 6 => 0xfffffffffffffbdf7fbffeffffffffffffffdefbfdfff7e36002830f0c031c203800e75f83d7dfffe07ffd6ff03ff0e80aa8bff203f6487f01fd47e05051f5e01ffa43fc0eb3ffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 7 => 0xfffff5f3ebcffffffffffd6274aff45ff979fb7e3fbcfebffffffffffffffffffffffffffffffffffffffffffffffff7bfffff7feffffffdf7fffffffffffffffffffffffffd12507800f00c308703860e11f815407fd007fe90ff03f0
  | 8, 8 => 0x4001fe015400280b40001681f3dfcfdf9f779e79fcfbf3b3f07fabfffc0ffff1fe07ff1fa3755ffff47ffb0ffa3ffdffdffbfffffbfffefffdfffffffaf9f5e7f56dbedffa323f00000aaa00ab4016e00015f97c3c7d799fffd6ffcfac
  | 8, 9 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fe4444aaa2afff6bff5240bc73ff36ee557edfddaabfa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 93 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 93 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1101 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1101 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1101 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1101 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 11 0) :: stateWiresD n (ids >>> 11)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 11 0) :: stateWiresS n (ids >>> 11)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 2
  | 7 => 197
  | 8 => 96
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xcdb17b8857f8fe93
  | 7, 0 => 0x508cb8124f794c924f29e0d14f10b6a24d599d444bf172314be2eb4c48fd50b6487a7262471f02be45d2f3dc44b8afa143c02be143865724411cef863fa462ac3e06d4c33d459d153c5a87423b4aeb91398723eb34169700341521d83338a5e132dee43232607e9c30fdb59830cc821c2fdd181c2dc2dfc42d3c4e342cb24ee02ba14e5f2ae324b128d8faf328982372285584aa27b71d742616ccf425b09a1425302d0b24e08d7223d66c012133f6281f88a60e1f370ef21c9b82401a09af0b16f443d116d9da4613a9910b11ed677b0c7697f70beae6200b3b99760ae507220ac65b25070298d90508f76c0488472a039d8bc802dd72760285c8da01ed5366
  | 7, 1 => 0xa84c7657a7d3d57ba70b3beaa6daaecca49e2640a46037bda257c8cfa00a0aa49e2fbb6999cf7a309845fb439751a6df973c8cc796dbb83896d95f659066cae39045dc38901edd428f2bb52c8f0439188cd699228c5bedf68a206f61887a3a628538221a82bdd06b7f34ac6f7f16c98d7d6d98b07c7c8b577c35fc257b694c667a7d515179f6d0847966c62c78273e6276e2be9a744b2fc6740f8717739dd0d771b922287168e6706b56c2126a77f3216a7398016770f19466dbb401640b0b2163e67dd563e0daa363a8c23d5e5c04565d8b50955b4549cd5b2597be5aa9b19958e63e3956027e2f55601229545d04a753877f1851b27c0b5123498050d3f889
  | 7, 2 => 0xf88b93dff72cb833f6bc8ae0f5aa601df53ae9b1f43eadc1f3670c41f323f456f29d48ebf0a61e59efc8a02fef5b5754ef01d871eda1b045eda046ceeb7fe106eab87239e74e6f55e5fdd998e59e1bbbe11b01c6e0183b01dfd6128edf1e4874df005d97debbf3e3ddac1979dd85be9cdc2f9540db38df51d5f63ab4d53a5323d16685c9cdb5eb8acd12eb77cc76e58bc9c41893c946e21fc4a68e92c3de79fcc120a13bc11c134cbe1b4ed0bd3559e1bc6a13d8ba389469b7539b0ab601938fb5c738d6b5c72fceb44b4698b3ab4462b398956eb34a013ab2d3af00b28eac9cb288bb04ae88d311ae42d19aada54cd5ac013418aaa477dfaa2adcf2a9430d46
  | 7, 3 => 0xff17005dfe2600bafba17b77fb43ca00fa643158
  | 8, 0 => 0xb2f317fab074c118aa179779a390573e9f1e214a9ea809f79d88b8ae9c2db8489a2e810c95cf9faa95a5e40293ed392e92e93b1e8ed83cbc8dbb17a38d6ad0bf878bfb7783f51b858162dfe37e6dab6a7d7af2fe77e7dc9d769239d874c2d76b74b531aa73f5bfea6be756ea6a43e06661ea5a3f5985c23757071c3855ca6f1f4ca88dbe4b68370a493fdda94732c7a146710d2045189047412705513f2081f13ebff62d3d4653de3cecc752378e462f343d60ba2f2a7858264ef7d723ba19b02337f35b1795e8971207000811f56dd8113370610fccaf800f3fa5900ebc67fb0dd52f760c0d30c8089092cb0833f081074f616d04d9263802aad2c502364b0c
  | 8, 1 => 0xff4ee851fbb07c3ffad91c3efa8ae9a3f9cf5244f98822def60d202bf4062968f3481209f11ca230f0ec9208ed407379eb937f53e682d354dd4e61d9d85ec19bd3803890d2cc32a8d12c9509cfa4eee7cd087d4bcbf8a2e1cad798a1c7b2b977c28895cfc23db30dc11ea7c2bf932072bd803bb0bb57e24fb8d96746b87c35b6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | 7, 2 => 0x0
  | 7, 3 => 0x0
  | 7, 4 => 0x0
  | 7, 5 => 0x0
  | 7, 6 => 0x0
  | 8, 0 => 0x0
  | 8, 1 => 0x0
  | 8, 2 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 161 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 161 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1073 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 1072 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1073 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))) (range_split (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448)) (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528)))))) (range_split (range_split (range_split (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656))) (range_split (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800))))) (range_split (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)) (range_split (range_split z6_880 z6_896) (range_split z6_912 z6_928))) (range_split (range_split (range_split z6_944 z6_960) (range_split z6_976 z6_992)) (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072)))))))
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
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2832 : ∀ i, 2832 ≤ i → i < 2848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2848 : ∀ i, 2848 ≤ i → i < 2864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2864 : ∀ i, 2864 ≤ i → i < 2880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2880 : ∀ i, 2880 ≤ i → i < 2896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2896 : ∀ i, 2896 ≤ i → i < 2912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2912 : ∀ i, 2912 ≤ i → i < 2928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2928 : ∀ i, 2928 ≤ i → i < 2944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2944 : ∀ i, 2944 ≤ i → i < 2960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2960 : ∀ i, 2960 ≤ i → i < 2976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2976 : ∀ i, 2976 ≤ i → i < 2992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2992 : ∀ i, 2992 ≤ i → i < 3008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3008 : ∀ i, 3008 ≤ i → i < 3024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3024 : ∀ i, 3024 ≤ i → i < 3040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3040 : ∀ i, 3040 ≤ i → i < 3056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3056 : ∀ i, 3056 ≤ i → i < 3072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3072 : ∀ i, 3072 ≤ i → i < 3088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3088 : ∀ i, 3088 ≤ i → i < 3104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3104 : ∀ i, 3104 ≤ i → i < 3120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3120 : ∀ i, 3120 ≤ i → i < 3136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3136 : ∀ i, 3136 ≤ i → i < 3152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3152 : ∀ i, 3152 ≤ i → i < 3168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3168 : ∀ i, 3168 ≤ i → i < 3184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3184 : ∀ i, 3184 ≤ i → i < 3200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3200 : ∀ i, 3200 ≤ i → i < 3216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3216 : ∀ i, 3216 ≤ i → i < 3232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3232 : ∀ i, 3232 ≤ i → i < 3248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3248 : ∀ i, 3248 ≤ i → i < 3264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3264 : ∀ i, 3264 ≤ i → i < 3280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3280 : ∀ i, 3280 ≤ i → i < 3296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3296 : ∀ i, 3296 ≤ i → i < 3312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3312 : ∀ i, 3312 ≤ i → i < 3328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3328 : ∀ i, 3328 ≤ i → i < 3344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3344 : ∀ i, 3344 ≤ i → i < 3360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3360 : ∀ i, 3360 ≤ i → i < 3376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3376 : ∀ i, 3376 ≤ i → i < 3392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3392 : ∀ i, 3392 ≤ i → i < 3408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3408 : ∀ i, 3408 ≤ i → i < 3424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3424 : ∀ i, 3424 ≤ i → i < 3440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3440 : ∀ i, 3440 ≤ i → i < 3455 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 3440 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 3455 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)))) (range_split (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736))) (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848)))))) (range_split (range_split (range_split (range_split (range_split z7_864 (range_split z7_880 z7_896)) (range_split z7_912 (range_split z7_928 z7_944))) (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)))) (range_split (range_split (range_split z7_1072 (range_split z7_1088 z7_1104)) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 (range_split z7_1200 z7_1216)) (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280))))) (range_split (range_split (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split z7_1344 (range_split z7_1360 z7_1376))) (range_split (range_split z7_1392 (range_split z7_1408 z7_1424)) (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)))) (range_split (range_split (range_split z7_1504 (range_split z7_1520 z7_1536)) (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600))) (range_split (range_split z7_1616 (range_split z7_1632 z7_1648)) (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 z7_1712))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1728 (range_split z7_1744 z7_1760)) (range_split z7_1776 (range_split z7_1792 z7_1808))) (range_split (range_split z7_1824 (range_split z7_1840 z7_1856)) (range_split (range_split z7_1872 z7_1888) (range_split z7_1904 z7_1920)))) (range_split (range_split (range_split z7_1936 (range_split z7_1952 z7_1968)) (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 z7_2032))) (range_split (range_split z7_2048 (range_split z7_2064 z7_2080)) (range_split (range_split z7_2096 z7_2112) (range_split z7_2128 z7_2144))))) (range_split (range_split (range_split (range_split z7_2160 (range_split z7_2176 z7_2192)) (range_split z7_2208 (range_split z7_2224 z7_2240))) (range_split (range_split z7_2256 (range_split z7_2272 z7_2288)) (range_split (range_split z7_2304 z7_2320) (range_split z7_2336 z7_2352)))) (range_split (range_split (range_split z7_2368 (range_split z7_2384 z7_2400)) (range_split (range_split z7_2416 z7_2432) (range_split z7_2448 z7_2464))) (range_split (range_split z7_2480 (range_split z7_2496 z7_2512)) (range_split (range_split z7_2528 z7_2544) (range_split z7_2560 z7_2576)))))) (range_split (range_split (range_split (range_split (range_split z7_2592 (range_split z7_2608 z7_2624)) (range_split z7_2640 (range_split z7_2656 z7_2672))) (range_split (range_split z7_2688 (range_split z7_2704 z7_2720)) (range_split (range_split z7_2736 z7_2752) (range_split z7_2768 z7_2784)))) (range_split (range_split (range_split z7_2800 (range_split z7_2816 z7_2832)) (range_split (range_split z7_2848 z7_2864) (range_split z7_2880 z7_2896))) (range_split (range_split z7_2912 (range_split z7_2928 z7_2944)) (range_split (range_split z7_2960 z7_2976) (range_split z7_2992 z7_3008))))) (range_split (range_split (range_split (range_split z7_3024 (range_split z7_3040 z7_3056)) (range_split z7_3072 (range_split z7_3088 z7_3104))) (range_split (range_split z7_3120 (range_split z7_3136 z7_3152)) (range_split (range_split z7_3168 z7_3184) (range_split z7_3200 z7_3216)))) (range_split (range_split (range_split z7_3232 (range_split z7_3248 z7_3264)) (range_split (range_split z7_3280 z7_3296) (range_split z7_3312 z7_3328))) (range_split (range_split z7_3344 (range_split z7_3360 z7_3376)) (range_split (range_split z7_3392 z7_3408) (range_split z7_3424 z7_3440))))))))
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
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1552 : ∀ i, 1552 ≤ i → i < 1553 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 1552 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1553 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368))))) (range_split (range_split (range_split (range_split z8_384 (range_split z8_400 z8_416)) (range_split z8_432 (range_split z8_448 z8_464))) (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split z8_528 (range_split z8_544 z8_560)))) (range_split (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))) (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)))))) (range_split (range_split (range_split (range_split (range_split z8_784 (range_split z8_800 z8_816)) (range_split z8_832 (range_split z8_848 z8_864))) (range_split (range_split z8_880 (range_split z8_896 z8_912)) (range_split z8_928 (range_split z8_944 z8_960)))) (range_split (range_split (range_split z8_976 (range_split z8_992 z8_1008)) (range_split z8_1024 (range_split z8_1040 z8_1056))) (range_split (range_split z8_1072 (range_split z8_1088 z8_1104)) (range_split z8_1120 (range_split z8_1136 z8_1152))))) (range_split (range_split (range_split (range_split z8_1168 (range_split z8_1184 z8_1200)) (range_split z8_1216 (range_split z8_1232 z8_1248))) (range_split (range_split z8_1264 (range_split z8_1280 z8_1296)) (range_split z8_1312 (range_split z8_1328 z8_1344)))) (range_split (range_split (range_split z8_1360 (range_split z8_1376 z8_1392)) (range_split z8_1408 (range_split z8_1424 z8_1440))) (range_split (range_split z8_1456 (range_split z8_1472 z8_1488)) (range_split (range_split z8_1504 z8_1520) (range_split z8_1536 z8_1552)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 64 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340277113538857145139649662290396971008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102120__k11_aux

theorem PEqualNP.Outside.V_meta_102120__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277113538857145139649662290396971008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277113538857145139649662290396971008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102120__k11_aux.upper, PEqualNP.Outside.V_meta_102120__k11_aux.lower⟩
