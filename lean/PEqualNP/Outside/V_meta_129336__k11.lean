import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129336__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xbbccbbccbbccbbccbbccbbccbbccbbccbbccbbccbbccbbccbbccbbccbbccbbcc
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fcf3fc
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xfbfcfbfcfbfcfbfcfbfcfbfcfbfcfbfcfbfcfbfcfbfcfbfcfbfcfbfcfbfcfbfc
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x33ccbbcc33ccbbcc33ccbbcc33ccbbcc33ccbbcc33ccbbcc33ccbbcc33ccbbcc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x73dcfbfc73dcfbfc73dcfbfc73dcfbfc73dcfbfc73dcfbfc73dcfbfc73dcfbfc
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x5050fafa73dcfbfc5050fafa73dcfbfc5050fafa73dcfbfc5050fafa73dcfbfc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (10, 2), (10, 8), (10, 11)]
def r1sG : List Nat := [0, 0, 1, 1, 10, 10, 10]
def r2sG : List Nat := [2, 8, 3, 9, 2, 8, 11]
def mpG : Nat := 0x7f
def pool6G : List Nat := [11038233854466]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x68659dd021e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa00505c0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4e9a70d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x73e1c060f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2433abaa62a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

namespace S_14
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (0, 8), (10, 2), (10, 8), (10, 14)]
def r1sG : List Nat := [0, 0, 0, 10, 10, 10]
def r2sG : List Nat := [2, 4, 8, 2, 8, 14]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11038233854466]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x61f8bd7622eb90ac1d70052f0e657dcb
  | 4, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x282d454aa0141422220055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x669b88da26883
  | 4, 0, 0 => 0xd13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff8e00e07
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x76bd22a4b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_14 == dom_14) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 5 := S_14.noCircuit

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 10, 11)] (by decide +kernel) (by decide +kernel) low_14

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (10, 2), (10, 8), (10, 11), (27, 11), (16, 18), (16, 24), (17, 19), (17, 25), (26, 18), (27, 19), (26, 24), (27, 25)]
def r1sG : List Nat := [0, 0, 1, 1, 10, 10, 10, 27, 16, 16, 17, 17, 26, 27, 26, 27]
def r2sG : List Nat := [2, 8, 3, 9, 2, 8, 11, 11, 18, 24, 19, 25, 18, 19, 24, 25]
def mpG : Nat := 0xffff
def pool6G : List Nat := [29803231183362]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 17
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x402e3d55
  | 3, 0 => 0x58cf5d015408d364457f766a0c54c8ce
  | 4, 0 => 0xf2d74eeacb9141e8c4171feec0100ed196a2f66586753f206856b45665f1de715854dc5a53f91fdd37f3d1dc3734731c336c73a72265cf4c21e530410d9cccbc04c059f7
  | 5, 0 => 0xc0b3abc77ca810b76a603d986a5fbd6e551e2d114dec4760256ff9442543baa605d02eb9
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f050ff0f05053030303f000500f0f0404c0c0c0cf000f00c0c040c
  | 0, 1 => 0xf0a0f0a8000800a000a008080808f0f0000a080a08f0f0303a0a0a0a
  | 0, 2 => 0xf000f7070707a0f0a0f50505055000500b0b0b0bf0c0f0cc000c00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x202
  | 3, 0, 0 => 0x384466094c24118c223
  | 4, 0, 0 => 0x5a0b745845643045445845545868545845344850545864545c60843044845bc4d45844e4585a545858545844a4484484
  | 4, 0, 1 => 0x18223
  | 5, 0, 0 => 0x5844c458448baac2245140b122e8b8844855845042ade112140b08a88b0890c5
  | 6, 0, 0 => 0x584484
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffff30f0ff0f0fff0f0f0f0f0f0f0
  | 0, 1 => 0xfcfca080a080a080ff80a080ff8fac8c
  | 0, 2 => 0xf0f5f7faf8f53735070af8ff0f0f0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff37ff33ca2aca22ff1135d5caea3515
  | 0, 1 => 0xeeee00c088c824c4ff00acccff2aaccc
  | 0, 2 => 0x3515db3bbddd53334222eeeeffff00c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 20
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe059dfcc
  | 4, 0 => 0xfa4f3b19d8d7dd0cc1bc9e2a9d277db198f872c683be0b9f68e3f39f5edf49f85d2c8f4b5bf2a61a5b72070f53cebf253ea208d737f4917d250164eb205d852e1935ddc71051d0e406d8a0f2051e18b6
  | 5, 0 => 0xe0c836d4dfc18511d6c30d039d277db19babb3e27ce430df5ca6efbe39a0613537e5d8f91a9db4f6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x401000210006100801000a10000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xa2084caa88d0089
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (0, 8), (1, 3), (1, 5), (1, 9), (10, 2), (21, 5), (10, 8), (10, 11), (10, 14), (27, 11), (31, 15), (16, 18), (16, 20), (16, 24), (17, 19), (17, 25), (26, 18), (27, 19), (21, 20), (21, 23), (21, 29), (31, 23), (26, 24), (27, 25), (26, 30), (31, 29), (31, 30)]
def r1sG : List Nat := [0, 0, 0, 1, 1, 1, 10, 21, 10, 10, 10, 27, 31, 16, 16, 16, 17, 17, 26, 27, 21, 21, 21, 31, 26, 27, 26, 31, 31]
def r2sG : List Nat := [2, 4, 8, 3, 5, 9, 2, 5, 8, 11, 14, 11, 15, 18, 20, 24, 19, 25, 18, 19, 20, 23, 29, 23, 24, 25, 30, 29, 30]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [1233009181707]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 5
  | 4 => 48
  | 5 => 458
  | 6 => 825
  | 7 => 236
  | 8 => 20
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc3667fb97cf47655692dfe9c2dfdb22427a02176
  | 4, 0 => 0xfb7b197cf14660daeb80c4a4e361cc8dcd8eeac5c54f7df2c14e09dabd5eeb63b080cf87a46b72bca0b62ef59f44b1269e72276295d3ddb69100ceb39080c11284c8ca087db290d775d64faa6e4906af6cd2b5d363ffe0f65c262b9159b47eb658d6d535567b1d0e55f285615385802e4eaa85d94db4a76e4c46646c46b24b7141fd3dd23600cb2133305d5e30b997d02f666ba22be810502bc24c2524551b152171f4791afa51f118a94309185eeef513f755f40f01de670c23cb4f0ae09bbb
  | 5, 0 => 0xfac38920ee267ec0eac3e2f0e80a1630e1ea9de0df3d2f60d13631a0cfc36010c877bd20c776f4e0c762ca60c71fe630c5feb820c23cb4f0c1f6f140b771cb40af0a3410a094c25096dcc710954ddba08f047f808e6724208dde0f008d474f308bfc5aa0837c05a0818bbb607cba13906a67d730694f29c068cadb70631c83505750e7b0559590b05327cfa04fde83704f2ba72049158c4048885e0046053a40458451c0448cf9603c4dff3038bc538031d95f802ef8baf02d39cd502be96c3028d8dc90236be15020f93d6020124d101f1297d01c0babd01b33a7201426d0f011ba5b500d87b1100bdace70096ee8e008e17c60070dbec005412270007d0df
  | 5, 1 => 0x273377722684bf6e266ec1ed25e942c725a9d8712518ef6924fe987124855d50247a556024730e4123cb8e63236f34fe231f1c6122f80891229add2f222a1c3221ea65e821bf5eb721973423217d168a213693212011e017200d9b28200309f51f277f351dd1b43a1d9e8ce81c39a4df1ba705991b6d83361b40054f1b1a41b01b08513e1abfaf4b1a85f48e1a2f86931a1fd7d419e0f13419a3217d19985ebc1992a77e19916f6c19878f091961e49318f598351857f4bb1808b74c17d2b7f717a0f9cb173d4bca17371abf1717da861708ca3b16ac27f015dd277515a603541522d70d14bac4e513c71fb313844ef411ce068a10eda8e310b92cc110a60fa2
  | 5, 2 => 0x42a4b3f941996d3540691c3b402fd2713f7a8c043f6ecf663f6496473ee297bb3e8d0a053e09c2973de7e5423d50382a3c5b39773c53fa2e3c2a437a3ada12323ad1fd473a521e1339257ddc3903753d3900b60838bc53ca389669513844b75636eb50693610e05d35ce724935814d793547be873458516334458bac34231f8b33ca4fb03348542733474b4531c8fb2331b04dc530eff11d30a567dd2fd8f48d2fc60f8f2f698a132f6879122eb153112e67ab962db9676b2da6da522d481e962cab07512ca7ac082bf417592bc040302ba6ba9a2b59610d2abca5122a4f71142a4582242995970e297e7a7c292368472838448d28066cdc27b9bfe1278d35fe
  | 5, 3 => 0x5e0bbb295d5a9e865d3217945cf12d0f5c9f85905c8c76f75a9791bc5a12d3bc599cd06458dbdd6458a222a75899c28e580ab8e4567b1d0e56771e025674c9ae5673ef07561191a954b6fc805497ea325411a1c353f9558e52a6443d5257be55523039ba51b43aa7516387a1515914d65131d99550965d2b506e4ced4fc7e1b54f805c0c4f53af014f34ca144ec452474e6d6a054e6509ec4e1779874dfd08c74dd2f37e4d1baf934be291444b7e4e464b483bcd4b2bc1474a65f0e64a25def64938d71c485ed61a484707f547c46cc847a92ab546c07aba45fcce5945cbf420459faa6b454761ae44f38a69449d805344062f6b43a9872d4393fe124344a080
  | 5, 4 => 0x7df200e27dbee1377d2a659e7cd85f3e7b84b6357a962b317a327a35798911697928b96e78c0bb9578798831782f9148782f39027826661e76d75cf976c8837776717d13765c770176080163746fc62373baf77f73b8e48772fe772c72a3a69c718c9959707228636ec195f66e88144c6e7489186e44cf8f6d9720886d8d43ef6d8218fb6d815a236cfec8766ca2a4576c1935136b0137bc6980131968e9d21f68c651b6684073cb68249c1467597d366723d7496617052865c6e9d2656f67286566696564a2ebb563ffe0f663ec75bd6392779662a8f91c62868bef617f65386130f36160b08a9a606e1a6b60464a4b5ff5046c5e8e78165e2e0e305e1ba129
  | 5, 5 => 0x9f99c5c59f5e206e9df338b79ba44d1a9abfa8a099d0d92f99c5a1299946ed0b983c50bb9831b6db9810ee7f97e0aebe97b715b5977a45289765405e9712289c9695702095650d23951e9e1c9485ab3e93618f09929cf22f92945025922dcfdc911e6ee48fcfda2d8f1956e88e944d0e8e7f07338e155a348d2f4faa8d1575518bd96af48b8f48c58ae9e57a8aaf98578a25fd7089ade5058980f73e8937488d889d2b2c88934ac9884b20b287f9173a87b14a338733f0a38715376086ff8bef853d28da8515425e8509121984e8e33583d4c637833ef0f582a258a7827d21b8826c9b3881bc8a1c81a4b252815a90238011c4ac7f4f38d57eb804577ea9f61c
  | 5, 6 => 0xf0bacec3efa2e936edc670d8ed6b4c07e9140821e8fefd24e2b110a4dfda0ea0d7e06e08d7aa5b8fd5327dc7d33acc35d0d34ef0cfda4989cfa44fc1cd1cb5cfccb38181cb1bf2eac9061393c8cff746c79beb4ac789e1c2c74b698ec552da75c2943f81c28f75a7c25370ecbf28b8cbbe03d124bb98a9d8ba0e9a90b92913eeb7fb9aadb701cabeb52638ecb471544cb41be927b39b070db2e8228cb16e72dcafb49372af813c23aeb09810ae8e567cae4c85aaae0d740dadd4143bac680d0aac6529b7ac556178ac124afeab87eba6aa84bddfa92030d5a827f159a6d5b928a6272335a5ed1d4fa5be058ea4599ddaa2c62570a1dc0180a1aefdcaa0fb6de8
  | 5, 7 => 0xffbc565cfd96e897fb7b197cfa9bc0d3f9b4d7f1f87b54d5f5ae2197f33f65f6f333b5c6f27cdb11
  | 6, 0 => 0xb67b78a0b4b2d6b0b0c15de0ae321810ac1b0090a921cc00a5a15d80a2eeead0a09a33009f7608009c96b1c09c39a7808e4a38308beeedb087b0db0086a275f086945a30826554407cc48f30736c062071a56d2070c614a06f84af306efd96a06c2d02506903c1806851869064c3f490642b826063becaa06345db5063034fb0626599c061a19760608a86305df0b8505855a800517f4bd0510ad9e04efebed04e68f9104987103048f49570470d53b042dd5da040cdda203ec173b03e93b6503d827db036c93cc0364a72a0360022503397cbb02d39cd5021ab5e7019d2ee6011fc83800dfd25500b2a1590080bcb5005eefe6005ec4230033471e00123c0f
  | 6, 1 => 0x16e0048016ac27f0167f9671166c11a615fd83de15b6393315b4877f15982d791523aed814f56a8b14ef78f114e32b0914b338b41463a74f1434b78c14334030140e0a9d1406f3c513f7c29313f099291359a394133c9b871337f34113195c251308d61612fd38ce12a81bdc129dfe451286439111b0f688118a288b116b7904114b02f710f82fb010e5309510d02a8710a60fa2108c470f107afb551070a54c105287fc100729700fe263470f4735f20f265e1d0f14f6730f0a69570f054af30edcab7f0eb8ff550ea5cec30df4d7b40ddb4a700dc07dda0d85a96a0d02b7ca0c7ccec40c6790470c6562000c5fb18f0c57b3560c3ac9150bb158970b771cb4
  | 6, 2 => 0x215f04ed2150dd972106bb982067d9ec2011e0171ff445431fa0c2631f8d22171f578faf1f33bf081f3338981eed030f1ec6da201ea46e541e69702e1e3bac671e3a39141dedd7871d85073f1d6c0d851d65457d1d39514a1cc7e2d71cb457561cb304fc1ca642361c5b69bd1bb5ea671b9dc5711b8e33141b8933b41b6f9ca41b6957791b578f6c1b55d9db1b2261851ae9aed11ae4c97a1ae126f51a6733301a189c761a017b3719f7eb2f19ed672319e0f134197e4e85197366b719484dc01921524b19142d2018d0821b189da5cf18906699182944d4180a22d318035a5517c8e0ef1792c8a71782da56175b5c7a1754499017371abf171bb45e1711b819
  | 6, 3 => 0x2f2115aa2eb642ba2eb518e42e9aa8242e9a8ca62e440af22e3ae20c2e322e792e2fcfe22e099d422db94ef02ce584b82cbd205c2c9a21ca2c59bebe2bf1e0f12ba71cdc2b9b68322b8bef982b2b60922b0390432ae9b5832aa85f2e2a43f0fc29d57b05298956a0297ffbfb28fc757728fb92c228c7924328ae69ed289e87ba283a925228066cdc2806214e27e4231227d05d1227b9bfe12793b1cc267c5f24264f9a5c262f66e025c81e4f25b71e3c258c480e2588c2602554d964254f218d251e677324a7418924818a182480604224236c58241cb7b22404385c236f827522ebff2922de71be22b7764922841da8221a68b121f5cb9a21ed4c0f21ed36e9
  | 6, 4 => 0x3bb685e83b6583fa3b49ff043b3db3a93b1c905e3b0cbf523b0b22843b0397a63ab780923ab073193a63d3bb3a3a6fc13a33b4c03a16aeeb395462873938a8d5391cb61638de4f3738c0c70e38b3dff538acc755389741f4388d54ec38584ab238386ec03830ff1d376c07f43764d5a93758a0b837540943370d18fe36b25424366445e4362c6c3635a803f934d8e96534b5192234650026341abc9533f4c7a733ca4fb033bf1dea338293e13343e39a330e5f4c32fc675632d3405c3287c029321cf2b23214d03d31f6b43331bba533316d73a83100485330b117c630a9151d3084056f301dfb693005b71f2fd269712fc33e692f9634912f7e16752f61f1a4
  | 6, 5 => 0x487befc24875d3e0482544d747fe76da47fac99a47f71c9347f5801447e10dae477f83b9476b2bcf470d064d46f2fd0b460b69b646082ffa45f2577145bdca25457eb7a6454fe98a454c0a1544f637be44ce56ea449d805344648fab4436478f441f3da1441e8c2943f9f7b943f9deaf42dbae2f42a4b3f9428d035441f4650f41a0af6741754953414e29f74141d1a0413d8cb140e70cc64047e86d3ff7a8783fa373bf3f646de23f2c17733f1d5b413eb6e9ca3eb4bd733e8d0a053e6852dc3e4f75373e0a62d93df3d68c3dcfb6f13da4bff73d6c7c5d3d3d24ed3d36732d3d0117cb3cbda1333ca4834a3c51ab543c27e7bf3c22e08b3bfb0d3c3be893a8
  | 6, 6 => 0x58dbdd6458c905b058c4057b58a222a7588eb7005861853857a841e2573d80645731a6be56bc079355eb8e7d55e50f0855dd411155ac9802557cb20b54ede4075497ea325493a54353fd9cbd53f9558e53c34f715382dcac536cb13752f8ecac52dfe35152a2fa96528be3cb5261157c522a38b65221ae8b520dd23551b5d468511b88ee50c9518450143d2f4f887b6f4ef893024ee958f44e1779874e0d99244dd79d914da435f84d9f0dca4d2fc3374d23afea4d0a25b34d08c7c24c9f68ef4c8ec1674c7b51494bf12aa94bed142d4bb056664b6e0de54b64397b4af7a11e4af656f14aa78e7f4a8ba5e14a63319049f33c6049e6bdb948fa91e0489414b8
  | 6, 7 => 0x67b2d6bd67b21269679d2b4c66f5d4c3669ada5866918b2f65fb51eb65868292656063076554e91f654f3c7a64a41e31645b2caa63f4c9f4631ac11562e5620762737b4f623f718661b713b6616ac5b361534b9061432a77612db62360a495d360991464609487d0606420b160464a4b6016cbc05fecd8325fb16aad5fa977605fa419185f4795795f3ff98c5f2e69495f23aa925f1877cf5ef024185ec37a3c5e434cd05e2e0e305e10735c5db722105dac05365d0363f15cf6f3ef5cc09c6d5c8c76f75c56672d5be8f3495bb39c3c5b47b65b5b0dfa335a5f8ec35a30a7915a288e6659ab6db5596861d9595e5af2594c5df25927199f5920724f58ef21d3
  | 6, 8 => 0x7a17d19e79deb1d779d9cce8797d9340791d512a78cf563878ae8ddc78a0409e787e4e1b78171e5777330f7d770aa11377002b5076e8c13776c323a6768cc5007617c20e752947177521e344747db29373d1275c734be3597331ef82731d9bc072c239b772885be1724fc8537234ab51718c9959716885b9713d10907130a46c70fd67f27042acf370317b6970256d756f89a1c16f7717e56f20099f6ea1dd6d6e9a9d966e0a4c0c6dfd2ce96df881726dccef076db314ae6da3b4166d86c0236d58f2016d1fe5ee6cbf40b06c819e106b8784d76b6e814a6b4d37b46b36c96b6a4b8462699bcb84698d0c2f693aca896874cda5684ee990684073cb67d19000
  | 6, 9 => 0x92ed4ba092e46e7292b4184b924fe664922dcfdc91c33209906ac0ad8f95943d8f1d9bd78ef56faa8ec76cc58e71b3988e6481688e6344938d9e185b8d05ac678cf300d58cafea5b8ca5e5938b225d3c8ade0abb8ad4b3eb8a84cfe28a0bf74c89fc36f689548d9d891053d388c0f0ca887f5fa988625c36874392788706b8b786b73c638694b6ff8676f0c68671d6e2860b5fcb85fd3bc785be3aa285505a0783b67d7883695fb9831a224382f6e3b682941f7e828aa1758243af0181990d4581549f8a80f7dc487f5dffb97f5d5abf7f0420dd7e2bb0037dbee1377d809bfb7d692b8c7d12b4f97c6365397be04e037bc783457aa5e9a77a776b9d7a2e1c56
  | 6, 10 => 0xace159bface08555abdf89e0aa61bf93aa10ccc8a9c1193fa8c9fb9ba8398aa7a7b89cd3a798fb65a677c3b4a671209aa5fa7e7ea5764ce2a44ef804a386d11ca365cc1fa3008367a2ec7ba5a288ad07a27e1e97a26a994aa23f864ca20ef659a2082316a1295e5f9ffbc6119f8f81d09f18a5ac9ea2b6679ea170819e8f056e9dec8b6f9dcd98c69db788b79d735b439bfaa1d09bd872909bc61cba9a754b229a371c5299c03c81997d9f7d992a284c98e3998d98b3bfd598993a0a983789b197a18fab97464e1296dc18d2966b368096334bec95e579eb95c3d849959e892d9591c79e9552f7f6953c154d951e9e1c94b9888494334634939c72a99398e024
  | 6, 11 => 0xce484d31ce1e91c9cdc25c9acb936ccecafd9891ca4f22edc99102f7c93a6d6dc9061393c8597d3cc8182f9cc757a961c7219fccc6a4dd9cc5cc6c5ac5b6bf5cc57cf72ec4f52275c2c3a43cc23c86cfc1a9de49c11311cfc0b782a9c08a78d1c07a9cfabfa6035cbedb229bbe4980b2be074fe5be04fe4bbdcd39d9bd430f80bccee9c3bc7024fabb36063cbb17bb4abb0f72afbaee7d32ba91efa4ba8161f3ba35b5c7b9cddc46b988b9aeb864cac8b799c159b6dce9aeb65e91e5b617019cb61107a9b504667db47d250db45af3deb34b1311b319a802b2e59a62b2b60719b1ed5575b05d3702afaef8bcae8e567cae4d1aefae32c9dbadf59f28ad6508b7
  | 6, 12 => 0xfdd9677ffb82bdaefb38346efa2f0ec9f904c419f8a656a9f83e9928f6ab19b3f67ac6d2f517a149f333b5c6f294e9adf21f72fef1c64403f15c0ec3ef916502eda2a1ffec73071aec1de212ebb94ceceaeab69ee9721450e96583b3e77019f5e6a6de37e65eb8bde5c16c43e55468e7e526253de4d5abeee46cd8a6e10cb669e0e5c8e7e059f5b9df66f12addfa0f2ddd3b6153dce56ee9dc60d31bdae162e6da9c9c8bd96e14f8d96b521ad966ac3dd829a178d792aaead708f937d6b52663d6089645d454537ed36f260fd33acc35d2547733d24f744dcf29db17ceed20aace57ac84
  | 7, 0 => 0x2c0bd98a2b7ff88c2b00d0ed29d57b052982f0a927b9bfe126a5cf57264668cd25bdec56258c480e251e67732515df97249ff5e022fed1a02200a8ef1fe940211ea802361e69702e1e561c021e3bac671e2551cb1b7fbb991b578f6c1b2ce8521b0173181a49166819d64832197bee941949af151843313c17aab85b1701e5411600da76151f252714e17f6b1495c9761463a74f13622b7013195c2512d00b3f129dfe451288ee2a116b79041070a54c1058cbbe0fb522fd0f837eb50e8cab400b13579c0ae759fb0ae593d50a26f5fd09e2bbbd0974d4bb07d6cfc00755e25607080969042f0bce03732ac503254368019d2ee600dfd255004cc024002ac174
  | 7, 1 => 0x5c5b1f095c56672d5bd2e1d65b21c40c5ab570fb592d4ba458654481584d6a3b57647bd9573d806455e50f085497ea32548f0387522a38b64f6731104f3843994ea7eb694da683cf4b97c2344975830c47bdfd5c472e25f7472264c644686d6243e767d243111aac428d035441fd8d204188c1e5415bb2804141d1a040b192b83fd137863fae35903f921ff93f47ba243e4f75373e49a4933b7e550e3a490d123845e13f3759a6f0372727c736892dda361f6a7a361a51683467e4ca3414ebf1341309da340a509433d80d6532d3405c32ab719231c1c23630b117c62f96325f2f36eac22eb518e42e71161b2d8b7e212d3640172d2c60c42c5545952c4f2153
  | 7, 2 => 0xaacb8ff0a9e72701a99b710ca88cdbbea84eabcda443a8c7a096d74e9fd341cf9ee863539ee7200f9e973ce39dcd98c69d5a4f72992a284c990f53ed981c81d1964b5a88959813a094f8933b93b7475f9398e02492b4184b925b8bc491c7c61d8d14c11b8c9e72d38c7d293d889a1c76887f5fa98765ed6c86981ddb85d40fba858d3dba8215fd6d80f7dc48807787027f5dffb97f482aa17e71ad8b7d809bfb7c8480f57c80d3b57a66340b77a09d667529471774efc037712a8d6570b86cf86f89a1c16f54f8096da1c3b66caf61d76bf2120f6ad94e756a2a8369696d3037687ad1c26782717162c36fa26011f9b35fb16aad5f247df25e2e0e305cc09c6d
  | 7, 3 => 0xfb3be1aefa8b0680f9e8dfe5f96e2178f8267fbaf414322bf1e8a254eea19148ee193378ec4ef7f4eb85ca54e884c7c5e77019f5e1ae80efe0fa09f4db77fd26db0dc7e6da6fb8e6d8f0e129d8534a6bd6c55152d36f260fd33acc35cbc68da4c8b3cb16c7c55438c13b0927c0049087be7f1274bdd900b0bc666fa9baa62ab4ba9d01ceba91efa4b8e659bdb7fd87f4b7eab974b799c159b41bdfa3b366aacdb1ed5575b1419ff1ae051815aaecc24a
  | 8, 0 => 0xe0fa09f4b98e8086b762f0afb41bdfa3aacb8ff0a78f08149dcd98c692b4184b8fd54a877f5dffb962f72036599be9b22c356191258c480e202fbf561f16380d1e29e5df14e17f6b09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00fa00aaaf000fff00ff00afaf050f8c8c040cccccccccafaf070700ff00ff
  | 0, 1 => 0xaaaabbbbfaf0faf033333333ffccffccf8f8f8f8cc00cc00aaaa00008c8c0404
  | 0, 2 => 0xc8c8c8c8ffff0000c030c030cc33cc33aaaaaaaaaa00aa00f0f0f0f0cccc3333
  | 0, 3 => 0xaa55aa5599999999afaf0505050f050ffff0fff005ff05ff07070707fcfcfcfc
  | 0, 4 => 0x55555555cc330000f800f80033cc33cc0f0f0f0ffafafafaabab0303ffff0055
  | 0, 5 => 0xfaf8faf888228822f8f0f8f0bbeebbeefefcfefcc8c0c8c0aaa00000fbf0fbf0
  | 0, 6 => 0xcccc0000f3fcf3fca8a80000ffff33ccf8fcf8fc000f000fafaa05000000ffff
  | 0, 7 => 0xfff00000aaffaaff5555ffffa8a8a8a80000fcfcf0fcf0fcffffffccff00cc00
  | 0, 8 => 0xffaaffaabb00bb00aaaaaa0055005500f030f030aaaabbffffff555555505550
  | 0, 9 => 0xf0f0f0fcfcfc0000f300f300eeee0000ffff3300bbaabbaaaaaa8800bbbb0000
  | 0, 10 => 0xffff00ff00ff00cc00ee00ee0000eeee555f555fff33ff33330033000c0f0c0f
  | 0, 11 => 0xeeaa0000f3f0f3f088aa88aafafa0000ffff0005ffff5500aaaaaaff0000fafa
  | 0, 12 => 0xffff000faaaaaa880000eeaaaaafaaaffafaf0f0fffa000055555500ffff1111
  | 0, 13 => 0xaaaa8888ccff0000aaa0aaa005050505ffffaaffa8a0a8a0ff330000aaeeaaee
  | 0, 14 => 0xbbbbbbbb0000aaaa77557755ffffaaaaffff0500abababab0000fffcaaaabbaa
  | 0, 15 => 0x550055aaaaa8a8ccffccff00cc00cc0000fff0ff0000ff000000ffffaa5500
  | 1, 0 => 0xbb33bb33c0f0c0f0bbaa3300ffff5454ffff050ff0b0f0b022222222ffff00cc
  | 1, 1 => 0xfffc000033ff33ffffffff00ff00330055dd55ddaa22aa22fcf00000fefefefe
  | 1, 2 => 0xaaaa0088aaaeaaae0000333388888888ffff5550fbfbfbfbffff4444aaff0055
  | 1, 3 => 0x55555544ffff3333ffaa0000ffffcc00cc000000fcff0000bbffbbff0f030f03
  | 1, 4 => 0xeeeeeeee88cc88cc00330033ffff0300ffeeffeeaa88aa88aaa8aaa855554444
  | 1, 5 => 0xcccc00ff0000ff33f3f3f3f333303330ffff0707ffff1100fac8fac8fefe0000
  | 1, 6 => 0xffffbbbb0000fefea8aaa8aa05000500ffff0505abab00003300ffffff000000
  | 1, 7 => 0xbbaa0000fafffaffffbb000000ccffff0000ffaa111111115454545457575757
  | 1, 8 => 0xbbbbffff030333330000aaee00000000fcf04455445555115511ffee0000
  | 1, 9 => 0xaaaaaaa0f4f4f4f4ee00ee00c800c800aabbaabbffff0011aaaaababf0f0f030
  | 1, 10 => 0x88dd88dd444444440000aaffffff5544fcfc5454eeaaeeaa88008800aaaaaa22
  | 1, 11 => 0xaaaaaabbaa220000aaabaaabfffcfffcffff440055555550ffffcccccccc00cc
  | 1, 12 => 0xffee55445544f1f0f1f044004400ffff030faaff0000fcf0fcf00000ccff
  | 1, 13 => 0xabafabaf55554400ffcc0000ffff000355545554ffff1155faff000054505450
  | 1, 14 => 0x11331133fffafffa37373737fff3fff303030303eeeeeeaafcf8fcf8a0aaa0aa
  | 1, 15 => 0xcc88cc88003300ffc0ccc0cceeeeccccffffee00ee00cc0000ff33ffffffccff
  | 2, 0 => 0xf0f0f3f3cccccc00fefafefaccccccfffffffefeffccccccfeccfeccfffefffe
  | 2, 1 => 0xccc0ccc000110011eeaacc0033223322fffff3f3fc00fc00f0fff0fffffff0f0
  | 2, 2 => 0xff00fa000000ff00aaff00ffff03ff03fffffff003ff03ffccccffcceecceecc
  | 2, 3 => 0x33773377ddccddcc00fc00fcfffffcfc0000cccc030f030fffffeeee00aa00aa
  | 2, 4 => 0xff88ff88ffff0033fffffafa00000303ccff00ff0000ffcc32323232f2f2f2f2
  | 2, 5 => 0xfcfcfcf0f3fff3ffffffffaa33333300ffffccc0bbbb3333ffffc8c8fafac8c8
  | 2, 6 => 0xffbbffbbffffff3300000505ff05ff05110011000000cc0000000055ffeeffcc
  | 2, 7 => 0xfff0ccc0000c000c00ff0000fca8fca8ff22ff22fcfffcfffffff0fffe00fe00
  | 2, 8 => 0xfa00fa005500ffccccccc000050005ff00ffccffaacc8800000033feaafeaa
  | 2, 9 => 0xfffffffcffffffeeffccff0000003300fffffcf0ccddccddffffeeaaf0f5f0f5
  | 2, 10 => 0xffaaff00cccccc8811551155000033ffccffccccffff33ff00030003f0f3f0f3
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x808003028041060701018c0a0401980802003
  | 4, 0, 0 => 0xd894040940b04c48234028880421410044041f40b0443c004088083a004028241a1c40d808121a4028241a1940c05c120040b0502a1340885026094088080c12402844200f402838120d40602c14094
  | 4, 0, 1 => 0x28bc120d40b044282e4060b41409402808081c40b0445824407008120040001404013028ac5409402844040140b044281340700852004028a00409402838040440d814041d40b04428274088504c134
  | 4, 0, 2 => 0xb044262440b0444e24408850263040b0d826244058086a004060bc140941a044262440884c1224419808120040380812324088402600402844043140b0143c234058241a0040b050262340884c48304
  | 5, 0, 0 => 0x588e112303540005048481a235000580a130686540016089141a005000581811098914000508824880d500058861306801400160284404425001040a11011014001b1f81c04135000800a110983540005088087c3d50001422021e0ed4003a0104c12005000e470111b84d400050701c04095
  | 5, 0, 1 => 0x58a4132888d400160280826505000580a4f0104d4004e088087800500058360209869400160d93404135000142202250254000508930043e50006c4402048014004b02844940d50005818110512540016060284e2350005836070983540005088083a13500058160209801400110112026005
  | 5, 0, 2 => 0x14305c0b84d4005b0284404135001682202098014001602844b20d500014223c068c1400110104c005850015c2202099594000507044120d50005822021f1554000c0882812125000147402098c1400410884c1a005000808e1101049400050580812005000440413001514001602844a60d5
  | 5, 0, 3 => 0x19c0a110109d4000507008121c5000580a023308d400050880826655000582202250014000508808c83050018c043e04801400620880826005000580a023088d40060028440427500030225f0504d4000c2704414135000580a13068714000002838120d400058a45e099454001608808ba005
  | 5, 0, 4 => 0x300a2f01025400050700814095000580a11011c9400050880826715000580a11011c14006002844041350004412270680140016029bc1a235000142202138ed4006e0104c46005000580a02369b14006b0284404095000581811051a940069028444e0d500014300e010254001608808d0005
  | 5, 0, 5 => 0x5822023f00140005088081e09500044fa13049f1400110104c007b5001e82202099e5400670284404135001e00a11011114000503844120d50013822021380140011011dc1200500044260d001d94000508808124050012ca411099454001602844ea0d5001d0220906801400730284404135
  | 5, 0, 6 => 0x12c0a5e098354008402844042750020c0a0e0104d400050c01c04095000580a820983540011098241a005000582277408014000508930ee0d50005844023680140080088084e0050005822020f9fd40005089dc7a0d5000581811051bd4000508808121a50012c0a130688d400160880892005
  | 5, 0, 7 => 0x302213470c14008d46044041350001422021502540016028602e275000580a11458354006902845140d50003112110504d4001b03808263050001510110b82540005088090e09500044be02098014006e0121826005000142285098354001608808800050005836250104d400052f00826095
  | 5, 0, 8 => 0x580a1101259400111b84c00955002100a110104d400162f00826005000580a11392514009302844044050001422022c8c14006702888041350001524110483540016012184e005002440a11138354001608808d40050001422024804d400800880826005000142213068c14008f0604414135
  | 5, 0, 9 => 0x580486098014001602844049f5002780a11011154009d0884c1a00500014228a068c14009c060453613500030c60a098254009a0880826005000144402098ed4000508809320950005804134c001400110104d2e005000144402048c9400130688c003050001422020e9b1400160603814135
  | 5, 0, 10 => 0x1422023202540016028ac541350005822134709140011010f06a0050017022130680140016028454ea650012c220209801400160885026a55002900a110104d400165184414a250001422091e0354001602845420d5000580a1150035400161d0084e0050001422170483540016028a004135
  | 5, 0, 11 => 0x580a110112940005318087c095000145a0205025400160290d140d5000580aad09ab1400ab028082619500058223c068014008f0880826005000587402098014006702844046d5002a80a110104d400055484404095002a02202098014008908808260050001430020b825400160284428135
  | 5, 0, 12 => 0x2cc22020980140005070081200500044fa6e099f14001602844cc0d5000142202392c940016238481a23500058045d11801400050884c1ab15000580a11308354004c0104c46005002356011011654001607008260050001422025784d400110104c00ae5000441413528c14001601048467f5
  | 5, 0, 13 => 0xa180b82500016088096a005000440409090c9400050880812b4500058227d139f140020088084e0050001422023b82540005010254423500044dc130680140005568441294500014226d068c14009e02844de0d500014224a068c140016011a04600500014220223025400053d04404135
  | 5, 0, 14 => 0x58182d0504d400160297804275000580a115c035400050884c120d500030221304a39400160889c1a005002dc0a1104835400800284404275000580a11538794003f088084e0050006c0e0209825400050589404095001800a020988d4001602844041e5000149c11011c9400050880826b65
  | 5, 0, 15 => 0x30220a138c1400052704404b95000300a0b010254001606044281350001430220b8254008002844041350004c120d11801400020484846005000440409220014001602844040f500058227d099f1400200880826005000144e0d118c1400000b044281340015c2202378014001629044fa135
  | 5, 1, 0 => 0x580a2f09835400161d008d0005000001c0204801000000b014221e4000580a024508d400910284404a050005822945d001400050883c1a3050005822022c8014000e0880812005000000a1101075000160297804135001482213288c14000508825140d50005822130680140016028090c275
  | 5, 1, 1 => 0x58046f11801400160884d1ca55000580a1161035400410289c1a235000580a1160835400c002844260d5000142202252fd400052f04c1a305000581c02368014000c088282630500058228a06801400055f04404095002f40a1109835400050884c1abc500000f4110104d000050104c46bb5
  | 5, 1, 2 => 0x58161306801400112404c1a005000581811052854001b02838042950004404c409801400670284404645001a422020980140041060441427500044043e04801400110504c12a550005818630504d400050880826c3500058a443099454005a028084e235002c022022c9e54000511044041d5
  | 5, 1, 3 => 0x318220209801400b30284404135000580a022508d4004106044141350027822136280140011098f41a00500058220a0989140016089f4ba7c50284404131ea398000508824da0d5001680a020988d400050880826ae500058364d098354000508928120d5001040a130688d4002008808247f5
  | 5, 1, 4 => 0x1422020304d400ca0284404135000580e02098c9400050489c1a235000580a5e01129400160284404c95002000a11011a14001b0283804095000580ac80983540016089281a00500014220213b1d40091088084e005000fc22023680140005088241a6c500058227d341f14001104a501a005
  | 5, 1, 5 => 0x14220209b1d40091088082600500030220a0489d40022088241a005000580a022488d40005670440409500059461166a5140016028090c5d50001404770488d4000509834467650005818110519940016060444e8e500014220266025400050c008126c500014220951035400050880996095
  | 5, 1, 6 => 0x6022094a00140005698440427500030220a098254001606045a4d15000580a020788d4001602845a00d5000604402048014001606044268e50005866020980140016088099e005000580a774088d4000c0882826765000584e0d1180140016218082600500044ee0906801400740604414095
  | 5, 1, 7 => 0x15a6110104d400162f04c1a0050036c0a110109d400800884c1a005000580a110136940011011a188005003640a110804d400d908b6026005000580a110135d4000501025ac235000142287048354000c0882812d1500044041300355400d4028440427500138221306801400800280826235
  | 5, 1, 8 => 0x14224c011dd400057088804095000087c0911801400c0060441413500014220204865400110104c00e050036c0a110104d4000c4e84414135000580a110137d40016060bc141350001422136f03540016088284ea55000301413118c1400160284404dd5003500a110104d400dc0288804095
  | 5, 1, 9 => 0x14220204b994001602b940413500014560e010254001606044143c500014220204b914001602844ba0d50038c0a110104d400027104c4600500014228a6f03540005088090a13500014221306951400160882826a550012c0a5e0104d4000c2e04414135000000a0204865000470384404095
  | 5, 1, 10 => 0x5818134708d4001602844800d50005818110509d400024304c0030500030220a04a89400830284404135000580a2236835400ea0284404135003a422020980140011011b452005000142213069ed400160284404e850001422460483540063098241a00500014220209b9d400050880972305
  | 5, 1, 11 => 0x3b00a110104d4000c08828263d5000580a11013ad400052604c1a23500058141311a9540011138340030500058220239001400160284426245002780a11011bd4000508808943050005822140504d4001606044141350005804132800140011260087c0050003014130488d400160884ca27c5
  | 5, 1, 12 => 0x30441105025400410889c1a005000002c1109891000160284404ef500058c61306801400160284404c15000090c1304801400160284404ee500044260d000c1400397684414135
  | 6, 0, 0 => 0x3386c0a110104d9ec0508808260960b014220209bd582cf40284404136001040a020988d4001605808260050b01430070104d82c113e808260060b01422021e3cd82c050880826a560b01430111383582c0508bc80413606014b8110104d82c0578844041364f01422020982582c110104de0006
  | 6, 0, 1 => 0x7d8580a110104d80a117d008260960b014220209be59f016028440413602ac0220209a5582c05440442e1360b01422024384d8c00508a9c041360b014220209bdd80a880880826306028e02202098c180a11098241a0060b0440468001f18003f02844260d50284404090900182c110104d1c516
  | 6, 0, 2 => 0xb0142202139f180a4e08808260063481422020983582c05088284e0d66c95c0a110104d82c0508808541360004404131e80142c050880826fe60b0300a11010f182c1b02ab4041360b04404fd0980188e050104c1223602844260d1825582c5202844042760b01422fc098359b8050880826306
  | 6, 0, 3 => 0x400580a110104d91a110104c003060004404094a00142c0549044260d60004498020980142d0208808260060b01602110104d80a110109c1a3060b28c18110504d82d0002844041364f05822020980182c110104dac0060b01422027f89d8001608808247f50b044fa13001f182c050c2b4260d6
  | 6, 0, 4 => 0xb0300a118304d8001608808da0050b01404134088d82c050104c467960b148220209a958001606028262350286022021e0c182cf60880826006291a40a110983582c0582844041364001422020980182c0508c1004136818580a110104d8001623844240d5000142202049b14001608808ba005
  | 6, 0, 5 => 0x1404091388d61016028444e0d60b030220a09a3982c470c044041260005822023400142c0583844041360b03022d20504d82c5202844041364f014221306b1582c0508809321360b11c04131180182c1b02888042761f81422020504d82c0556844042760284404133f8c182c051100826326
  | 6, 0, 6 => 0x88087c130480182c050889c1a5160b3700a11012859b216028084e2360b29c04131180182c0508a6c260d60b044260d4080182c0508809fe13602844043e7104d82c0584844260d60036422370980142c0508808267c6238142213068c1836050884c1a30602b842202098c182c0508828260d6
  | 6, 0, 7 => 0x4685870110104d8006002844041350b014221306c3182c050884c780d6028454e13068c188e050880826bb60b014220213bcda161602844041367b2740a110104d800050104c467650b2c022130680182c050885c260d60b01422a77f84d80a110104c1a306468580a111383580b0a0880826306
  | 6, 0, 8 => 0x6c8142213048358a4050884c1a306028882202049b182c020988c007c60b014220209c3982c0501218260060b0142202393cd88e9d02808262365181422020982582ca308b34041360b014230d0104d82c0508808de0060b11c2202050498001602844047250b030220a098c1800220880812005
  | 6, 0, 9 => 0xb030227d0980182c0c02844042760b0143022098358006902844260d50b014220213ae982c0531808260d60005804271180142c5202844048a64685822022280187216028460c1360b014220209c49818050880812a260019c0a110104d42c0508c44041360b01423100504d80a110143c26096
  | 6, 0, 10 => 0x2845a4020982582c055484404136000142227068c142c055680826f366c8580a110103d80a1109834611660b01430020b84d8c0050880826ba60b01422028a84d82d1402844041367b014b8110104d80a11010f8263060281c2202098c1900110104c007c6898580a110109d82c0508808c8136
  | 6, 0, 11 => 0xb28c22020980182c1b0282c041360b0145a020504d82c11010f81200600044260906801422fc0104c120064e0580a110109d800110102424005000142202098ed6321608808260060b014221306c6182c058b844041362081422021383580a110104c128e6468580a110983582c050884c1a516
  | 6, 0, 12 => 0xb014220209ae9830110104c120060b014231e0109d82c0508808ee276000580a11012e542c0508808271d68e0580a110983582c110104c011b60b01474020980182c110143c260066c85822130680182c113e808ba006028602202138c1818050104c122360b014220209c6980aad0884c1a306
  | 6, 0, 13 => 0xb0440413470018008008808260050b01422020995582c0590044260d60b045a40209801800050884c1a3050b1480a43098358721602844042764681560110983582c0209a504600602844fa6e0104d9b205088dc269560b0300a110104d82c0508808271f60b01422a766a5182cdc0604414136
  | 6, 0, 14 => 0xb014220209c91a101602888260d60b030041311801822020504c120060b01422022304d800050880826bb50b0464602098019b20508808271664e0580a110104d83605088081294651a740a110104d82c0507008260062081422020983582c0508808272260b014220209c8580a11010284e306
  | 6, 0, 15 => 0xb01422a74a00182c0508c78041360b01422023b84d82c050104d4423646ac0220209835a4a1602844260d6000580a6309835546c00284404136060142213068c182c0546044041360b0155a1109a5182c0c02845fe136848440413048019661602844041360298c0413048018ae160280826236
  | 6, 1, 0 => 0x1040a111383542c3a0104c007c60b01416250104d938055804404136028e022020982582c0594044041361c8580a110104d82c0c70844141362b85822130680180016028602e1350b04404272200182c110104c243260b49c0a020988d82c050141826236930580a110104d82c050880826b46
  | 6, 1, 1 => 0x23814441101025a26160288804136948580a110104d80a220884c1a3060b0302202099f180b0908808263064f0580a110109d82c470880928006000580486098014005a02844042750b030220a0983596e1602844260d66e0142202098258001608808de00502844040a098c182c0c2904404136
  | 6, 1, 2 => 0xb014220209cb18001b02888040950b01422cd0983582c0508808d07c60d8142202099ed872055804404136958580a110104d82c050889c1a0060b01422022c84d82c0508ca8260d60b0454e024a00182c05088081e95602844ee13068c182cf6028440427602844040913835882050c04404276
  | 6, 1, 3 => 0xb01456110104d82c050104c46a560b0440427001fd82c3a08808260060b01430110111582c8808808260060b01422027e84d82c380880826006028440413069d982c020984846006028602202048f182c110104c880060b11c0a021388d82c050c04404a160b014c6020504d8e80508808120d6
  | 6, 1, 4 => 0x4f0580a110104d836050880812126001680a110104d42c0c0282c041360b06c0a22011b58000508808265850b01430220b84d8820508808142760b014227d099f180a1811008263060b3702202098018004102844260d50b044043e0046182c7d0104c46006100580a110104d80a110104c127f6
  | 6, 1, 5 => 0xb01422020511582c1b02844044060b03822020980180a110104c120d60b01422023ba05882050c044041361f81422020980182c110983400a56028440413288c188e050884c120d60b01422134503582c05088087c7f60b0165c110104da5a1602808262360005874020980140ae10880826096
  | 6, 1, 6 => 0xb0440413001fd80a112600826ba60b044fa02099f182c1101028265161cbb40a110104d8001607008260050b0165e110104d82c0508be8041366c8440413000c180a1827044260d60b06022021e00182c0c0882826096028454e13048358001602844044a50b0142213068018180508808263d6
  | 6, 1, 7 => 0x281c22020982582c4708808240060b06c22130680182ce108808260060018c04130480142c055f044041360b044043e13801a600508808260960b424220209c618820508808141360b0142213069e593c050884c1a3060b014220237a5581805088081294629014221304835818050893004136
  | 6, 1, 8 => 0x1d00a110483542c0508808273360b01414130688d82c1153808240060b28c0a110109d82c0c0c04414136028440413184c99660508808266c60b1480a020988d82d0a08808260060288822020996180005088244e0d50b014220209cc5a261602844046d60b11c22130680180a11010f826096
  | 6, 1, 9 => 0x23a740a110983582c0544044043c6400142202099f182c520884c1a0060286022020489d80a0209834463060001422023b825400050884c1a76502844043709a559b20c028446e1360b01404ff0988d82c050880a1e2760b0140413119f191ab008808141366c8580a1113835818050882826306
  | 6, 1, 10 => 0x142213048354001602844ee8156ca780a110104d800160889c1a0050b030220a4d84d82d3402844041360001416110102553a0508808260d60b04620020980180a1808808267660b014220213a3982cdc02844043c60b044043e0980182c0508b48042760601444110102582c1109834007c6
  | 6, 1, 11 => 0x580a110103d472d9028446e1360b014224a0983580016089f4267c50b06022021380182cad0884c1a0063a0142202050259b21602844260d60b014220209cd5800000282c0409402844043e0480182ca302844041360b0300a021388d82ced02844260d602844040a0489d82c05088087c096
  | 6, 1, 12 => 0x2000a110104d42c0508b4804136000fc2202098016101606044141360284404e209801818050884c120d64e0580a110112580a5c08808260d6028459a02098c18001b08808121259b0580a110983582c050884cda0d60b0143011012e180a11010282676602938220209bcd91a160284c1a236
  | 6, 1, 13 => 0xb01404135d08d82c1109a501a0069c85822020980182c0508c8c041366c81560110983582c0508b4804d164685818110504d8180527044041360b01670110104d800160884c1a0050b045f8020980191a16028440461600014220204b5942d3702844260d60b014bc110104d82c0508808268e6
  | 6, 1, 14 => 0x2844040a04b458000509834463050288822130483580a5c0384404136630580a110104d80b09088082609600014223709a5542d09088084e00602844260d1846d82c0508808780d60b0161411010f18001602978041350b0159c110109d82c050884c1a6c602844040a0982582c050c04426816
  | 6, 1, 15 => 0xb0142213510358e8160284c1a2360b01422026584d82cdc02844042760b0147402099f19b21602808de2360b01678110104d82c050989c1a2360b4ec0a110983582c051c044042760b4e822020980182c0c0884c1a0064e0580a020988d9ec6202844041360b06c0a0e0104d82c1b0284404646
  | 6, 2, 0 => 0x28081413118c18ae0508808273d60b04404170980180a110104c125160b030220a0989d82c11098358a0060b0882213068018721602808262360b0159c110104d80a1811008260960d8440413000c182c05011dc26236028440413181e582c05088099813600030220a098c142c050c008266c6
  | 6, 2, 1 => 0x6c84404130480182c1101360260060d8fc0a110109d82c110504c007c60b01470110104d82d3f02844041360b014220209cf991a05088dc260d60b01404276b08d9ec0511044040964f014220209a5582c0c02844046f60b044ee13068018e81606044141366c814220209c6d800052e044260d5
  | 6, 2, 2 => 0xb04404132880182c05088084e0d60b06c70110104d82c050884c1aa564f01422130483582c47028444e0d60b0604402098018220209800f83060b01422022280182c05a0044041360b015c2110109d82c050884c1a32600044043e0480153a0508808141360b014221306a5582c0c028461e136
  | 6, 2, 3 => 0x1404094a08d51e0c02844041360b1480a11138358180508828260961c8580a11011bd82c050104dac2360b01422870983580a5c08808141360b030220a09b45a101602808266c60b06022134a00182c0508808274160b11c0a11011dd8001101388260050b01422a71383582c0c02844268e6
  | 6, 2, 4 => 0x28440413360c182c0508a9c260d60b01422020983582c053e8090c1360b0142202050f191ab00880826006002cc0a110104d42c4702844260d60b5080a110104d82c0509834460060b0140e110109da381608808260060280826090688d80a222e044260d60b01422a7011dd82c1b02ab4260d6
  | 6, 2, 5 => 0xb01422ff0983582c470284404d6602844052a098258ae0508808263060b06c22a70104982d3002844041360b0300a1153a5182c0508a9d28ba60b01422024a2e98b405088084e446a18142202098c18180531808260960b06c8e110104980a1811170041360b014260d4088d82cdc0288804136
  | 6, 2, 6 => 0xb015c2220104d82c021f04c460060b06c0b090104d82c0508808261965981444110104d8363f02888041360b014220213b9182c0508a9c04d660b03160110504d82c0508809140d60b044dc02098018005708808273d5000580a111383542ca30284404a260b06c0a0e011b580a116680826096
  | 6, 2, 7 => 0xb014220a09a9582c050880a8a136000580a110983542c05088082744600058181109a395b2160284c1a2360b28c0a020988d8961602844260d60001426090688d42c0c028444e0d646a780a11098358001602808261950b014220213b9980016088088a0052d01422020991182c470384404136
  | 6, 2, 8 => 0x6c81470111b84d82c050104d1c2360b015a4020988d836110104c120060b031da110504d80a110104d4a3060b014560e0104d82c05110444e0d602845a45f0104d80a110104c127960b0440413001598000c08828260950b014220209b9180a110104c13466028440413190c182c050880814276
  | 6, 2, 9 => 0xb0454e021f00182c0508808141360b01690110104d9381602844260d60c13822020980182c1109a381a0060284404131e83582c47088087c0060280814130488d91a5708808260060b04404130051d82c0c02844260d60b0142202831158001609834460050b014220209b9982c050880824ba6
  | 6, 2, 10 => 0xb01416020986582c4702809282360b014220225035a961602844041360b1480a110504d82c0508d28041360b014221306ab182c110983400306000580a023788d40a1153930260d6088082609001f180a1126008260d6a48580a110104d82c050c045fe1360b0142246098358363f02844046d6
  | 6, 2, 11 => 0xb53422020504d82c1b0284404456028882202048359b80527044041360880a2a130480182c05089f4260d602a209c110104d82c0c0882826a264f0580a111383582c0508808274c60b0154e024a08d80a110504c1a306000140e11010254a40508808263061c8580a110983582c0508808da0d6
  | 6, 2, 12 => 0xb01416020504d82c0c0882826a560b28c0a110125180a1101024240d663014220209bcd80a22038440409600014224c0983542d0202844260d64f0580a110983581805088084e3060b01404270688d800160882826a550b06c0a110133d80a110104c126c6a70580a110104d82c0c0284414276
  | 6, 2, 13 => 0xb3700a118784d82c05088084eb96a78580a110104d82c0570844046a60b3d88e110104982c0508b4804946060142202098c180a113b920260d602844040a098f58001602a9d282350b01416020b84d80a4e85044041360b0300a110504d8001602844da0d50b014220209cc982ca3028454e946
  | 6, 2, 14 => 0x6e23c0a110104d8820c028440427602844041304a9591a16028448a0d6000580a110128142c0c0298c041360b49c22020980182c110141826006028440413048c996e1602844041364e0142202098c180a1101028129460b0308e110504d82c05a8044041360284404131848982c050884c1b3d6
  | 6, 2, 15 => 0x2b8512110104d82c05010284e236a90580a110104d82c050884c1b1b6898580a110133d80a220880814096898580a110111582c05088084e7960005818110509d42c0c0284404a1602845f81304835a321602844260d6029702202099b182c050880826b960b014220209d45872050880826306
  | 6, 3, 0 => 0x238140413118c182c0507008260d6028461a020982582c050889c880d602844260d000c180a112f808141360b014220209d5182c11a9808260060b030220a09a5182c0508808267960005818110504d4a40508808260960b014220209d198820c02844041360b04426090680182c050880814496
  | 6, 3, 1 => 0xb0142202ab04d8721602844046660284498cd0104d82c0508808941361c85818110504d800050109c463050d8142202368a58180508808267660b03044110504d8e80c02844040964e05818110504d8180508808122760b04414130680182c0508808146a60b014220209d5582c0c0284404666
  | 6, 3, 2 => 0x60140413118c18001109834003051c81422020982582c0c0282826236028440413470c180a11690082630602a2422020504d82c050884c1a7f64f0580a130688d82c050c044780d64e0142202098259460508808263060b0141c110983582d37028440413606014220209825a10160884c1a006
  | 6, 3, 3 => 0x1800c02844041364e01422024d84d80a6301028260960b04404770980180041028084e2353a05822130680182c0c028bc041360b014220213a9582c110989c1a006
  | 7, 0, 0 => 0x468580a110104c1ae000b01430110983582c0508808260d28b85836050880826947000588e050880826c000b014041311801a101602844041306b85818050880826a5700014445c0880826c00968580a110104d8001602844260906b0002c0508a9c0427600058227d0104c00c000b014220209a95800000b01422021e28002c110104c24006
  | 7, 0, 1 => 0xb01430110102826e000b0440413004f5800000b014220213a8002c0508808271660001422020983460c16028454e0209ae9c00160284404ff09b0580a110104c00307000580a110104cf8c000b5340a110104d8001602844141306b0002c5202844041360b0308e050880826f130b06c0a110104dc2c1b06014220209b8580a110102826097
  | 7, 0, 2 => 0xb06c0a110104c24e00468580a110983582c0508808149b09b8002c050884c1a516003642c050104c46c000001404130488d4001606014220213b002101602844260d60b01430110104c78e00ab8142202098258e81602844041306b8002c1b0288804136000580aad0880826d196c8580a110104dc2c0508808262706b8588e051104404137
  | 7, 0, 3 => 0x3642c0508808dec167b06c0a110104dc001602844262706b00138160284404136468580a110102826e00000142213068c142c0c0284404134a3c202c0508808141370044c2c050880826c000b0300a110104d800160284404135d300000160104c460050b0300a11010dc26e8d0b01430110104dc001602888220213b0002c050880826f36
  | 7, 0, 4 => 0x6c8580a380880826e000b01416110104d800d902844043709b0000a1101028263060b0300a220880826e740b01430110104dc00390b014220209b0580a1808808262770b01422020983400e000b01422023b84d800160880826001830000a11539300413600058360508808dac003a0580a110983582cf623814220209b8000a180880826306
  | 7, 0, 5 => 0x2340a110104c60c1602844041304801c00000284404094a280000050893004135002782c050880826c000b014220209b59800000284404131ea8002c1b08808261263a0580a110102826e00000580a0b0104d4721606014220209b8580a11010f8260070b01560110104c1ae1602844040a0989dc2c0508808260d40b8002c05088084ed66
  | 7, 0, 6 => 0xb3d80a220880826e1602844040a09801c000002888220204a8002c0558044260d6000580a110983502c00003640a111b84d42c050c04404130038002c4702808262366c8580a110104c1ae1602844040a09b45c001602844260d0034642c0508a9c0413700059ec050880826c160d81422028784dc000508808260906b05946470284404137
  | 7, 0, 7 => 0xb28c18050880826e000b01422d20104d9b21602860220209b859b81b0284404137000580a0209a5046c000286022020982580016ab814220209b00000052704404135000580a110143c26c006c8580a11098358001651814220209b00000050884c120d50b01560110102826e000b044043e09801800000b014042711a8580b090880826007
  | 7, 0, 8 => 0x580a380880826c8d6c8580a110104dc2c0508a9c041306b8011a050880826096000580a115380928c000b42422020980182c4702844041306b85818050880826307000588e050880928c00000580a11011bd400160c04404130030002c0c02808262360001422020504c12c8d0b0142202099e5c00000b044260d0028002c0508808268e6
  | 7, 0, 9 => 0xb01430115380826e162381430110104dc0016028454e1306b0580a110104d280d7000580a110104c1ac00000580a1153a5142c05088086e1306b8002c4702844260d6000580ae10880826c0000014c602098254001b1f814220209b059b80c0284404137000580a110109c1ad1c6c8580a110104dc00166e014220209b058a40508808260d7
  | 7, 0, 10 => 0xb0300a110104c12e8d0b11c0a110104dc2c0508808261206b8580a220384404137000580a11010284ec00000580a11098356101623814220209b8002c05088dc260d6000580a18088084ec1602844041306b15c2c0511044041306b8588e050880814137000002c050889c1aa000b01423100104d800160281c220209b058180508808260d7
  | 7, 0, 11 => 0x2342c050880826c00000142202138c1400050880826308b32702c050880814137000580a11098481ac160601422020504dc008d0b014220213b0002c0511044260d60011c0a110104c60c1602844040a09a51d3c1602844041306b8002c050880814136004202c05088084ec000b0300a110983591a16028454e0209b8580a180880826f37
  | 7, 0, 12 => 0x8205088084ea160601422020989dc728d0b014220209b8024a160284404136000002c053180826a00060142202098c182c1b02844041300380210160288804136468580a220880826e000b0300a110504d800000284404131828580a1153b3404137002782c050884c1ac8d0b0300a110104de101606014220209b8580a220880814137
  | 7, 0, 13 => 0x300a110104c12c1602844040a098c1c000002844041304a8580a1101028268e70b01422d20102826e00000142202099d9400003a014220204a8002c050102826236000000a11010244ea000b0142202099e5800000b030220a09a8008e0508808260960000082050880826b250b01444110104dc00051104404131831d02c0c0284404137
  | 7, 0, 14 => 0xb015c2110102826e1606014220209a89c000002970220209a8580a2208808266c70b11c0a115380826e003a0580a020988d8001602808262711b00000050104c463050001444110104c12c000b0142202099b1800d902ac0220209b05818ed0284404137
  | 8, 0, 0 => 0x468580a110104da101602844041360b01422020504d8001602844260d50b01422020982582c0508808260d60b0142202098c18001602808262350b01444110104d82c0c02844041360b014220209a518001602844041350b01422021b84d8001602844042750b11c0a110104d82c1b0284404136
  | 8, 0, 1 => 0x142202098254e81602844041360b01422020989d800050880826305
  | 9, 0, 0 => 0x160284404135
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 58
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd440c006befe2fff183e81ffffffffc60fa07e307d03ffffffe073e0bf
  | 0, 1 => 0xd7d8c5febe062000e7c17ff8c1f40d7c0c407e307d035f63101f8c1f40
  | 0, 2 => 0xd440c007fffe2031e02101fffffffd7d8c5c6a2060031e02101f8c183f
  | 0, 3 => 0xd447c03ea23e01ffffff8e507e77fffe0fe015df9ffca0fceffffc1fc0
  | 0, 4 => 0x28273a3ffffe20351030000000000387f7bfebec62e35f7f17fffff887
  | 0, 5 => 0xd7c0c406bec62e35f03101afb18b8ffe0fe06a2060035f03101af81880
  | 0, 6 => 0xfc60c0063c042035f03101ffff880d7c0c40000f80ffffe3f80000077f
  | 0, 7 => 0xffe0c406befe2fca09ceffaf8188000003a063c04203fffff81f8c1f40
  | 0, 8 => 0xfff8ffc6a2060035f631005040740c7808406bec62fffffff8e5040740
  | 0, 9 => 0xc7808407ff062031002001fff1880ffffc406bec62e35f63101afbf880
  | 0, 10 => 0xffffc5f81cf82000e601700000778283f3bffffffffc000000070fef7f
  | 0, 11 => 0xfff8c4063c042035f63171afb1880ffffc43ffffff035f6317e0000038
  | 0, 12 => 0xffffc5febec62000000ef1afbf8bfd7d8c407ffc6200a09ce81ffff887
  | 0, 13 => 0xd7d8c407fffe2035f03100504e747ffffc5febe06203ffff101afb18b8
  | 0, 14 => 0xd7dfc5f800000e0a09ce8fffff8b8fffffe06befe2fc0000e81afb18b8
  | 0, 15 => 0x7003ebec6203ffffffe000000000003a07e3060fc000007ffff1fc0
  | 1, 0 => 0xd7dfc5fe3c042035f63101fffffc0fffffffe3c042000e60171ffff880
  | 1, 1 => 0xffe0c4001cf82fffffff81f8c180028273a3ebec62e3ff83101fff1ff8
  | 1, 2 => 0xd7d8c406bec62e0000007fa881800fffffe06befe2fffffff81afbf887
  | 1, 3 => 0x28273a07fffe2ffffe3101fffffc0fc60c007fffe2035f7f17e70fef7f
  | 1, 4 => 0xfff8ffc6a2060000e7c17fffff880fff8ffc6a2060035f03100504e740
  | 1, 5 => 0xfc60c1f80001dff1e7e17e0700080fffffffffffe2035103001fff1880
  | 1, 6 => 0xffffc5f80001de35f631705040740fffffe3ebefe2000000efff8c1800
  | 1, 7 => 0xd7d8c406befe2ffffff100000077f00003bc0003801ca080e80507e77f
  | 1, 8 => 0x1fffffe2fc0e7c101afb188000003a014139d1ca09ce8ffff1880
  | 1, 9 => 0xd7d8c4077d05f03f183e81a881800d7dfc5fffffe21f5f6317f8f01080
  | 1, 10 => 0xd447c0394101d00000007ffffffc0ffe0fe07ffc7fe35103001afb18b8
  | 1, 11 => 0xd7d8c5febec62035f7f17fffc1fc0fffffe014139d03fffff81f8c1800
  | 1, 12 => 0x3bc14101d031e021005040740ffffc5febefe203ff83f80000077f
  | 1, 13 => 0xd7dfc5f94139d03f183001ffff8bf28203a07fffe21f5f7f1005040740
  | 1, 14 => 0x39f05ffffc7fe0aefcffffffffff001f01ffffc7fe3ff83f818f310b8
  | 1, 15 => 0xfc60fa001cf82ff1002001fff1fc0fffffe07e307d000e7c17ffffffff
  | 2, 0 => 0xc78085ffe307d03ffe3ff1f8c1f7fffffffc7e307d03f183e81fff1ff8
  | 2, 1 => 0xfc60fa00003801fffe3f8007300b8ffffc5ffe307d031e7e17fffff880
  | 2, 2 => 0xfc60c0000001d035f7f17ff8fff7ffffffe001cf82fff183e81f8c1f40
  | 2, 3 => 0x39f05ffe307d000e00101fffffc000003a0000f80ffffffff007300b8
  | 2, 4 => 0xfc60fa07fffe2ffffff170000003fffffc5f80001d000e601718f310b8
  | 2, 5 => 0xffe0fe063cfc2ffffffff0073e080fffffe06befe2ffffff101afb1880
  | 2, 6 => 0xffffffffffffffc0000e8ff8cff47000000000001d00000000ffff1fc0
  | 2, 7 => 0xffe0fe0000000000e7c101ffc1fc0fff8ffc7fffffffffff17ff8c1f40
  | 2, 8 => 0x39805c000380fff183e80000e007fc60fa07ffc7f00000007ffff1ff8
  | 2, 9 => 0xfffffe07fffffe3f183e800000000fffffe07e33fd1fffffff18f0f087
  | 2, 10 => 0xfff8fe07e307d00001c00e000003ffffffe07fffe2fc007c07f8f3f0bf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf210f102bbc8127e853e48befa14d0569024d2b4f9257df42ca0bd60db
  | 0, 1 => 0x5758ddf7bc97ac96a5836dfefbf6de7caf4d500078015d600000ad2041
  | 0, 2 => 0xa548f047fff8002820a9254105e925758d5c290868839e0a9254ad21b6
  | 0, 3 => 0x52b3d3186e76c397df428a10da14dff96fdb06f7877c60d42cbcfd7edb
  | 0, 4 => 0xa8a72a3d04100038803c00befa16d187d5b6fbed7ae97d70249fffe043
  | 0, 5 => 0xf7daf5d00006a439e0bd24befbbfdf7fbf7dd28078015c40001ff2dfb6
  | 0, 6 => 0xa5690007fffd7fd1d20001fffe16de7ebf6d803481257d702080001fff
  | 0, 7 => 0xff960002bfdebeea29fffe8e91a980000f6df3f5d36fffffedbf429e00
  | 0, 8 => 0xff5cfde2d0a6c915d634415008504e282a492bac6ffffffca8f510c506
  | 0, 9 => 0xe782a6df3f58003e852a49eef2000ffff0922fae6ef15d63400bfbc000
  | 0, 10 => 0xffff06d82f5812415a41b20001ef9a8ef2a7fd4b7ed9685024800d2a49
  | 0, 11 => 0xf7580007fcb56d81523531efb4000ffff020ffff94115d635f60001eba
  | 0, 12 => 0xffff024abac68a00003d70aef3af9f7daa497fef0002a29ca09fffe106
  | 0, 13 => 0x5758d0452f580015c43560104a145ffffd7da3806a43ea58000aef3af9
  | 0, 14 => 0x5fdeddf00006ae3eadcacfffffab8ffff0822fae6ef00003ffeaeb1bbc
  | 0, 15 => 0xa3021abac6a6297afdb60ad20490000fdb7d0a036c00001b7feb8504
  | 1, 0 => 0x5a96ddb52c152497d70249fffe443ffff0a6f3c152494840161fffe049
  | 1, 1 => 0xffff0002fff87ffffffe49f428124adef2a7a9086ac39e08001eff7efb
  | 1, 2 => 0x57580042bbcebe4000036c0a91a08ffff2837fef7efbfffc882aff6043
  | 1, 3 => 0xa8a72a2ffff86dbfd70001ffffe00a00000073f580017fff7fe3028b24
  | 1, 4 => 0xf779f7c82b4e9240208125fffe124ff7dffeabac68a15d63571514e441
  | 1, 5 => 0xa56906d80007edbfe5ab6cb52c1b6ffff0b2ffff8413dd63c51eff6000
  | 1, 6 => 0xffffddf00007bed1d235301008104ffff0a2afae00016853ffff428000
  | 1, 7 => 0x5f5c0007bfdfbefff780000ad3fff0000fde0443041a828c887716e567
  | 1, 8 => 0xddf7fff84916a58000aef20000000f495051910ea218a0dfefa000
  | 1, 9 => 0x5758d5873d1d34fc843c414001e0057dad5d7fff80095d63779cf05492
  | 1, 10 => 0x5ebd25d010910400035f7fffe545e7eb221fbac7ae00003400aeb1ab0
  | 1, 11 => 0x5758d5d290800015d63571fffffffffff2005453941bffffc934ad2049
  | 1, 12 => 0xffed4129517be1ab2d4000400ffff0b6abfd80039e0bd240001edb
  | 1, 13 => 0x5f7ddfed4539003fdf4001fffe000a8a72a3ffff851fdfec0014104402
  | 1, 14 => 0x8860cb7fef7ef96adc3efff2dfb618140927bbcfae39f2bd348e91098
  | 1, 15 => 0xa548f040041036e95a6893eef3e49fffff107908780017ac3ffffffedb
  | 2, 0 => 0xe782adb52b4f803df6bd754ad3edbfffff7dffbef927dde7cd3fffffff
  | 2, 1 => 0xa500f000041000bdd63c00b4281b4ffffadb710078039fae9b7ffff492
  | 2, 2 => 0xfa14f1000007c915fec1b7f429f24fffffdb0eff87fe95a7edbeef3e69
  | 2, 3 => 0x5ab70fbd6b6fd3417ac1b7ffffedb0000f248c3e85b7ffffdf20a90098
  | 2, 4 => 0xff5cf967fff824bffffd740000124a5eb06d80007db54a48165ef254b2
  | 2, 5 => 0xe7ebf497fffd7fffffff78b52c124fffff002fef06dbffffc11efb5e08
  | 2, 6 => 0xffdefdf7ffffed8000028bf46bf650804082000078000000087fefbf6d
  | 2, 7 => 0xff96f000034812417ac001ce91e98fa14fda73f5fb6ffffe9b7e421e20
  | 2, 8 => 0x5ca04d0051836e95a7c000042041fa14fb6ffae78200000125eeb1eb8
  | 2, 9 => 0xffffffffffffff7fdf7e480000124fffff4952f5f92fffffd71cf474d3
  | 2, 10 => 0xff5cf9252b4f820229c28e00001ffa5ebf24ffff87fc0000001cf05492
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 344 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 344 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 344 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 344 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
  | 3 => 1
  | 4 => 33
  | 5 => 575
  | 6 => 1347
  | 7 => 307
  | 8 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x508a65a1
  | 4, 0 => 0xf6929babc351a7ffc1b1bb82a0d4bac89af3cc10960f352b841df7d479b2d57e6c22d76068ab9c4e66a81669664f9ac55b923130592d018857b5aaca56bc07934fb0e6ba4f805c0c4f67acc143ded85e3ed6405932e22ecb2ea9431424de32eb1c77b5a0112ae9ca0fc1eab5099a00730966617708585f55063fd31205caee1e0214f4e0
  | 5, 0 => 0xeb8ff550eb7952e0ea521280e2932040e145d250e137c3d0dc07dda0db44b510d9d56b40d790fa90ca5f26d0c62f5920c3ac9150c39d32b0c3177c20c1d1d3b0c06307b0bc5c6e20bb158970b0c15de0b083fe80ac1b0090ac0b1e90a8f4c8a0a6914a909f5ae2e09d43ae409d1f872098d9f840921b678090d89e408d8015408beeedb0873633a08133fff071198af06f84af30681523a0670fc1e064c67ae05fa678505a12be005552a8104f932e604c3cfaa04a3e1e1048664b903ecad4e03573a1003397cbb030ef44a0251589d024d55da0214f4e00208c12901e0f8b601c5d6ca01b27a1b00ee2f9a008cf767007ec998004cc024002a5a39000f134a
  | 5, 1 => 0x2154a44c214d8e7420b4fce120260b9a1f8d44491f8d22171f578faf1f21fe911f16380d1eff11f11edcf69b1e41cc3b1e0bd6941d85073f1d4bf3de1cf338731cc330ea1ca123c01c8854931bf0bf9c1bdee8461b7fbb991b28fcef1b2261851b1c9f491ae126f51a7feb291a7521cd1a57c32319b9ed8c196db81b18b29c6818a78ffb18902f0717b3b25b17a881b61711b81916f151b51677772a1635d70415915b3714f56a8b14e17f6b14c1fbd414bcdf991490f3f613ff38a71377572213459e7e1321bbed1300283b12db218912c7958e12a81bdc12984978122c4ec81192d8f111841db2117db0671154838010ea3c0f101670cb0ecebafa0ebb1d5b
  | 5, 2 => 0x35aea99f34884d44344214053417868133fc203f33ef2d0733bf1dea333c32923337c3bb33078efa32fc675632202550321cf2b231e9092331b8ad853184c464317c0cbe311111b930e2303e30d9c37930bd5e76308eb1a4301dfb692fa20c1d2f4653d02e8031282e3ae20c2d24ee4e2d0fe83c2d0f6dca2c123da02b58beee2aef39fd2ae9b5832ad0f3a22a81aee22a5909092a342bb229e0a4ac29a9a44029692a6b29526ab0290cc5f128bf11b6280bc1a52657cc082615eb3b259fc55525500662252e722e2515df97245ef9c924236c582406296a23bb8cec23775b2e2368ec2923021e03227154ed2235578a21ff652721be5ed1219ea55a2198a64d
  | 5, 3 => 0x4940cf00493eb0fa4925923247fac99a47f5a45d47895471477e096a472e25f7468a8e9d46370a3c4605d09d45f1972d45b120294590c6b9447ac904446821454459ec894402952743d8e08243ba04cf434438f24250a9cd42235cc84209cac64181483f417dfc983ffd2ec43ff1a0cf3f921ff93f47ba243e928f473e6d591a3e4f63b23e4065b03df3d68c3dc610f83dbc107a3d6c7c5d3d50fdca3ccd8e983c51ab543b7e550e3b2730aa3b075c553ae291843ab7f2283a68c7b139971c163948fa6f392fb41a38e0499b38de4f3738930c3337a98ae0379d2b7137836b243759a6f0374d877a3744a0de3723928d370dcaac366e6eb4364e69f835e20e64
  | 5, 4 => 0x58f067f15851987e584d6a3b57c72faf57a10be557954a12578675f95759fad456f8fd8156e914d156cb415e56bc079356af85df55fb6d83558eccd9550d7fce550a649c549f29ed5493a5435466a2d953e04f4a538d5066536cb13752fb530652b9fb645217cba951be0d1351bccc64519769be51493b05512afc2d5062a8f65055857f5047167a4fd838f54fa04bcb4f8848034f6731104ed383dc4eb6c9f84e1cdfdc4e0d99244da76d924da66b954d2dcd814d030b484ced629e4cd223664cb47de74c3105b04bfc826d4ba7813c4b9e12204b9b6d994b97c2344b67e71f4b09ad894afdc8d54adade164ad8c72c4aa2ff0d4a99ab074a63319049f27232
  | 5, 5 => 0x6e17f2426dfba23c6d897f586d5103fd6d27b5a96cb408956bcf4e116af3a29d6a19ed956959c60e6933e934692c342068753722685059cb6827ab4367896c226782717166a54ba766a243fc6635a3b165f072cc6505fd0664837e39645efea8642830f263ebf4fd63db31176373dbe2635207816344e0966337d63163312a6063058f6962cc413c628719626246bd99623f7186612db62360ed763860a11cb9602dc6315ffcdb395ff336055ea91dfd5e407e805dd874cb5dbd56f05dac05365d637cf55d4762405caf54ce5c6117535be893865b1455405b13a9205abd51d95abc6c335a5a12855a4edc9659fb165f59dd415459ab6db5592a8fc258f4c9ea
  | 5, 6 => 0x97797efa960a5e719505d59492d74a2392b4184b9293e7f79226c0e68f1d9bd78e6344938df262dc8d9dd2148bceecaa8bc1081a8b51929988c0f0ca887f5fa987c7f15e872939208714730c86c2a628863629b6843cfaf683c73f2283b89fcf83835ee883631977835d2d70821e3e9f81c7124281bc74f081bac75a813e571a813b36f280000b5b7f482aa17f42e4577e8c38287ddad2477c80d3b57bb1ae2d7b9fb09579dc97e5799a7478793651317928e5a47897132477f22e0277bca925777f1efa76e8c13776cf8574769407617500dd2273c83a77738a2895737a7e427335e35072d4075a725c00d071ca52837090d91e705f695e6fa83baf6f632042
  | 5, 7 => 0xbba640fdbb08f0e6baff0be2bab2a078ba9d01ceb84492dcb8305050b7f91de5b73e1821b6e9ae83b6dce9aeb41bdfa3b3b8c016b2e59a62b2488630b14052adaf6d3e9eaefe20e3aee57321aea53c93ae57b034adf0fc51adebb4f7adce6b95ad1cd2deacab8d40abea8af4aa446143a9ea532da9e72701a912afb1a8b26c47a8b0e1c0a80c71c8a7f05cd3a7382258a7130c81a6d3b7ada6bd876fa6a56f38a6434148a5fa7e7ea5c0e79aa4e77caaa4ba147da24f5adfa14070aba04ff8e39fd9f58b9f3b3d5b9e66a4449d7d35179c78908d9c62640e9b44aa669b194f0f9ac971ba9a5327d09983df2e98b3bfd598544adb9838f87b9805d97097cfb070
  | 5, 8 => 0xfe6dc03df9e8dfe5f904c419f763577ef74ad510f4e0393df2af19f8f222d5cbf1d1cca8f1c88927ef00a320eea19148ee826c52ee3e19d1ed2e9edcec64c488e843cbaee4b4aea0e4a5f361e3bc1a96e28cb20ae1a6fb5de0fa09f4e0803023de9bb1d2de256cf7ddcf99f1dd8aea58da6fb8e6d8f0e129d8db36c8d6c55152d49c1cb8d43cb757d4268c8ad3ebdf9fd251ed1bd22e13e2d1d41b05d1771df1d12d2ce5d00c3e94cfdb4f3ecead46cacdfcc61fcc627e79cab1613aca3c4cfdc91442bac8b3cb16c8020eecc6fbd4c3c4e1d161c346a26fc1e36d3bc1a9de49c19ef92dbfb61603bf1ea51ebe7f1274be126d87bbe81b93bba87392
  | 6, 0 => 0x63eb7a706289bd105e3baf605d9187d05af9fb50597482605920706058920430578eca70576f2400522db570501bce804f932e604ef4e1e04d8e2510496729d048638f10484ac0e04519789043c24ca043b779204362bd2042f0bce041b88120407a18803d1223d03c6217203732ac50371216d0366772f035f4dfa033350e50331a536032543680304abf702f920e902deea2202b3f8ad0292e66d0263b1dc025bfe2e0247f1ca01c0ae8f019c5a750166476d015603850147b4b9014135420123ab7c0116b0ce00fbf8c200f7b9a500ec9e3600e9e491004cc024003a1e99002d767a002ae3a6002ac174002a5a3900247b98001d64ce0007bd270000846c
  | 6, 1 => 0xd1bbc8c0ce989c30cc8b49f0ca4cc5f0c8745c90c4d842a0c3b303a0c14f5d50bf2d4d40be272f70bc9d2520b8901290b768e190b5954f30b5655ca0b4b69700b1920030b065d900b04c0d00afd82840aedc22d0aec4b7d0aea6c850ae759fb0ade87150addd8b70ad9dba80ad57d8d0ac433dc0ac11fb80a71277e0a6110d40a60b3610a2d6e5f0a03e2b509f00a0d09e2bbbd09d43ae409a1cf430974d4bb090f6918090d6eb40904989008d8769f08a23f140886ae480871e9ba085f648708543588084bb88208362b98080ea58f07c8718907c0faa807909dff076c23dd072cd9110708096906eb4e7b06ca58fd06ca36d70691d5ad0663b02406525fae
  | 6, 2 => 0x14cd8c5714a74cdf14a587d1149dcd4b1495c97614731b46144dd2371424f7351417c37213f52d3d13db48e6139bd2e713775722137692ce134f0d691321bbed12b1852b1288ee2a12564ce2123fed9d12185c6a11f9edd011f92a8611f60c6911f3001b11ea0ce311c4836511a6142f11929912117fcf9b11704310114e76ef111ab21910e9d43d10bb400410827878107734ac105c62c110273c7210212a4d10145dc61008f6b60f8373670f666dd70f5d0e780f528fb00f347ce20f0d163e0ef61f850ebb1d5b0eb9470e0e97e0e60e4cd1600e4ba4d50e2954430e2932040dfbac9b0dad0d270da5da0f0d9d56b40d9b2fd10d94723f0d7a72cd0d5e3aea
  | 6, 3 => 0x1e2ba0b81e29e5df1e2551cb1dee9d271d054f551c9ff0f71c9942e21c9469691c6b95021c64bfeb1c6200b61c57d3141c47feca1c3d118d1c2455471ba036781b7fbb991b716d8c1b4ac88a1b2ce8521b13165d1ae49aed1ab6e36e1a9cf7a01a4916681a0e1e0119fff1d619d95e7719cce36a19802313197de8f81949af151944f67a18ce8c0b189c944b18902f0718805d771867c24b183acace1830653d17f89e0017eab66f17e28e2a17e1c8d317b3b25b1791d099175728871743637d173153cf16f24c1216dbe4e816db1fc8162a946a15e753a615b974b015b85b3815b8324715b1772f159d9b0a1578c5de1540d8ab152a45d1151f252714e17f6b
  | 6, 4 => 0x264ad8be2640ee19262e6616260b7bf925c401ca25bdf92025bdec56259d6aed258fc2bd25758bb5255006622515df97250ab53b24cee5c124c5b80724a03484249eea0a249b183d248bac872463b4342460e841245240ba243c5d7924298d6924283fbc24133d5a240d8b8823d2dba62386ad3b235ed6af2356c57f2316471122f7a8222243e26922262aa02221f2852216817521cd1b8a21c99be521c6893b21a6895d218ecfe32180da6d214bc1e1212704b421011c2e209a6ae92075e4d5204e41f8202fbf561fdb47c61fbc84251fb544dc1f9db1c61f9cac431f8726571f16380d1eae7a981e939a471e59afd71e50a10f1e43dc321e3f79871e33f149
  | 6, 5 => 0x2d56fdb32d4e45dd2d36d6a52d3640172d2c60c42d2a35522d24ee4e2cde55712ccea50d2c7a799d2c56ab272c4f21532c4ec3cc2c4520992c3561912c0bd98a2c0031742bb375792ba3d6cf2b7976c32b5c14482b25634e2b00d0ed2aeb8bb02ae745dd2ad53dae2ac7ba1e2a7fcaa12a5ea3a92a51d5e52a4be9df2a3778832a143dd429e7804929d597f229c3318f29a354c329664358293ef0cb29215307290d5520290cc5f128f3123128d3472a28c483d028bbb60628b3d3e028a8ac5c289ee51d2891753a282de8702829bb3f27bebc3027a5f454279c250d2780e5cb277b6ed1274e91d926d4a99926cf288c26cd6db326b5479226792b22266f9321
  | 6, 6 => 0x353a101d352f2a30352342d8351585553513018234fa32fb34eccfe034a462df3498462a348c46db34868e87346e918a34637c9f343cd5553414ebf1340a509433f203b833f0837b33d80d6533be143a33a86128339fd5cb33752c4332f3ca5832e88c8232e6858a32d7035d329762ce325ff70832559be53253068532519b953235091b31faa9a731f5e56f319386a43182cd6d316f3368315e8b563152f94b31499c6c313b98a831255c9e311f3b2e30e4b5d730a12d1f308f182f307af95430647804301454702fe4f52f2fa473fc2f541d1e2f3e24ee2ed1494c2ed06dfa2e71161b2e0b8d202e0794482dd5e3f62dc80ee22dbe63ba2d8b7e212d5ca267
  | 6, 7 => 0x3e8876823e7614283e5b67f63e49a4933e107f0c3e0d4ad33df8dc6a3dacf2873d8944ba3d867f143d67fb903d5453633d4075763d03f83a3cf96d553c97dc573c7656ab3c6008eb3c15beb53b7e550e3b075c553ad271c93aa6b79b3aa316733aa0dc143a8071a03a490d123a01d00539ebd0ee39e7b28139e03ac139ab2092398e074e3983f2523972dd90396c74f2395e67b7391c7cb838e9325f38d448ec38b94b3a38732e39385632ac37f79a3137e2eb2137d3d8fe37d313a737b805f9379c315d378ab61237831b6d375e32e03759a6f03744a0de3691b31d36879611364529db3609956235e7b921359c7ee4358ef8db3574b1753571e9f435674793
  | 6, 8 => 0x47c4314947bdfd5c47306825472e25f74719465e46f7e27b46ec485246c9be1846a7f74a46912e38466d2e50466697ff465259b1462d7f5f46261df445bd03da456bffb4453ec3244535ec6644c0b87b44ab733e4489945a4478d07444686d62444aea39442da84d4413a47143abebcf43abc0d94324b8bf4319edeb4315d1d54309018e42f73de342e8a1c5429af6de428fa1804252b742423dd65e41d9e42241d8989441d1188c418dbb0e4188c1e54182401c41790f1f416bbb05412bfc88411f0aa040fdbf6140edfcf240bec12e40a32756409c6424409afff04053bdbd3fd137863fcdcd153f921ff93f6e5bb03f47ba243f40ca6a3f04b6753ee601e0
  | 6, 9 => 0x51543d5851493b05513f1292512422d9511a87ca50b93b9b5096caee5080b859505f848850321f924faf070a4fabd24a4fa4d6cc4fa2a9644fa04bcb4f8e5b594f6731104f5e53984f3d70c54f1b7b1b4f1921214f0dc48f4edb48364eb239ba4ea169a04e308bdf4e29ec324e18b1994d0e9fcf4d032f8a4cf43a724cc8a9a84cb1497d4c8880ec4c6898454c67d2ee4c66e3a84c5fb0ae4c52d1e34c25c57e4c17dab44bd22be64badc7c14b97c2344b84b4c64b621eb54b08739d4aeff2e24ab78cf24a9023c44a4e74df4a3e3c624a346a574a09f1ba49c04ff5498510814975830c4949bf5348fdad4348fce799489d7e92488542c24847ad404820e176
  | 6, 10 => 0x5abd08845aa3dacd5a87ab0d5a4a0be55a3c4ff45a3813d559f6b9fb59f696eb599be9b25966f184595f6189595f3bfc593e2a9e59300b65592d4ba458e6f25c58d652b458c26794586544815851987e57eef64457d58edc57c0103057a41dad577b86cb57715f4357647bd9572a14305719400b570676d7569c8b905684d0bf565fc1da5606e48855c6356e55b299f755b1717b559567db557356a0551f1e9055154a47550d7fce54f8657d54e24da654d5bf1154cec80d54c4ef5e5487e91c54863880544d4f7b53d382ad53cf60ba53ab9804534617a152e9ba7052b9446e524ef52152309315520444a351be297251aefe8d518b59705181ed3f5179428e
  | 6, 11 => 0x654e3a40653a50916525e0c66501036f64ecbd9864cff18e64bbdad164b2034f6464de7f645d1c3263fc720b63da273963730f5a6370377a634f6d18634a252d633877d862f7203662c36fa2627aa935623763e4620fc4fb620b40ca61d8d64f61d85d4c61c0daf561af845961952c5d61828d30613b2f79610083b860c0382e609daab8609c3e8b604b6eaf60439dfb603fd900603b7a2e6011f9b35ff03dda5fdbe46d5fcc59ea5f2fc5e65ef01b2a5ee7f2835e71de755e3309e05df775df5ded0eb65da972625d91efa65d8a2b5c5d6fa9385d5fd87d5cf6ce0f5cce308e5cc8b9795c865a945c6526c35c4f4d8a5b88f5fa5adf94395ad882045abeea00
  | 6, 12 => 0x721c2195715e6c8f712a8d657128548e70dd6c9770da04496fe9a6886efcc4b76ef093736eca9dac6e9002396e5dbf0a6e3b71716e10e3056de7fdbd6d9ceb7f6d897f586d792a416d5a53076d3f55556d1f6a6b6caf61d76c37d5ca6c3345d66bf2120f6bef31f66ad94e756aa7f25f6a68187f6a5f52f46a327db46a14ae516a01128c69c608fb69762fd46939965669375359689d909c689bf8ba687ad1c268753722685059cb67f5f4af67bbf1bc67b4616767a77f1d6782717167640716674d57656718c22366dd1aa566dc5ccc66d7558c66d4d2f8669f7d9c66961f4366780a5c662bd7b8662510c965ca473e65c2226d656c93bf65654ec165579266
  | 6, 13 => 0x7ac55cf37a6c2fa37a66340b7a61f4577a56e92b79f82a8c79e159db796a729a7946c29679317d59792fe1c6790be50578f1ea3878e12c6d78a2a6ce789b15007838e8117837384078147fc577d9829f77d957d077b5d4747718737c77145f5a76fdca2176ce0da776c87b4276a7fdce768c4d03767716f7767260c5760406b375ff193a75f59ad375efb074757c0c82752a849574cebeb774cd618274a19af57480d3d07477aaea74656a027449aafa73eb4b3a73bb450c73aae87673a7b608736c0bfb7368a1d6735aedcc731dd7b3730ba9b07304a89172f94ceb72c4604372bc718872b4b057728af669724c1b13724a2a05722aad517225db9b721ebf4d
  | 6, 14 => 0x8915e10888e3cbea88c5902b88c1c1b288a1d73687930d7b8772b6c78765ed6c86ee49ea86a1606886981ddb868d57718671f899863d8bda863d0f8f863b292a863508a8861d73d985b10648859e37c88526880984e6cea884c5da1d843580f283da8bdb839f2b3c832851d28320c26b831e15b782ce1d7d82ccbb3b829619e2827ee24d826787e281f6ad4781c2b0bc814d64868139100f80be40a580a5c8d68033d1dc7f482aa17f1fb5227f0f2a6c7ea9835a7db5bc987d9af01d7d9a5afe7d3134ca7d2e058d7d1a010c7c89fc9b7c8480f57c80d3b57c78d2997c6ca7c67c374c6c7c288b567c0e738a7bec798b7bd1b70d7b3a8f197b29f5077af0c72d
  | 6, 15 => 0x95646979955267ba9546424995442dcb94b3aab19483b40294580ad794565f73943c4328941b094e93fd2d4a93ca239a9387205f9348193993173b5d92eaf62692dc2d1392d31be092d02fcc92975b299293e7f79266911f923598879223d5e39220534a91ee814d91ea2d7e91c7c61d901e47c78fd54a878f84adbf8f83c5848f5b40ab8ec5d19e8ea71b518df0f1508dde44b68da3d0788d6238a68d3d197e8d1e03518d14c11b8d0173dd8cce682b8c6754258c52f7418c44f81c8bf12d928bce457b8ba6bf108b997fb58b703d3f8b1189a78afddda28afd054c8ae9c8388a51f6aa89c874a889a0e2df899ffd398998e6f28924a1b6891a9e158919d9c1
  | 6, 16 => 0xa569857ea55f001aa5321e2da4ce50bca4343ebda3f289aba3817cdaa2ce3168a28ed32aa208aee6a1f2bacda18c6593a18718c8a1609fb8a096d74ea08716f7a07c35af9fd341cf9f9ebb499f7e877f9f66b86a9f098a4b9ef9f4869ee863539eb8ccba9e8f67d69e5a5d4d9e19f32b9e1510ae9d7cd1db9d5a4f729d4bf3ff9d4921479d3ca2d59d11484e9ce688c29c78908d9c55d9d49c2602879bb4ab1b9b86355d9b503fd59b1746d99ac5089d9a7ca7a59a166b1399cfb3d09934b364989978c69878d25b97d2673b978b9984977c0db1976a5faa9757acf1975260269716b1ad96f16c4c968d9872960b80a895ab930f9578d28c956fa9a6956a02a7
  | 6, 17 => 0xb5213178b4783a4fb41bdfa3b3cc743bb381053cb3804ec6b355abb3b33cb148b2e81e35b2b9ebcab21b48f4b214bd4eb207fa7fb202e6e6b1d1db1cb157e592b12f9f37b127d7c9b0c3d634b0a9ddf1b0717212b068492cb002d1d9afc69275af6a956eaebc3a59adc8cf52ad44baaeac6d0390ac3d6788abe9507eabb03f0aaba1d269ab95585aab303c00aacb8ff0aabbcf99aa226dcaa9e72701a9acbe1da99b710ca94b9624a921f992a9034382a8fc8faca8bb6536a84eabcda82fb4a8a818b96aa7e69052a7e004aca7b6aa4fa78f0814a78e95c0a735137ca6f31f27a6de26b8a6561361a63f51c7a63e9811a61c0d4ea5ea0f56a5b4c229a5b3167a
  | 6, 18 => 0xc664e11fc5cbfa1bc53c3c96c50f0095c4d6283dc4b76331c46be923c459b9f3c32912cac30d3bdec2d01e82c25297b5c251d361c2449abac1e36d3bc191d502c1835c6fc15c52bdc13b0927c12d900bc11dcf80c1118120c10578c8c0baba4dc0b5dda2c026438abfc82773bf8267b0bee8cf14bec30c54bec1868fbea0830dbe7f1274be3d997ebe1acd47bd3be33bbd3bac22bc0de16fbbb68917bba87392bb724b20bad71f9aba9d01ceba8c992aba250151ba21c001b98e8086b849fba1b7badeb0b77afbd4b762f0afb73a8d19b71c290bb70a329ab7065085b6cf437bb6bbcb3fb6ae09a1b67e85eab60a4000b5f8c866b5f80412b5cfe029b53566ec
  | 6, 19 => 0xe0fa09f4e0ea08dee03c4506df902b21df43e59edeb59d76dd01e2e4dc80c987db89402fdb18e9badb13ea21db02b6dbda6fb8e6da246ceeda088b57d925dd9ad8534a6bd8344ba8d80e6651d7e00117d7d9ff22d7c9935ed75fe897d7051ecfd6c55152d6429e27d5e24e13d5d2f49ad5ccf633d5bbddebd57dd89ad545aa9fd4fa7943d4698a68d4268c8ad3cb0db0d1715c1dd16ada60d03b0044cfe24645cf43b937cd695c6dcd3a3115cc4d77c2cbc68da4cb9e3bf8cb8e3735cb7e66bfcb45f514cb3a316acaef72efcaea9644cadd1ad0caa7c88dca4256e5ca1ba124c9cd525fc98c361dc91a9387c8b3cb16c83c42f8c7f550e7c7bc2b52c71c8981
  | 6, 20 => 0xfea975f1fe7de9f7fcd350c7fc7b09e3fbc0baccfb3c6ec7fb07798afa007431f8055e75f763577ef6c3666cf66a606ef5b56dbdf58854ecf52bdc59f474bd4ff414f67ff3fab3d2f230784ef221bd0ff1e8a254f1c76e83efb42743eea19148ee3af611ee193378ed3243dded033c7beca0f1a5eb85ca54eb523aeceb06b406e9e03ddde9df7989e9be45b8e8af1290e8ab22afe7bfa2fae792b5e1e78ee26ae727b4dbe71e8bf5e6c3192de548a2c3e4f282f6e4d5a1dfe4b56395e4704c9ee4063d6fe3fa535ce3e47ad6e3cf3599e3bc1a96e3ad6dcce38c33f2e26c3903e2637627e22fdb2ee21a3f52e213913de20eb7c4e15111b2e122397de11d824a
  | 6, 21 => 0xffea265fff24475dfedf6b98
  | 7, 0 => 0x280cbdec2780884f2649ec7324daf21d22c1e95422474c8e2216817521c99be521c6893b21a8620b20bc0fdd205f4d0c202fbf561fc249c41f436d281f16380d1e50a10f1e2ba0b81e29e5df1c27b8bd1b8aa26a1b25f3a91ad5fb6f19b88af7199f394018808a7e18805d77184e1a8e1830653d1773a96916eb4bab162c9838162a946a15fb06b413f52d3d119c9bfc105d54730fdbc44b0e7383530debe53a0d9b2fd10d5df6510d0dfe170c74e5bb0c6da9dc0b9f98b20afc43060a03e2b5090f6918090d6eb408f6698f08211c8608088c3707c232ef078efde60752e6ef0728aace070d327e0675769906257e5f055409fa03558ff102ee6cc5001d64ce
  | 7, 1 => 0x569c8b905660260a564c93565606e48855b03962551e732d532816c452b9fb6451db39285081c56d4f6aa5084e94281c4dc3a3e64cee56dd4cd0e5334c6898454c67d2ee4c5a1acd4c17dab44bb75dea4696b5484543d86944e04f8d43932059431efabb4318489242b0cbf64298ab7f4207508d41690f40411917064043c9fd3fdbc0b63f63e2d23c94afaa3c148c7638df282538732e3935ca52d83523d7dd34a05d4034868e8733c4796133445ff732a17189327a6bcf3216e1eb3161aefe2fe39c9c2ec78b8f2e0794482d4ee8da2cde55712c56ab272c3561912b5c14482b490f632a4d930029bbdef92941749e29014be228b679ec28220329281e720c
  | 7, 2 => 0x894af979886ab2df87cc21bc8687aeb3863508a885a091e5839f2b3c81f029b781788a918140b06480abcf99804078108033d1dc7f162ddf7d2e058d7ce14cc37b72526d7ab5bcec7aa1ce377946c29679317d59778f0ba9776eabe075ff193a73ba35cf736c0bfb704feb47701649ba6e312aad6e245b706e1e5c2d6d5a53076c44dd8a6c371f126be43cfb6ae1d4516add4a646972d9fb66bb133665d9036665894a3464ecb1386410a77f63bbb514636bbcda62f72036620c88e161b03f6d618cfab161206503610083b85e59933f5e5072d55d129b915cc2a3575c2e03685b18a81b5a9c45fa599be9b258e6f25c58c267945876b19f57b612d957661a9f
  | 7, 3 => 0xb98e8086b8ac05aeb87c77f8b7e418d8b762f0afb74dab72b6ae09a1b5e349fcb58372c9b53566ecb4ae3198b33def40b127d7c9af59c7e4add8816dad5db9eeac3d6788abe51739ab95585aaabbcf99aa213212a9b34021a8c42078a8a88f5da84f12f2a78f0814a4a088c4a45b0436a44cd631a2ce3168a22f745fa1cb2f68a18c6593a0a2af16a05fc2c49f9ebb499eb86ca49ea754479d7cd1db9d4bf3ff9d0080ee9cf4740b9a610ae79a2d7b7f992a6f0b97d8addb97bb74b597ab739f965d278f954642499515d9ac92b47f709267748591cd3e9490eed1d090b3b74b90a071369069c14a8fd54a878f9570a78f5b40ab8c58e9438c461a4b8bf7695e
  | 7, 4 => 0xffbd0d8efd6f68affb43d8d8fa7302c7f62828bdf414f67ff1c76e83f0c4dbcfef882dceee9983a6ee994bf8ee3af611eb6ff03deb523aecea5995a1ea290f74e8df144be4063d6fe38c33f2e3828b93e269044ae214b9b9e213913de20eb7c4e0ea08dedec5635dde666465dbb99604d8344ba8d503f40fd4eb50a0d3b632b0d160a645ce8d4acecd3587facd2be1a2cb3a316acaea9644ca5afc2cc70ba5d0c6adaa0ac573413cc4821a33c459b9f3c0662372bf55ea1abc767064bc20aa84bc0693bebaa807cfb9f51aad
  | 8, 0 => 0xe269044a569c8b90564c935621a8620b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80080028804000801c40200214842010018005100800c000880400208804020020485203001880310080040028804140801c60200300402010020064900801002148040068804402000000e103001804010080000104400002000c4020000006101001a040100d44c0008c040002180402d50488030100000020810000000840000000000060000006102000000508000000020408000000c2000000000000
  | 1 => 0x1a20510080002038804004000c4020024006201000000108100011018804008018a402000440a201001900310080081200804004098040200000c01010000c051008000002840800000082020020408201001a2031008000a03880400280044020024440203000000000135450008c040000092200003000620100014011008000001840c002801c402002000e20100004031008000202880400090804020000040101
  | 2 => 0x40881800c5018804000010a202003240620100182601008004102880400001882020000040103000922410080000210404000019020200000c01030000040080800c932080400209804020000002101000000108180091300804000001c202001200a201000106010080041200805aa0100c60200028062010012203100800c4008804000010a20000310402010000c071008000001440000000142020000040102
  | 3 => 0x10207100800c90088040042980402000008510300000240808000002440400000922020030406201001022010080085038804006498040200340062010018a6210080050028804006808240200000411010010a03100800123008040020804402003240e20100188051008000002840c002881440200000811010010801100800d0204804000011a206002400e201000006488080000304404000801440200000c5101
  | 4 => 0x84300804004201c40200000081010010a01100800c8028804002080c40200314c8201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xb0a0606000601060a030103000109080000010706050004030201000000
  | 4, 1 => 0x1
  | 5, 0 => 0x303051810031716151401051301000013010012110010000f0e0103020d050c
  | 5, 1 => 0x1e000000061d1c061a0003000619001b00001a030d1001061a00000100110619
  | 5, 2 => 0x32000001b1b060000012311211722001c00210305101f001a00062006061f05
  | 5, 3 => 0x300002a00032b001f002a010006291b03061000062827261022060125040624
  | 5, 4 => 0x6002b1a282b00000e1b002330062f0e05002e002d060201030100062c062b06
  | 5, 5 => 0x600100033000000050305062b280032260904001931000400060000140606
  | 5, 6 => 0x200000306000f000605360003000310050035340e05000b00000503011a261b
  | 5, 7 => 0x2b1e00101e2d0705041a0005390f37380114061c0e0003000232061000053706
  | 5, 8 => 0x1033f00053e0106000601043226003d3c093b0029261b002b043a2226320600
  | 5, 9 => 0x605172d2b00000606002d0000002b410700063f060609251f001f3a1b000340
  | 5, 10 => 0x303062e4326030603001f2d231b02001f1001421f03000604003f06250f0504
  | 5, 11 => 0x344030103290300000c1f431400000e3b030600050001000506000605
  | 5, 12 => 0x6140000030305010026031e26061d050103263b4506111c142c032b00430100
  | 5, 13 => 0x3b00282b4300292803140601050610061100041f4701001901002c0006462600
  | 5, 14 => 0x628393b263301062b0f0006000006010014321d0049004903061d480643062c
  | 5, 15 => 0x6000511002906003d4329261d000000380611001d000101050e003e0000
  | 5, 16 => 0x1a01290010000500013b0f06481c2d1c00051103050432000010194a11002105
  | 5, 17 => 0x482801053d0300110500164321110011003e00000614284b0301113e1d0500
  | 6, 0 => 0x5003f482005413a060032002031344e00000500004d2011000003050005054c
  | 6, 1 => 0x5013f52000005521f340051052600412b000d010505000006050026504f0c0c
  | 6, 2 => 0x56000041000006411f1f002b5529053d000005320000050505342b1f54531f06
  | 6, 3 => 0x343d0000390003052b200526265900555900000029030c0541005832571c00
  | 6, 4 => 0x45c00005b055b2b00260005410500410005005a561a00001a201f0005002b04
  | 6, 5 => 0x34055e0006004f2b00002b000036050c0500052b1d3b00311d5d1f0034
  | 6, 6 => 0x5d1f0000346100340028032200222b600301005f50000005384d000020061000
  | 6, 7 => 0x50560531050012b0000061f321f05593400630c004162000503000532281f0c
  | 6, 8 => 0x6050000411f00410600484d015420005d002605050c00501f00000605580041
  | 6, 9 => 0x2b532b03056300052b054164050c20564d00052e000332341960221f050048
  | 6, 10 => 0x66000000002b066400010611000001340500001f65052b1100502626000000
  | 6, 11 => 0x1f002b53063200053103054d00001f000504032b056206040539050000674366
  | 6, 12 => 0x41001f0600341f6b004d2b3403206a691f29000c1000680310001f0034410000
  | 6, 13 => 0x555001000026320500051f34050500310020054d541f050c00050100000c046c
  | 6, 14 => 0x600004150416d0303002b0600002000101f2041000510000e001f0034600005
  | 6, 15 => 0x6f1f05006e5604000668360605050000530000050020066a051d531f20050441
  | 6, 16 => 0x3052e19340000710100346805032b001370390e34000005050000410506412e
  | 6, 17 => 0x5065505050003002b001f72054d1f0c2b005003320100680500000005060005
  | 6, 18 => 0x5200500050054150230334000005002903051f00007300260000050050006a
  | 6, 19 => 0x1b2b03260001147450003205000050002b2b1004053e000034002b000055
  | 6, 20 => 0x50c000c06322b0c05410500022b03260000200c261000000006434103050534
  | 6, 21 => 0x1f1f0505000360001f000000005d344d014f0505000041063b41562800111f00
  | 6, 22 => 0x20340563431e5d7600007543055305263700002b552b2650005034010059060c
  | 6, 23 => 0x6e320c1f00050000002b5005000571112b054100260506062606500005110048
  | 6, 24 => 0x782d053e0500000c1f0e531377006a0034052b004d00582b63000029592810
  | 6, 25 => 0x34057905500526000000202b0604000e00000000480500580006413434050600
  | 6, 26 => 0x2b05004f5305000005050000261f1f4d050c52346e4f29006e05002b0e002b
  | 6, 27 => 0x530555682b05004f00341f00060062595f001f34261f14050571140006502b2b
  | 6, 28 => 0x701f68500026005800002b1c10001f00000541005605050005367a0500000506
  | 6, 29 => 0x5f2064590600000100532b1f00015f4f340505222b7b004d4d031f34340036
  | 6, 30 => 0x413a0573050000782850057d00050559287c0f0023001f0e2b23000006050001
  | 6, 31 => 0x48000c5600501f29002023000c017e2b05590000001d0000340656261f050059
  | 6, 32 => 0x41622d000066001f0100000005000000002656005f2000002b001c5d26000500
  | 6, 33 => 0x41527905052820004f500500000000260c050e0000260039002d067f4d501f
  | 6, 34 => 0x29003e0500680005050005004f800605000301001f052b50050617052b000c05
  | 6, 35 => 0x50004d0100002000040003017a00501f141f1f5300005b20000600261f05005d
  | 6, 36 => 0x82342b340000055306053b000e622b002b50052e560000814d194d00010500
  | 6, 37 => 0x2f5d000000410400002e7c006a20000010054d00840023018301114105014d1f
  | 6, 38 => 0x2b4d0000560c002b0005010400000000110c011f001f1f1f008500000055004d
  | 6, 39 => 0x34051f0520261d0000005000002b2b0556501a5000002b0500340c001c1f0334
  | 6, 40 => 0x15b051c4d1a002b2b6a1f0500004d501b003400003400530050000500003e
  | 6, 41 => 0x500344d3400000505038611506200003450005034004d5034620000054d50
  | 6, 42 => 0x110501
  | 7, 0 => 0x500000052b00000005555568001f00001f1f002b2b4d00000500414100050005
  | 7, 1 => 0x5054d05204d4100411f591f001f001f0005052b05606005620034053450051f
  | 7, 2 => 0x1f2b1f2b000000341f002b59051f701f1f1f0005051f0500051f2b6300005d
  | 7, 3 => 0x1f051f0c5900341f00051f00002b0000501f50050500701f2b000c560068681f
  | 7, 4 => 0x5531f1f052b1f1f4d59001f1f05052b0556006205795d50051f1f4d00052020
  | 7, 5 => 0x6005000000050c2b1f1f2000000562005000002b004d00414d05001f006300
  | 7, 6 => 0x53456051f002b1f0000054d550505052b0c00003420001f6205051f41001f1f
  | 7, 7 => 0x50000c002b4d0000001f561f001f63050000001f2b0500001f2b0034000000
  | 7, 8 => 0x201f1f0005051f1f05505605055d0068050c1f2b3400000000001f05621f0050
  | 7, 9 => 0x1f05002b1f0034621f055000054d052b5d0034
  | 8, 0 => 0x1f1f1f1f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 48 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 458 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 458 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)))))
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
private theorem z6_816 : ∀ i, 816 ≤ i → i < 825 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 816 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 825 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816))))))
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
private theorem z7_224 : ∀ i, 224 ≤ i → i < 236 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 224 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 236 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 20 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 20 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_31

def target (x : Fin 6 → Bool) : Bool := (5787401474763717628 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [12, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129336__k11_aux

theorem PEqualNP.Outside.V_meta_129336__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787401474763717628 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787401474763717628 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129336__k11_aux.upper, PEqualNP.Outside.V_meta_129336__k11_aux.lower⟩
