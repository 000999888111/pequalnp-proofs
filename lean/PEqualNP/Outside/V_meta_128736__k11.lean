import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128736__k11_aux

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

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0xf5f5f5f5a0a0a0a0f5f5f5f5a0a0a0a0f5f5f5f5a0a0a0a0f5f5f5f5a0a0a0a0
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0xffff5555aaaa0000ffff5555aaaa0000ffff5555aaaa0000ffff5555aaaa0000
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x2a2a20202a2a20202a2a20202a2a20202a2a20202a2a20202a2a20202a2a2020
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x7575757520202020757575752020202075757575202020207575757520202020
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x77775555aaaa000077775555aaaa000077775555aaaa000077775555aaaa0000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfffff5f5aaaaa0a0fffff5f5aaaaa0a0fffff5f5aaaaa0a0fffff5f5aaaaa0a0
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffff5555ffaa0000ffff5555ffaa0000ffff5555ffaa0000ffff5555ffaa0000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x33ffffffff00000033ffffffff00000033ffffffff00000033ffffffff000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x3f2a20203f2a20203f2a20203f2a20203f2a20203f2a20203f2a20203f2a2020
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x777775752a2a2020777775752a2a2020777775752a2a2020777775752a2a2020
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x33775555ffaa000033775555ffaa000033775555ffaa000033775555ffaa0000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffff5f5ffaaa0a0fffff5f5ffaaa0a0fffff5f5ffaaa0a0fffff5f5ffaaa0a0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x33ffffff3f00000033ffffff3f00000033ffffff3f00000033ffffff3f000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x337775753f2a2020337775753f2a2020337775753f2a2020337775753f2a2020
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_37
def pairsG : List (Nat × Nat) := [(0, 32), (1, 5), (4, 5), (4, 36), (33, 32), (33, 37)]
def r1sG : List Nat := [0, 1, 4, 4, 33, 33]
def r2sG : List Nat := [32, 5, 5, 36, 32, 37]
def mpG : Nat := 0x3f
def pool6G : List Nat := [36426173390880]
def xsM : List Nat := roots_37.map (· &&& dom_37)
def goalM : Nat := goal_37 &&& dom_37
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2efdd135
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300000000c0000000c2200000022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 38 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30332
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39ba6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_37 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_37 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_37 goalM u ys) : RunD dom_37 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_37 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_37 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_37 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_37 roots_37 goal_37 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_37 goal_37 := by
    have h0 : isConstB dom_37 goal_37 = false := by decide +kernel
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

end S_37

theorem low_37 : Lower dom_37 roots_37 goal_37 4 := S_37.noCircuit

def isoMv_49 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_49 : Lower dom_49 roots_49 goal_49 4 :=
  lower_iso isoMv_49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 5), (1, 17), (3, 19), (4, 5), (7, 5), (16, 17), (18, 19), (23, 19), (20, 21), (23, 21)]
def r1sG : List Nat := [1, 1, 3, 4, 7, 16, 18, 23, 20, 23]
def r2sG : List Nat := [5, 17, 19, 5, 5, 17, 19, 19, 21, 21]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [25387937891589]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000f000f0cc00ccaa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8398b5297
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf9b19313ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S_23.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 32), (1, 5), (2, 34), (4, 5), (4, 36), (7, 5), (6, 38), (33, 32), (33, 37), (35, 34), (39, 37), (39, 38)]
def r1sG : List Nat := [0, 1, 2, 4, 4, 7, 6, 33, 33, 35, 39, 39]
def r2sG : List Nat := [32, 5, 34, 5, 36, 5, 38, 32, 37, 34, 37, 38]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049113624608]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdd6026d8
  | 4, 0 => 0xc694e452b6f5a4a59b5b93193ebe612c3e9727f5
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500000055ff000000aaf0000000f0cc000000cc00000000ffff00000000cf000000cfaa000000aa
  | 0, 1 => 0xa0000000a00f0000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x2409424084254746540454034
  | 5, 0, 0 => 0x25404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5dfa2c78e6407ff80fe7fa2
  | 0, 1 => 0xc20387
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad5fffd7aa4402afd5ac552a
  | 0, 1 => 0x52a285
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdea51488a711973976e5fe7b5a501a91059a1708
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 32), (1, 17), (2, 34), (3, 19), (16, 17), (16, 48), (18, 19), (18, 50), (51, 19), (33, 32), (33, 49), (35, 34), (51, 49), (51, 50)]
def r1sG : List Nat := [0, 1, 2, 3, 16, 16, 18, 18, 51, 33, 33, 35, 51, 51]
def r2sG : List Nat := [32, 17, 34, 19, 17, 48, 19, 50, 19, 32, 49, 34, 49, 50]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [56294994092064]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 3
  | 4 => 47
  | 5 => 21
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe3cd4d94dd6fc4cd0a156852
  | 4, 0 => 0xf990d8a5f913e3a7f6cf5156e6c72d68e48ad369da6857b1d6387781cc90d529cc3cd03ac5df4773b6e75c00b43e4641b2508c7ead55f646acd9a3b3a2ab07879bf0431298af6040983bd00a9251d7798f9bda3f8608439e84f4c753833d04886ce79cf161c3fcbe5c0e6a45587818bd5719b495564b80b04faf948e4c0f56a04bd1591947983aa54508472e4213af59413ab1de41107ce13bb626923b2684502d63caaa29f3e54e23965c87236823630d830ce7092a3aec0572b95e
  | 5, 0 => 0xed24b62fe49a92e5e0c5e078dc4a32a1cc3cd03aa20b34f19e9958d19c3a668198af60407edf20c877ee62684ae3d7b6459eb59a4213af5933c153712e5ade2929c5ac2a26366b082368236318e3986409463f30
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80008000800080000f0000000ff0000000f0000d000d000000005000500050005f000f00000000c000f0000000fa000a000a000a
  | 0, 1 => 0xd000d000d000d00000000f000fc000c00000000f0005000f00053000300030003c000c000c000ca000a00000000a0000000a0000
  | 0, 2 => 0x8000000080000f000f000f0000f000000000000c000c000f000fe0000000e0000c0000000c0000f000f000a000aa000a000a0000
  | 0, 3 => 0x3000000030000f000a000f000af0000000a00002000200020002c000f000c000f30003000000005000f0005000f0000a0000000a
  | 0, 4 => 0xf000f000c000ce000e000e000ef000c000f000c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x510031440cc20403
  | 4, 0, 0 => 0x8d006444534040853c04085290408a00640853c341402ce408a0c6428020e4085343408c280408c2834085283408020b408a24840801c64
  | 4, 0, 1 => 0x8d00840856c0408a00840850cb408a20341401ce408501a408a019415200e408a0184080217408020745952804085500409328040920084
  | 4, 0, 2 => 0x15400e4092006408501f40851c3428018e4085483414d00e409e288414a00e414a0ce40802c6409b0064445289409d280408501c4
  | 5, 0, 0 => 0x852800d4008500b4085280214008a008444214a0142155280558214a014214a00650022801900085340408584a014008528040a014a01400852834085280254214a00e5
  | 5, 0, 1 => 0x85007488214a0140085480409e14a014014a00e4
  | 6, 0, 0 => 0x852804
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe420e0fc7c390003d7f00fc3ff0a
  | 0, 1 => 0xe7f40ffe4031f518cf9ccfc03100
  | 0, 2 => 0xc403ff0c4039ffc7031c0fc2bf00
  | 0, 3 => 0xc3ffac400602ff3c6003bfce0a
  | 0, 4 => 0x3fccff3b9fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x520a05d7eaaa5aa97ea5aa1555a
  | 0, 1 => 0xafb415aa213fff58ce9cc500155a
  | 0, 2 => 0x523fffd2829ded76a1c8fffd55a
  | 0, 3 => 0x50cb5fad7e9412af35621aa94000
  | 0, 4 => 0x3fedf77bdfe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 18
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6f188c5f2da48a8f049a92bed24b62fe0c5e078de6ded5fd9ab9915b18ccb369e9958d175dfa4987316d6a0649ff7786114c29a47a6184033c1537129c5ac2a1e5155f60e190195
  | 5, 0 => 0x9e4f78d657b2db944b5405dd09277e36
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30003000300030, 1, 5)] (by decide +kernel) (by decide +kernel) low_49

theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300, 16, 24)] (by decide +kernel) (by decide +kernel) low_49

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 32), (2, 34), (8, 24), (8, 40), (10, 26), (10, 42), (16, 24), (16, 48), (18, 26), (18, 50), (58, 26), (58, 42), (58, 50), (58, 56)]
def r1sG : List Nat := [0, 2, 8, 8, 10, 10, 16, 16, 18, 18, 58, 58, 58, 58]
def r2sG : List Nat := [32, 34, 24, 40, 26, 42, 24, 48, 26, 50, 26, 42, 50, 56]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [64021757698080]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf746522af242a834b094577ba744a73a4feee4c73b1baa9816f83ed5
  | 4, 0 => 0xf242a834d800ff35d2fd553f914f048687ff544520264dad1bd657a30d863f3a
  | 5, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80008000800080040404040404040402828280028282c0404040404040400000000a0a0a0b41414140000000280000002800000400000004000000
  | 0, 1 => 0xa0a00000a0a000140014001400140000028280000282c04040400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2183214321732163245314332103
  | 4, 0, 0 => 0x21432ba842ba442ba742ba642a144ba4342a494
  | 5, 0, 0 => 0x2ba44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0c00cd0ffff320fffc00f003c00
  | 0, 1 => 0xff03c3c00ffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34c20cd6aadf321553aab9550510
  | 0, 1 => 0xdf52d7c20ada22
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 6 := S_58.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 5), (1, 17), (3, 19), (4, 5), (7, 5), (8, 24), (9, 13), (9, 25), (10, 26), (11, 27), (12, 13), (12, 28), (15, 13), (16, 17), (16, 24), (18, 19), (18, 26), (23, 19), (20, 21), (20, 28), (23, 21), (30, 26), (31, 27), (30, 28), (31, 29)]
def r1sG : List Nat := [1, 1, 3, 4, 7, 8, 9, 9, 10, 11, 12, 12, 15, 16, 16, 18, 18, 23, 20, 20, 23, 30, 31, 30, 31]
def r2sG : List Nat := [5, 17, 19, 5, 5, 24, 13, 25, 26, 27, 13, 28, 13, 17, 24, 19, 26, 19, 21, 28, 21, 26, 27, 28, 29]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [19838656840977]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe522fdc
  | 5, 0 => 0xd7376358b41bdfa392b4184b599be9b22583c69914e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffaaffaaffff0000ff00ff0055555555ffaa0000f0f0f0f0ccccccccaaaaaaaa
  | 0, 1 => 0xc0c0c0c00000ffff333333330f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x652b055210a5652095651085672105652145
  | 6, 0, 0 => 0x652105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf90ffbfff8003c03fc0aded28f900007f87063e726295212d7
  | 0, 1 => 0xf908080007ffc18d9d601e3e7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffae9bd2bfc0a94920fff5d36707164c7060956b6df
  | 0, 1 => 0x516738f9f663e3a6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf178adaaea902df21f16380d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 32), (1, 5), (1, 17), (2, 34), (3, 19), (4, 5), (4, 36), (7, 5), (6, 38), (16, 17), (16, 48), (18, 19), (18, 50), (23, 19), (51, 19), (20, 21), (20, 52), (23, 21), (22, 54), (33, 32), (33, 37), (33, 49), (35, 34), (39, 37), (39, 38), (51, 49), (51, 50), (55, 53), (55, 54)]
def r1sG : List Nat := [0, 1, 1, 2, 3, 4, 4, 7, 6, 16, 16, 18, 18, 23, 51, 20, 20, 23, 22, 33, 33, 33, 35, 39, 39, 51, 51, 55, 55]
def r2sG : List Nat := [32, 5, 17, 34, 19, 5, 36, 5, 38, 17, 48, 19, 50, 19, 19, 21, 52, 21, 54, 32, 37, 49, 34, 37, 38, 49, 50, 53, 54]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [60710287581216]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 4
  | 5 => 109
  | 6 => 117
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf719e405ef703036cfbbcf90312c96e1
  | 5, 0 => 0x885206a286e5fc7b7fc925a97eef005c7e5258c07d3221377cbfd4cf7c030c48785acab774e5eb3e6dcf52cf6d6cc1456b6c3f126ae7457c669a4d42658536ce5c02be105b9cbdc15a8bf127581ce07656f3f4c455c649e1550a510a54dfeab953a23c025308937c52516a684f81e8c74f3d31ea4bc8527141f758e93e6c270835e8fcce345eddf3345678dd30d2d2b930675cb1304642882ff16ec52ed4d8c02c7c8f4c2a6fcea8284bc0c9282ad8bf26faef2f26b3816d2641350525ee39a125bfdd6c2502796721dc2aed1ffa48281e674b74149093151403c47b13478ea81205513210d7a64f101bad780e2e1b740d751e1b0d62c6d6090ef819019e40ac
  | 5, 1 => 0xfda9df5bfcd45d86fba6b2a3f9d5a358f831d32af79fc622f0718f88eb78b91fe9e6352ee7f1136fe79e3ee7e5812b16e37e929ce20c4b9de1626cf8e085f5a2dded8d7fddd7d913ddb87ce0da3a6357d972cefbd818a8f8d647c573d5fdef82d4d0f88ad1cd20ffd0fce35bcfa1ef83c7555c86c51b144fc4f09bccc44df299c16f853cb43c02efb2815ddab10a90f1acffbdbdab88f0d4ab5e8a83a680ae8ba34be27996190a03956c00ba93ff14a98c679c98
  | 6, 0 => 0x917273a5910e8eb58f028b4c8b8dabd38a3b60988998297187ac81338739dd1682112b268202ddc97fc925a97fb17ead7e36a1b87c89c1b179d197a0792c266a7824b799765cb82774c71c5274afd82073a3229271523cd96ebff4bb6e9c74856e71fc026beba39968111a2b67d0e45866643a2463f25c0d63069edd62457c06602887c15c02be105acf0d6c5a3bd4ed56baafed566a035456438df5551d18f754cfd6d55496adee52f523db4dd5ab3144a985df416dcc4a355327d83262073831d366d82f7892332afc17e625cd91e922afdb2821ce839f216887d11df3a8581b3fc826186f05ca1617511114a6b2340fa80a5c065a08fc00d1709f007a1d53
  | 6, 1 => 0xfea998f5fc89f3b2fb295814faeab9ccfa7716b0f93dd9c5eff69d78ef735e98e9a5e9c5e96d8581e2e69821e0ba0062dd1e0fa6d85638f6d7dd32b9d647c573d49ae56cd3f12eded3806238d32be2dfd1cd20ffd07c4f65cfb70366cf4fe8d5ce7d3e72ca21c25cc8f59dbdc53e9485c4a0223fc16b656abe4f6e8cbc45387bb9c2216cb8d05902b437223bb2815ddab118545bb0da472bb0d47dd3acffbdbdac3a71beab52ddb6ab07f9e6aa84bb06a7f5426fa655bdbca52812d9a46c1a02a1b333609adf2fac9553c75a93679564928fca0c
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67d8f9f269bf98b147a3f876e66e21827567d0cec256811df355bbd1f444608fe23ed527902932dee327b801ee2352f7d61fde185d11927a61003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00330033aa00aa00aa00aacc00cc00cc00ccaa00aa00550055ff00ff00000000ff000000ff0000f000f000f000f099009900990099
  | 0, 1 => 0xff000000ff0055aa000000aa00003300330033003377007700770077ff005500ff005500000000ff00fff500f500f500f5aa00a000aa00a0
  | 0, 2 => 0xaa00aa0000000088008800880088cc00dd00cc00ddcc00cc008800880000aa000000aa0000ff000000ffdd00dd0000000055005500550055
  | 0, 3 => 0xee000000ee0000ff005500000000dd00dd00dd00ddff00ff0022002222002200220022f100f100f100f1fc00fc00f000f0ff00ff00aa00aa
  | 0, 4 => 0x5500550000ff000000aadd00dd00cc00ccff00f500ff00f544004400440044f000f000f500f5ff00ff0055005555005500000000
  | 0, 5 => 0xf500f500f000f0ff000000aa0000cc00cc00dd00ddff004400ff0044ff00ff00cc00cccc00cc00000000330033002200220000ee000000ee
  | 0, 6 => 0x330033f400f400f400f4ee00ee00ee00eeff005500ff000033002200330022cc008800cc0088ff00cc00ff0000f000f500f000f5
  | 0, 7 => 0xcc00ccff00ff00ff0000ff00cc00ff00ccff00ff00ff00ccff00ff00880088ff001100ff001111001100110011ff00ff000000aa
  | 0, 8 => 0xff00ff00ff00aa000000000000ffff00aa00ff00aaaa00aa00aa000000000000aa00aaff00ee00ff00eeee00ee00aa00aaff00ff00ee00ee
  | 0, 9 => 0xaa00aa0088008833003300000000ff00aa00ff000000005500000055ee00ee00cc00cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6242884040438640404284406080804
  | 5, 0, 0 => 0x380808636a0c11a0a1941890a1892980464286506242861ca601012e59418202543282025030a5060430d26a0430d2429418212186a8202442905063c0850ca0430e1a2941010c30528b021430a5
  | 5, 0, 1 => 0x62c09d0ca0c1220a1941013a4052a104042a05062c0862ca0c09f0a4141813a409282025880a50604e8e20a0c096204941820240da810a1898a5060471620a2cf010a1941090a1852830404e965
  | 5, 0, 2 => 0x60809d0ca04f850c2941821274328b021480a5060431626a04316242941821218b28348242865040431b14a0c1190a4140861c5852980404a175060431b24a0c0861c6d418b02406a830404ea35
  | 5, 0, 3 => 0x56080aa20a0c5812c41418b0214328304043295062c4850ca2cf010a4141090a40528302143285062429024a0c4851c4141013a4432820214ba7506042864ca0c1014a41418212406a9c040430d5
  | 5, 0, 4 => 0x6080b220a0d8810a4141013a4482ae021430a506098050ca0c1013a414182127482830404b105060849620a0d2090a4141825e14829e0404290506b808520a0c1015a1941ac021482831604e905
  | 5, 0, 5 => 0x6047101aa600852e4941015419ba980214b8e50404e8614a0c101184141826c148283027431250405a9614a0c5810a4141813a18728316242905060808636a0da010a414c02025c6a8304043335
  | 5, 0, 6 => 0x185c042975060429026a0429024294e02021432810a3880a506e80850ca080b20c29418b02186a82024068a5060809420a0c1012ce54181203492b802143135
  | 6, 0, 0 => 0xac101541955830404290607081010a1981016a1430a606080c10a19a003040428660605a850c4981816a1430e6040428614fd9f030404316606f41010a419e030404286606080b50c3581820218b0a606080850c9d9d8304042866
  | 6, 0, 1 => 0x8e0c1010a1980030404e86556080850c2981820214346607141010a41958302143126000c1016a594182021869b606080850d11818202d43166560c0850c398c0304042906560c1010c359e82021430a606080850ce5818202143436
  | 6, 0, 2 => 0x6042862049800302147105300c0850c4981810a187106060809d0a198c03021430e6062c1010a19800304059065000d8810a1941c5040430d6000c10120354c020215506606080862035801804042975300c1010c358c0202143176
  | 6, 0, 3 => 0xc10128194c035c042866000c0861a494003021870d5420c1010a1995830404316606080850cdd8003040430c58a080850c29818203202866000c5810a194182021480d60008085202941010a1880a6000c08520494c02021430a6
  | 6, 0, 4 => 0x7141010c59818202743106000c1012c414182021480a606080862c4181010a1868a606080862e358c0304043166000c0850c4d40010a1890a5000c1090a1940010a1870a50608085544181820214b90600080861a295f037a042866
  | 6, 0, 5 => 0xc0861c5941810a1870a60608085208181ca04042866060809d0a4181c504059066062c1010a4181820214b10606080861a299f030404290606042862e4981820214349606042862e3981010a185436000c1013a415d8304043166
  | 6, 0, 6 => 0x6084850c4181010a18b0a606080862e599f02021430a606080850c6d8c030404a066420c1010a4181820214823600080862c2941816a7c2866000c5810a41418b02143106000c0862c495f03040430d6060428624298003040431b5
  | 6, 0, 7 => 0x182021434c6000c1190a19418202186cb6000c1090a41418202d42906
  | 7, 0, 0 => 0x300c1010a1995830404286606f41010a19818202d4286606080850c599f0304042866000c1010c594182021430a60608085541981820214317606080850c358002021430a5000c0850c494003021430e5000c1010c3541c504042866
  | 7, 0, 1 => 0xc1010a41418202143106
  | 8, 0, 0 => 0x304042865
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0e333ffe9825bf8cf331ffddf69ffc2000781ff80330f43c1fc3e6f1
  | 0, 1 => 0xf03ffb4f80980000730cce03d9f6ff03ffb4801effff30f7fd3f826080
  | 0, 2 => 0xffc20007f098243f8cf3f3fc260900fc004b07e007fff8080000059f69
  | 0, 3 => 0xf033c0078010003f8ffff3ff8400601c0003661e9f87f8fc3c1ffa6096
  | 0, 4 => 0x2cfb487e0025bf8cf331f87ffe90020c84661effa7ffbbed20000000
  | 0, 5 => 0xcc3d0f078098003f8ffff3e07ff08fff3ccc7f010000070000c1f8019e
  | 0, 6 => 0xc333e61ee7a3ffcf33de07fe0001cc3037f19e243f8ffc01987a1e9
  | 0, 7 => 0x31ccc7ffff803f8fff31fffff98ffd3048781ff9840030cc3ff84096
  | 0, 8 => 0xfffff4b000007ffffffd2dffa6000001104b7ffffe7bff4c12dffe799e
  | 0, 9 => 0x1ffa609001c00007ffff80000002d3ffe7998
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa349d72acbaadaa88f230ab00000ffe8aa4f89ff85332f03c40096c51
  | 0, 1 => 0xf13ff0a288ba8515770dcffff97effb7ffae800baadbbbf2bd6ab2eab6
  | 0, 2 => 0x55800000001a042a98f2b354479180480051076007aea9a2a9354d1549
  | 0, 3 => 0xf137d0a7db45526a9afab3fff97ef5594153667e178fbaf23d5fffffff
  | 0, 4 => 0x76007aea9afab3fffffffaa20884665e078bffa2a9354d1549
  | 0, 5 => 0xeefcaf5f89ff852a88f231f67ff1cffebeacd51044215770dce1d001aa
  | 0, 6 => 0x14153775e47abfedf77df6fff5d559c3535011e043ecffe399df81eb
  | 0, 7 => 0x34087ffffd77ecffe39fffff5dffebeacf8bff9540120883ffd15eb
  | 0, 8 => 0xfffffff8000028bd6ffd6cab2ea14001755b7fdffefbfedf77dfffffff
  | 0, 9 => 0xab0681055c8220fadff8502900293ff47918
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 77 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 77 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 77 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 77 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 196
  | 6 => 263
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x53458c9a518c533e517ea54c517b736e512c1e6d4f57658f4ee082824e0693f54ccd42af4baf03664b6ba3094aa7bd6e45773634449daf3643ab5f674380e6e44064bb213e29c0d63d20050d3ce5d4ee3ca844f0398cd465390146ef35897bd9356a32e53111a8f23010d62d300ba26a2c8258a42b8ba1be2b5278d72b29f6f32a8a024d2832294127b801ee23e0024c23ac06d52352f7d622b257692058882d1fde185d1f3d77f01f10330a163ac8bb120ca1b411927a6110f1d9f4109eab7a0fbf841b0f60a4d10efcb8350ee284900e1cb8e90c8ccfdc0b6da51709b7aed10917f063080fd4eb06e251ba0642cf5804c421a604a9ee01026e2b2f01350e88
  | 5, 1 => 0xabce984aab56b055ab49fdafa90019c0a84e93f1a6dc0be1a655bdbca644f84ba5e2e6eba58b3a47a46c1a02a12ce21e9bb89c9098b466be98a0f6c99349bf3692290c64917273a58f8c23eb8e0a4e468a65d9c68a2849c889562653887a739f879048bc8739dd1686fc4d18864426f9861ab049827b6f3c820ea89f805b802e7e5f0eb57d87a4fc7b64a89e7af1d1cd7a781f6b7a36fdbb79fa049d7825724276c21e4276852524765cb8277335e43e70b27d536e71fc026d4a7b90687680466839872866815e876411762e61039b11609c96b55c48c7f85beb59115aedabc0595391c256fb454656811df35656b7a25645176855e07d8654d8108b53d20a03
  | 5, 2 => 0xfc6186b5fbe51338fbc0e648faeab9ccfa627beff93b1d44f835c80ef7f7315cf75bdc30f3e6fcb7f0471705f038a141ee1ca843ec26b915ec0c8570ebfc4092ea680634ea590441e9bdae5ae897a5f7e793b512e771acb6e59b5ebbe40a2998e30ca29ee2c63db0e17ca09ddf97c325dd168679dc995013da218f78d98d02a0d717aff6d580fe3ad4faf237d3cdd285d3b39ee0d1707197d14c2529d03ebf67cc715bb3cad0e089c9d9e863c76a12cec02c59b9bd7f879dbc713771bc1b317dbb8a65debb5cb50ebad3905db8e8aaebb7af7baab62e8b79b59fecddb1913521b151cf4fb0e96bdcb0de8765af5dab68af4377c3ad6523d8ad282abaacd5576c
  | 5, 3 => 0xff541501fdb93c9ffd536a39fcdbae08
  | 6, 0 => 0x3cdfb9a43c2019e53c111c863c031f573baa6c9a3993e2b936a95e29362910ed32cbe8e732a761763135faf82e91394b2b9008d52b4844bd2b02e9f02acabcd62aa13bac2a54025c2932dee3284bd6bb26930a92267978ee25dd97ca24cc98e72182bb76216efda020430dda1c0f7078196f7ac4183709d6180b7bd41760dd5a16cbdbc61570480013e4127213d1ffbe13a671bc1379cf5c12c3ee3b12bc9db91249c6e81103754510aca41e1085cab8105d2045103192430ffabc5e0fe011240cefa4f90b0410e409fa3b3c0778d18a066ea6de046f0bf603f2196303de45710311e4a202faf5b502524f200211824901f7fd8201e5f4470176ab7100804d26
  | 6, 1 => 0x78d1490b783eeb3e75a9ceb274e14ff7744373fa7325903172c2b7ec704b57ba7036e84f6fbbb0286f8fdf3e6f7eb70a6f149ea96ed249926e78821b6e01e2966de3f2776ddf7d246d263ee76b56a6106adaf0ae6acc3b5c68ed19c968c866b267e1c697663d2296659c91b36553873963cc237f5fd736de5f214d135f12804e5d68cb145d0008a45c49072359a155e65996289b56da9a82568436f955bbd1f453a251f4534ad11c53083dc55246f92351d9c0a151cff4275159c67a4f7878a04f3d47dc4e181c254bc8686349a9e3904973cb5a47cf14f8470025db46d497d9459eca23446534ef43306d5740c6c3393f9a6a393d7cca673d22f5d73d08c232
  | 6, 2 => 0xb0102358aff00714afbb20acae08dd4bad371f9da912d827a82ef62ba6bd2373a6a2efcea65d0e3ea5e2e6eba542467ea3c9ec13a32e1055a1eeac36a13b8999a0dd3c66a0550c9a9eda41989e84cc2d9e3895129d685ced9b079ca9997e9dea996aad23990c6155983974ae9519b07394a79c29941ee1eb92096e9e91f62c1391e8c0fb90aa02728ffb421a8f79c49e8f1cbef18d8b89ce8d251d198c479de68bf2a1508a68fb878a5d2de1869f6fdc863cd90784f7d11f84d010b8826b6df9811e803b8099102c8092c707802b286e7fd3c42d7fbddc4a7df95a5e7dc654b37dac210e7d1de78e7cd87af27be4219c7a847ae57a37419579ebcb45790761c8
  | 6, 3 => 0xfab4a6aefa5cabccf8c743faf861e2b8f4fec6eaf4ed033ff365db08f0ed9ce9f0447a19edb8bde4ece08e9decb5009bec090fb3ebabc705eb919360e9b0a380e81cb3e7e80e2744e7e4b306e6c747f5e6a16543e55b1352e540dfade25e28a0e1cc0034e114841cde1e2226dd9e58cadbfaeb30dba120f8d9d115ebd9c7a2bed891550bd887ca38d6f81230d54afb05d40b6283d3461684d1707197d071de20cfc39190ce10691fcc65f649c9d9e863c8be71d0c635aae5c5933e73c4dc379ec2e7fdf0c1ead472c1d0a0cdc0aa4293bf731e77be98f3a0be5bc154bde63789bc5f6c20ba154586b932178cb710b62fb4d44326b3c0ed24b14e5d99b024425f
  | 6, 4 => 0xff793b59ff3c613eff1c5b1cfe41c9c5fcc6ecd0fc39995ffc045be0
  | 7, 0 => 0xf150752eede69525d1cd36f1cffad924bef1a836ba2e0454a5e2e6eb9661eed3963660d182092a6e7af1d1cd2659db28236d2b7b1249c6e80ed4e76f0893e0840322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8207042048052262100800000054088040202018804000308194402201801924024110080480011008400a201609804020a0388040001081a000e20160880402060388040000000000401034081c4030430480482071008180a20120814402800188040001080b14c42012090040212100804800710080000002
  | 1 => 0x182202003004040005080800801010001c2020031440400200808000610184182402810188048203100800c41016081c4028100880582051009040220160900402c10188052020900b0402201601004020000000522011008080e201000000064002880420031008080a20140080402000000100007081a0002201
  | 2 => 0xc11030010a20200324404004088080041101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2a489142648911204068f103870d182c50012200070c142030400080
  | 5, 1 => 0x50853a614952234485011007cf1d386cd162c509992260018185cb00
  | 5, 2 => 0x4434a2a1848022200088d4e3500e1a2842a0c082111a980a93c054a9
  | 5, 3 => 0xa4026509538d548c2a21a7880d3435593000150d30346a13018a96
  | 5, 4 => 0x2a3469600157001a653a35a3912c147150d44348aa04a910400046a9
  | 5, 5 => 0x50954051ad8e3548811000a78f9d22d0e9f32ccd3262c09af0060698
  | 5, 6 => 0x6e854a4
  | 6, 0 => 0x7815f3d7a9dea77af08ba78f13aa1a006800a9d53b74886b872e152a
  | 6, 1 => 0x849d121709dda74ee53a7720153b7105c057e14c8580fdc2768edd85
  | 6, 2 => 0x651057001d3b76e11211aedc8d7a9de431a45cb91a15cbb4ee21a7
  | 6, 3 => 0x44146bf7085da700edcb44ee1a0d1a15c3d4e31f1178a95114489385
  | 6, 4 => 0x84853a270a93aa70ee00d1aed13980e5e8d76f0cc14ef02a7329c2c0
  | 6, 5 => 0x1aa913a6835db800f553b7a0060d7af06b954f06a71afdc808685c22
  | 6, 6 => 0x5415cc172ec2a70b01fa74e888a718d002219080227c9dcbf54e46a7
  | 6, 7 => 0xaaa0bd1af13bb7ce02854ee4043003608c71093a74e9d14432e46a7
  | 6, 8 => 0xf553d70ed13c
  | 7, 0 => 0x2754a952a4ea952a54a952a4e9d52a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 2 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 3 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 4 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 5 => checkCutEntry dom_49 roots_49 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 109 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 109 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 117 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 117 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 32), (1, 17), (2, 34), (3, 19), (8, 24), (8, 40), (9, 25), (10, 26), (10, 42), (11, 27), (16, 17), (16, 24), (16, 48), (18, 19), (18, 26), (18, 50), (51, 19), (58, 26), (59, 27), (33, 32), (33, 49), (35, 34), (41, 40), (41, 57), (43, 42), (58, 42), (51, 49), (51, 50), (58, 50), (58, 56), (59, 57)]
def r1sG : List Nat := [0, 1, 2, 3, 8, 8, 9, 10, 10, 11, 16, 16, 16, 18, 18, 18, 51, 58, 59, 33, 33, 35, 41, 41, 43, 58, 51, 51, 58, 58, 59]
def r2sG : List Nat := [32, 17, 34, 19, 24, 40, 25, 26, 42, 27, 17, 24, 48, 19, 26, 50, 19, 26, 27, 32, 49, 34, 40, 57, 42, 42, 49, 50, 50, 56, 57]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [65125581070368]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 3
  | 4 => 63
  | 5 => 236
  | 6 => 176
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5cf2a6995337f62424dccbf9
  | 4, 0 => 0xfc286e58fb814293f3bc7b23f2ca7fc3f0d01027eafe44bde88b7510e684cf8ce336cc89db4e5a8eda2671dfd7c05570d6812412d36b71c8d0bca9a3d03ade40c4c3cbe7c17d090cc04f7011aee0972da1fd4e6a9e8e6c6c9d8ad9c699bf400c9520fc369355a889915a3ec99106c29e8e66805c89d03af089556178803c4ac57e7293f979a902d478a7f916735ff8916d887dd66d20490e680f374b5edc09a35c28ace1597c059d54461fe643127bd041f1d5333e2d6bc039f5f28339b32eab36a113ed33bb6f4732784c362fde9e9a2a4259f4280df947244f90cb2217a54e214656952072fd3c1ed167671c6c681b1bdf5d6d0845e9c2015937a0
  | 5, 0 => 0x421f50a941f2b24a3ec51ee33e7cd04d3d970af43d1d08663c427ca03c1975c03b43a99a3a593e1939ce784a39658877382dbea5371fddb635f56ada33af983032c64fe831ebfe9b312a17ed2fe8dac32f955e982ed6b0932b0d63ab29cce6dd294e2e5a2834717e281bcab1267ee4bb2501f908227e39012078eecd2072fd3c206b94ba1e80bda91d012ff31b1366d01b0b83d91a3eb4f81912fc01185952bc1736951017327fd515c7fb381396ab0811ee948b118daea710848eec0f9600ed0f4f57250ec24c770e37149c0e0e19fb0dba9dd00d183f170c1719d009a2140a0845e9c2061686e2053ff4f804e2a7a003a83cb802e6535602674e4101b603c8
  | 5, 1 => 0x7bf4df697bc6974c7af14cc37abaab4a79dcf68878dc498a78a3b3ab77b0be2e773146dc7625c621750fc00c73a2243f72b4200d71fa0dc270af6bb37001eef06f5f4e766f4b459d6ec0b1c66e6d359b6e428dd36c965c866b8ae8206a5d5bd868a4bde0679ea99366be24726587b1f464fa7e5e63cc6a6f63b3b5ef635267e1628d6e4962355d44600ba5065f9ae7f25ede0c0b5cdbcc015cca211e5c069c715b794efd5b4a06aa57e81b3157a93737560e6c1355d9ab8c550c100e523c101d51e1209a51bef8ad50b30cab4f4e51d14ee71cfd4ed4aaeb4ea3700b4de777ad4d6f33274cd1334f4ca6f86a4c818a2e476b444446a0f435462b7d4e4297c0f7
  | 5, 2 => 0xd4962a07d25b61b8ced6a8e7ced64887ce60d17dce368324caa44fc5c7790d20c69c9541c68a05b6c6681df5c2de2cc5c2b09e06c17ab85fc16c48f4bfd4f28fbfc65702bd600361bca31a92bbbceac3bb7506a3bafb0415ba75676fba6df967b7a6baf1b7438426b5ba026fb34c1c3eb165a476af8742b6af86099caec7bfd4adf15047acee45f9acb4ac42ab4b065ba8a0e90ca6d485bca22a3ee4a138e57ba1036bfda06f62b99fe7d39a9e4990699ab70a529a64b75098efb2e29469010d93730032928f9d7191715b7691591bbd906dc8d08f5eac218dd4090e8c7d27608bbd116f8a975eb0881da86385136b86844252d8843d2dd383e9b1a88069bfe0
  | 5, 3 => 0xfedac6a6fd6aa59dfd4cf349fc630057fafa5a69faf6a147fae841e2fab748dbf9d2db18f945d06af923814bf8d513adf875e368f8577b72f55bd448f53d20dff51a150cf4d6245ef35cf8d7f2d4bbe0f223f341f17066b3f0bdabb3f0415244ef0b5d62eed2c783ed07e5c6e9ec5f99e97dba26e8fe60eae829219ae57ca542e3b2ff31e3ac8f3de365ada3e1ae5990e1a117cadcbc07badb8fe4d5db6d4315d98ee155d9817bb9d91be07fd677e492
  | 6, 0 => 0x5d6d0d235d38c3005d0e41fb5cf4d2525b31b68c5a1c091957dd6d685777458f53660379527dd6fc519c681a4ee98b7b47f8e99944c40fa444463641437c719b42ab7d4b4260f15b413a1e743f6479383efdfeb33cd82c633983e33f396d0f6e3956f5c438c9eb1633a9b2a931a80ded2f4793972eea463f2da41d8f2c4877812b11d46e2b0bc35a293946c1289ce54025f6645224bd8a78240767321f67255c1ef85bda1c4a60561c311d641c2b91e01afd6b9b1af15dc11912fc0118da6622183395d214ecd21f134e83c41230c03910c403841090bc161036f8d60fd568ce0e6d31dd0dba9dd00931029208ebf7d206b4a157065753ff0620e99a03891a58
  | 6, 1 => 0xbbd295a3bb78fa15ba75676fb91b6750b8ac1506b81bfaa1b5238496b2254702b0895a51af86099caf39fffdae44cc72adf15047aa267330aa1a58f5a828d88ca60b8ae6a576a76fa3f04d9fa30732c0a2c94220a01711039d6962a09d1f6fec9c1bdd469a098d8f961dd611959286bf93cbbcd992e607d591eb94d1912c7f738fff02ad8f97c61e8b8e71108a001e738902944a883e11d28715e09a832a31cd805168947f95e64c7f60166a7bc6974c7bb00366795292f67753fbaf76ae970973f2fc8a734caeea7010d4096d380ad06b7825c16b26dd0e69e39a5d696d0a1367df950a669ed06c61422f3f613f3a005ffd09795e119dbf5dfff0335dd032dd
  | 6, 2 => 0xfdd207b7fd1d9b12fab971d8fa95386bf637d331f61500dbf33df63bf217d311f1474e22f0e9bf22f06fbc94f0504d65ef6113a7ef0b5d62ecb83ca5ebd3d567eb8a28b6ea01995be9abc6f6e8c92918e63fe7e1e52f902fe527ab90e519d867e3671ea8e22964c1e1ae5990e021f484de5ad10edd53badddd36efa1dcc9ce55dc502ae6dc3b20a1dad2ce01da90f8f0d8ba77a3d7fa04c8d0c36bd4d0b1d339cdf7ec3ecb4886e5ca59f0dcca1aedeac7dcca54c59e75ecc354cf67befa30b4
  | 7, 0 => 0xe4fac21bdf9b2bafd98da83bcf7e460ebb341e12a967b5099d544d899374a8b290a66f0b81e50c077d6da21878f12a1a6ecbae43638b81de5bafac8c4638bc033d562263104786800d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000c0d0c0d0c0d0c0dc0c0c0c00000000a0a0a0a0f0f0f0f0050f0f00050f0ff0a00000f0a0000c0d0f0f00000000a0a0a0a0a0a0a0a
  | 0, 1 => 0x3030f0f03030f0fc0d0f0f0c0d0f0fc0c0c0c0c0c0c0ce0e0a0a0e0e0a0ac0c00000c0c000000000000f0f0f0ff0f0f0f0c0c0c0cc0800000c080000
  | 0, 2 => 0xf0f0f0f0000f0f000000000f0ff000f000f000f00f0a0c080f0a0c08f0f0f0f0f0a0000f0f00000f0a0000c080c080c080c08c0c0c0c0c080c08
  | 0, 3 => 0x303030303030303303030300000000307030703070307c08000000000000c0c0c0c0c0c0000f0f0a0a0f0f0a0af0f00000f0f0000c080c080f0a0f0a
  | 0, 4 => 0xc0c000000000000c0c0c0c0f0f0f0f302000003020000f0e00000f0e0000000050500000505f0a00000000000030303030f0f0f0ff0f0a0a0a0a0a0a
  | 0, 5 => 0xc0c08080c0c08083070f0f03070f0fc0c03030c0c0303c080c0800000000302030203020302c0c0c0c0c080000f0f0a0a00000000303000003030000
  | 0, 6 => 0xf0f00000f0ff030f030f000f00505050505050505c0c0f0f0c0c0f0ff0a0f0a0f0a0f0ac0c0c080c0c0c08f0e0c0c0f0e0c0cc0c0c0c03030303
  | 0, 7 => 0xf0f0000000000000000c0c00000c0c303000000000000c0c00000f0f0f0ff0a0f0f0f0a0f0fc0c0c0c08080808505050505050000f0f0f0f0a0a0a0a
  | 0, 8 => 0xf0f0c0c0f0f0c0cc0c0f0f00000000c0c00000f0f0000f000f0f0f000f00005000500050005a0a0a0a0a0a0000f000f0f0f000f0ff0f0f0f0f0f0000
  | 0, 9 => 0xf0a00000f0a30300000f0f0000c0c0c0c0d0d0d0dc0c0c0c0f0f0c0ca0a0a0a0a0a0f0f303020203030202f0f0f0f0e0e0e0ec0c0c0c00000c0c
  | 0, 10 => 0xc0c0f0f00000f0f00000000c0c0c0c0000f0f0f0f0f0ff0f00050f0f0005000030300000303f0f0f0a0f0f0f0af000f030f000f03303030303030000
  | 0, 11 => 0xf0e0f0e0f0e0f0ef000f050f000f05000000003030303c0c0d0d0c0c0d0df000f0c0f000f0cf0f0f0f0f0a0f0af0a0f0a00000000000000005050505
  | 0, 12 => 0x3030f0f00000000f000f000f000f0fc0c0f0f0c0c0c0cf0a0f0a0f0a0000f0f0f0f00000f0f0000f0f00000000303030302020202c0c0f0f0f0f0f0f
  | 0, 13 => 0xf0f0f0f0f0f0c0cf0f0c0c00000000f0f00000f0f0f0f00000000f0f0000005000000050000c0c00000c0c0c0cc0c0c0c0c0c0f0f000000000000f0f
  | 0, 14 => 0xe0e0e0e0a0a0a0af0f0e0e0f0f0e0ea0a0f0f0a0a0f0fe0e0e0e0e0e0e0ef0f0c0c0f0f0000f0f00000c0c0000e0e00000e0e0000e0e0e0e00000000
  | 0, 15 => 0xf0f0f0f0c0c0000f0f0c0c0c0c0c0c101010101010101f0f0f0f0f0f0a0af0f00000a0a0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20a10c080066080803
  | 4, 0, 0 => 0x2a3401740e2000342c5468040e505804260828040e4888040e0880040e0800f40e380034043420a40e3400340e0860b4042c00a4120828040e0840040e083004
  | 4, 0, 1 => 0x1a0018a40e086a34268868040e080214044400a40e8010d40e00f834042000a40e0801e40e0801d40e08e0040e0860d40e08d8040e4400340e6810b40e64c004
  | 4, 0, 2 => 0xe095004041400a40e0868440e6811f40ea410d40e6868340400f8a40e080284326000a40e6811140e1400340e0938040e0930040e0802540e6810840e908804
  | 4, 0, 3 => 0xe09a00432cc28440e0870040e099004049800a40e2c00340ec440040e681054325580040e6812f40e0802e40e5568040e096004340868a40e0802b4
  | 5, 0, 0 => 0x2a2c03714a24a8500dd4399044402992a9c00a5325530014a1dd8d00dd43a032cc6a872ae80375001c1080081cc951ae54a8d6adc52b82a1403750ecc11100a1cc82100143996c00fa873255a8f5
  | 5, 0, 1 => 0xe086803ea1d8821a01439966351a873234003580fca8500a64a80502943992ad002872a15ab750e6598042a1ca801edd43956801f2800e08880432cc88014a1cc9500f543b31a001a873255e005
  | 5, 0, 2 => 0xe64ac500a1ca8d84dd43b31601ba8732cd38050e659a600a1d982007d4c954c1402c07ecc68050e0868014a1e20d00dd43990c021a8732545c250e660b400a1ccb6007943992a6daa800e340034
  | 5, 0, 3 => 0xe64a8094acc10d002940070400fa49325428050f0401f6ea659803e2943992ad4f28732cc02850e564006ea1cc91010d43c72a2daa87320801f50e563006ea1ccbb1a0143953601ba8734659915
  | 5, 0, 4 => 0x86801481ca803cdd608d00dc5287325405050ecc6809ea55a006e2943992a027287325668050ea4cb31aa64acc002943955e01ba99043400a580fcaa700a1c10d0a0143992a365ab832540215
  | 5, 0, 5 => 0xe64a0d00a1cc958c01439966342287320828050e68cb33eb00a8d015543d41a021a877e0868050e54580a6ae0c954e0143a466340287a40868050e64ab542a1ccd11a0143b30414028733106805
  | 5, 0, 6 => 0x3255e0014a1ccb300ad43992a9daa87325533550e68c821aa1c10d000d43950085ba870434043580fca8d6aa1ccc1007d4c950a1002873200fc35001c1050081e08500dd439a66086a99661400a5
  | 5, 0, 7 => 0x3255a9f14a1cc95007943992ad54299823400a50e68cb35ea64ab400294c8d010c52992a1405850e56b806ea64aa60159439966b002800e6810d480fca8b00a68cb31a2943b36801ba872a2dab75
  | 5, 0, 8 => 0x3255d0014a64ac500294a803edc528732cd90050e540286ea659a600294399821402878e0868050e6428086a1ed8d00dd43b32201ba8734659855b466c8d00a1caa700dd43954c01ba890e086805
  | 5, 0, 9 => 0xe64aa600a1cc95370943b3042c02992a1405d50e64ac23ea1ccb310014c950ad452873256b805325400f14a1ec821a01439966180287043458050e659b400a1cd191b0d43992b7002930e086805
  | 5, 0, 10 => 0x3254d8014a1ccb3182d4007042c02192a3610a50f045806ea6598b002943992a01428932cc28052a1403714a1cc82160143996c3402876600fb750f046b56ea1cab46add43951601ba8733786805
  | 5, 0, 11 => 0xf5198d00a1cae500dd6d073244028732542c250e6720d00a64aa66a294395682c02e32a3406250e6599000a1cc950185598d00dc528732cc00f50e086806ea1cc95c0014399be440299663420a5
  | 5, 0, 12 => 0x7e54680d0a1cc95019d439a6635ba87330458052a9803714a1cce61a01439916021a992a1400a50e6599b00a1cd19662d4c950078528733046b550e64ab46aa1d98500dd6395160052992abc00a5
  | 5, 0, 13 => 0xe64680d6a1d98210014c95008452870434880580fca8d84b01f95007d60070434028732cc60d50e55a9f6ea1ef821a014c95d4005287325748050e55a006ea1c68086dd43992b30028704344005
  | 5, 0, 14 => 0xb41c10d00a1ccb3007976951a036287325728050f05a006ea1e3b3160143824434028732cc01d532545b514a24c950ad5603f2a6c028724cc6805
  | 6, 0, 0 => 0xe65f954e018c951a0056c60e546803edd8007346598d50e64a8b00299c192a342806121cc950a0183992a3405d63254680155980192a9800a58e64a8d00298399663404360e64a8d6a299c07325428060fb8c951a01800732cc2805
  | 6, 0, 1 => 0x3254684002983c732cc68060fb4c951a0183992a3058067065f951a0183992bc068060e64a8d0ad5b78732546806121ccb31a0183c7325428060e546806e2980073255a9f5325468b0029800733046805001cc956801400732340435
  | 6, 0, 2 => 0xe64af11a01800732542b55001cc95003d4c951a01b8a60e659d91a018399663458060e5468500dd83997e546b560064a8b0029400932542805001cc95740140072a00fb750064a8d6a294038325428050e64a8d015583992a00fb76
  | 6, 0, 3 => 0xe64a8d0079a00732546c260e546f500dda007325401f6001ccb3160143992bd001f6001ca8500dd43f3325468060e68a8d00dd83992a1403760e64a8d01a183bf2a3403760e68c95160180151a01b8a50e679151a0183997e545806
  | 6, 0, 4 => 0xf1cc95160184872a3403768064a8d00298c95e83400a60e64af71a0183f6325468060f1cc951ad59c072a340376121cc951601800766340375801cc953601839966340376001cc95360143992a306806701cc951601848732546b56
  | 6, 0, 5 => 0xe66fb31a0183992a9868060e64a8d014d8399f0546806da64a8d002983992a3402360e64a8dea01a007325428060e64af40a01a0077e5468060f1ca8d00dd8007325401e50e64a8d16d580078e5458050e80c951a01800732557805
  | 6, 0, 6 => 0xe64a8d01e980072a35ab750e546806f89a487325468068065f951a0183992a35ab76b41ccb31a018c951a00f8a60e64a8d00a1800732545b55f21cc951a018007325402150e6598d220183992a00f8a6801ccb31a0183951a2c0376
  | 6, 0, 7 => 0xf81cc95160180192a00f8a5001cc9500a143992a1400a60ea4c951a019c073255d0060e64a8d01b1800732cc8805c61ca8d00dd80072a2c03750fecc951a01800732553805001cc954c0143992a2c03760e64a803e7980407e546805
  | 6, 0, 8 => 0xe546806ef983992a340586801cc951601b1873254680632fca8d002983992bd05806801cc951ad58395683403760e64a8d018983992a3420060fccc950a01839a325401f60e6598d002983997e5401f6325468500298399663401f6
  | 6, 0, 9 => 0xe6608d00dd8487325401f60e64ab400dd83992a00fa86801ca8d00dd8399663428060e64aa60029839a325578060e57a0d00dd8007660868050064a8500295c07325401f60e64af70a01800732cc01f53464a8d0029839966086806
  | 6, 0, 10 => 0xe64a8d6a7d84992a3400a60e64ab41a0183997ecc68060f48cb31a0183c7325401f67064a8d002980000e086804f81cc951a01800782340375006598d0029439a32542806325530d002980072ad00375001cc821a0143997e542806
  | 7, 0, 0 => 0x1cc951ad543992a3458060f1cc951a01848732546806701cc951a01800732cc6805001cc950a01439a325468060e65f951a0180192a3400a50e64a8d0a018007325401f50e64a8d002983992a3401f6801cc951a0183992bd06806
  | 7, 0, 1 => 0x72a3403750e64a8d00dd800732545805
  | 8, 0, 0 => 0x732546805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffe0001fc9ffe37f9380004dfdffff03f1fffff81c0003fff80004dfd024a
  | 0, 1 => 0x3f03ffffffffffff93f1c67fffe24afc0fc0000003ffffffff1c67e070000
  | 0, 2 => 0x3f1f801f81c0fff9e301f87f270388fffe0001f81c0003f9381c47f270388
  | 0, 3 => 0x1b038e60360000006c7e3bfe070000fe4fc001fffff92bf03fe007f2703fa
  | 0, 4 => 0xfc0e0001fc9ffffc00000007e07e0000000036bf81c000006c7fffffff024a
  | 0, 5 => 0xfe4fc41007e3fffff6ff039ff27000001b000e5fc9c0003fff800000001c00
  | 0, 6 => 0x3f007ffcf780fc19017edaffffe3fffffe07f5fc9f8e23f93f1c67f271c73
  | 0, 7 => 0xfc0e000004800e3000000007e07fffffffe07fffc9c08219017e007fff024a
  | 0, 8 => 0xfe4fff19fffc0003f03fe0073fe03f00001f80b37f400039ff01fffffffc00
  | 0, 9 => 0x3f007f40003f003f93ffdeff27ff8c9bfa07fe0360710bffff1e77f27038c
  | 0, 10 => 0xfffe07fe00038e300fc7ffffe07fc0501b000e7ffffffeb9ef01f980d81c00
  | 0, 11 => 0xffffc7fdcf180fd40000e39ff27e3bde7cc07f9fffc0febfff80000000fdb5
  | 0, 12 => 0x3f00001cf180fffffff1c67fff0000fffe07fe07e0000006c00217fffffff
  | 0, 13 => 0xffffff19fc9c0003f03ffff8000fc000001f801f81f8e33f93f1ff800003ff
  | 0, 14 => 0xfffe0495ffffff3a6fe81ffffffe3cefe4ff801f81f8003f03f0007fff0000
  | 0, 15 => 0x7fffe000fe4fc718000070c7fffff257e070000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff1224a6cbfce34d90408244976eda36d1224b925dbb68db44892c495264a
  | 0, 1 => 0xcff03aee6dbfceb4d93f1c65c97e6ca300fc510001dbb6bffff9d680076288
  | 0, 2 => 0x6dedffff24240031e325f867976fdafffffffff25ffb68183b1c41b27e38c
  | 0, 3 => 0xc9b038e793604087e7c4e3b80000000364fc719f25ffb6be4bff6d03076fda
  | 0, 4 => 0x300100006c9fbf7b24806297c97eeda06d0024b9240000326fbf7dfc95b64a
  | 0, 5 => 0x300fc511ffe275dcc27f15483000100c9a018e46c9f8e33e48480064901c52
  | 0, 6 => 0x6d0024b9f796fc5db56cda9b6fe3adcfaedff46c1f8e23fdbf7ef1b208d56
  | 0, 7 => 0xf92120000c80041324808001807eedacffedffe6c968c31db56cdafffdb76f
  | 0, 8 => 0xff6fffbc6da20494c03f76d63ee4bf53051200b1254992b1f725faffffffff
  | 0, 9 => 0x6800241925dfb68d93f5ce1b27efde892a4c959240714bffffbf79b208104
  | 0, 10 => 0x36d1024a001d8a201b7b7fffcbffedf00900043ff5fffeb1e725f8e4d81c73
  | 0, 11 => 0xffefdffd8fb92fd400006291b6fe3adc7cc97e9ffffffff3e8009000024890
  | 0, 12 => 0xcff0224b8f192fc0db7f1d6e7d76ffafff1224a0da0049726c0a319b6fefff
  | 0, 13 => 0xfffffffffec24413e4bff6d00076eda30012000601f8a20d93f1c600000000
  | 0, 14 => 0xbf6b4e9dfedfff7a3fe93b7dfb7e7ceff6fffbdf25fca22e4bf3655fb08104
  | 0, 15 => 0x7ffff3adff6fe718812060c7ffffffffc95b64a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 125 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 125 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 125 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 125 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 42
  | 5 => 214
  | 6 => 222
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff410437f8a5aa43f2c10934f217d311e866b05de0eee290dfa7ab70dcf9967dd6d3efffd412905ccc8ba9b9c8c1cf16c620107bc3ba923bb09e9084aff1f9caae398812a15d35dea03b9df397f16f3c960c7498924c6edd85701ca98550fa497fde5de77d1effe67a1f5b637a1a854b72379c856996451163f144b25f1b9ace4da628834a69a5683f090f9133ed26f32e7c8c33289c65ad257663b21ad1e32f125d05ee11ffb896
  | 5, 0 => 0x4fbfa50d4c7765ce4c170be74c1250dc4acf28f34a526bcd46c5bcb44681cc06436051b741ae35c3413a1e743febd1d83e6731b03d8a7e9e3d0786323cebe3cb3ca3a3563c86ebf83c0413673b7f3d3f3add408037d7a832372a7c5d33a9b2a932fa17d0326d0d22319a6c5231978e25305650fb3002d4d02f91c9742eea463f2ea7cc4c2d4cd4b52b4b2ff92a3a5d1528eab5a3288d684b278b0a2527882bf82762237c271ab5c0255e59781fc687291e6cf9e11c1b12181bad9be01af15dc117a40b4816629f5715ceb3ec14596d4912b61e0d126e4efc0f350b180f0260ba0ca851870c90256808a582c60824e10b075dbfdc03f3e906027fe0ac01d71375
  | 5, 1 => 0x9e3d16699dcfa0319c904db29b488ac89b24808a97a0f5bb967b719a959286bf93acaf9b92faf80692949db7914fa52e90f45e2a90a66f0b8fcc22598f35a8cb8cbcebaf8bc1a55789454aa48902d6eb8861999884e5d0f281e50c0780d9905a7fde5de77e36476a7daeae6a7a7ec77b7a1844fd76ae9709768a1b097569b95872f5b50272a12c56711ce1eb7051b9156fefef976eecf4856ecbae436e7577b76cbf4e176cb72b816c06bb336b1a45b369af20d4667e7f54654b483964ecc98963f144b263bfde1962d902d16083146f5ffd09795e91ae465bafac8c59a02b85599dcdbd597fafa957a28dd35679fe075638fbf35402d66251808f7450d234e2
  | 5, 2 => 0xe20e8e02e0ff092fde9de427de1d426cdd97ab8bdba1b3fadb517b9cd9f1d01ed9eef1f1d98da83bd9564b76d6ff3018d3b3316cd15f570dcfcce195cf7e460ecbc8bb1ac95ca954c8d85f2dc6d8725ac6d5942dc5eeb8e5c47275e4c45fc7b5c404ffacc3e5d254c34ba2fdc24164b4c0480f88bcb0d115bb687a4dbadb6f9fba819f05ba506588b9607f29b91cac1ab5bb3732b54dc0fab51c1c21b418897bb3bc70a3b3b99276b293b865b1591820b0fbcac8b0eba1e8b0c9d09db08e5490ae44cc72ad3421f9a9292ba8a7e7ee7ea7947253a6a0f0f8a41fe39ca2a54a15a1cbfa98a0e86f77a07b4c549f797f249f74a8959f58283e9f19c97b9e3ec586
  | 5, 3 => 0xff4f3f2cfdd81bd5fc599b3bfc1947b3fb64177ff8e2aab0f8c01b92f852a55af6414251f630f00ff4655b42f42597fdf1e317ebf0e9bf22f0842f9eef662b93ef53a11eeebdb5b1ea0025f7e8f84162e8ae7f6ee4fac21b
  | 6, 0 => 0x4044b2d43fdbde0f3e93119b3e081b1e3e03448f3de9876c3d5622633d45a29b3cfbeaba3c55fb053a9ef4f8385ec8e5378eeb79373e23c936f9446f36af15f834c5507734996d143483af6e305ed37a2f46b81a2f41e18b2e9b21472e16c95f2e0d99a72d2ec19c2cc19fda2c72e1272b79399229dfe90328d369af249d610822e0944b214ab403213b33881f65d2121e6cf9e11c2d5a561c2883c71bc5544f1a7060ed19c45e54170178b315ba0beb15862d3b155028801518b7030f0260ba0e5af45c0e5744740e310d2b0b4dea1109eaa88c0911589f090c821007e169e40711df5306a72c5f0657c98503f6909002cded9602ba013b029e0a3401747920
  | 6, 1 => 0x7738fc967710c424766ca3b675b96b537493c4e07361c2ea72944c26726413ef71f69db76f312ab86d2f7531686ed04f68420393670f24d1670c46a4641c84cb640fd9c661acb0385fa23d215f90f1ee5f5742815f4ab62b5edd3ff35ed6ab825ebcee5f5e9428605e63dae35e6198e25d2ea3ea5d06a59a5bf39d3a5b9f2cc45af908cd5a7689ca58f63c6558550ce05552ce9854a8fd25545ec2f554352341541ee3ac53f08e0653de0391523241d6518fca975122545f50fd74fb501b71055015487e4d0b67864c2eb4744bc13e3c4b7aca9c4a002b7b49ce25c8495a244b48d48d6a4638bc0344ae572543e5a6ea4370c8e142ab3da941a37f50419e4da6
  | 6, 2 => 0xd93e4dbbd929f383d6dc53aed6572792d57ca830d579ca03d50c53cbd3d117a3d330ca47d2dbdfc6ce10085dcdef792acdeaa29bcc7c29d1ca0cb023c99f39ebc921681ac84a408cc6d05b76c3c051f7c1a9de74c0b515ecbffd4df6bf67a6ecbc5f363ebb2aee5ab960281ab6aea840b63cc494b4d7401eb3e83135b32afe92b1857134b038cdb0aea3e454ac2d6267a7bde4b2a5a38837a4a5e337a3954a7ca30ad715a15648f796f76f9592cc13e3925c6e2e92590b099257979f907948c5903d756d8feb42498f8041d08f12cb988ef468288d17cabe8be91fc3895ee12086ef544e86ea7dbf81729c498114018c809e4398807c05e37eb9f2877b882e13
  | 6, 3 => 0xff7f26a1ff11b069fd61eb87fc9147a8fc8c870dfb19a5fafb02aea3fa4cc9e4f9d48034f19c9dd4f0dd32ccf0dc2aa3eff65784efa8af33ed6bdbcced05baf1ec490353ea1ba7e3e9f5b172e9732949e7ec2142e6ea7567e59d0667e3a77b58df9b2bafdf958795de9de427ddc13115dceac13fd9ec5d2d
  | 7, 0 => 0xff8168a2ff13f26aebb17d13dd329d31bc640ccdbc5f363eb5f0be629113e54389a9dbc07a230fa4771306257407ca1a6cb2dc4843cbfcf30f0260ba08a582c6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa2051000000030040400000000040000000001000a2071000000002840400000000000031002200001a0401000008002880000420044020021040201a89880518000012210804008010840200048802000010062100000c02008000082102400002000e200001080510080081200800004000c40094048c43000010840100800d1210804004000840000200842000020840100000c1210804004201c40200210c0201
  | 1 => 0x4008000081038800000001c20200410c92000020064900000c90188000048082400000004010100014071000000603880000428144000020406200001200310000012210800004201c40000314c42000010a4210000084028800006810840000410c12000000c05100000c9320800000101c40000304c42000010a011000000202880000001802000021002200000000508000012310800000100c4000000080101
  | 2 => 0x6408000000314400000001c20000000c1100000004208000000324400000008220000000c410000000030800000021440000429884000000002100001920510000085038800004081440000324842000010242100000c9008800004280c400000000610100122071000010830480000001022000034006200001926210000000008404006201c40000204c42000000042080800c90388000048988400003100a200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2a4418c120c91426488900a3c707063460b14244070c142030008080
  | 4, 1 => 0xa970030b120210794
  | 5, 0 => 0x40b15aa52a13a63a68e9a4a9102344650a03e64e193c74c9c3668c98
  | 5, 1 => 0x7c75ebd7879dba3ae4eb86ed9aa068ccc1b646501e62c17ae5a6cc9e
  | 5, 2 => 0x5ee0f8d8669b9e871cec63264ea67f162433afdb3c84906c13afe03f
  | 5, 3 => 0x4318c9b3f2e31d48a9e9e3a64da23a660ca471a2c986f4ec346821c8
  | 5, 4 => 0x9f38e1d5879b339aae1a950f631e3b0d72d3730cc35474ec3867531d
  | 5, 5 => 0x787519a38862d580c6a1e3abe9a94104ed26f44c503cf591a7e798b0
  | 5, 6 => 0xcc8367579d1a81019347aa238678f293a80fb7
  | 6, 0 => 0x3a64e5e38f5edc3a8ccddb874e19b36ce1cb51a31db358ed83a8ebd6
  | 6, 1 => 0x4176d9c3872bdb7a76a57a96eb9c395ea1c3c7ad9db150cdaad1ac1c
  | 6, 2 => 0x3a74c9dae76fa03870e19a870e233c8ebd7ba8ce1a3976ddeba8cedb
  | 6, 3 => 0x3b26a1c9272fd8b16ec5d326519cb68cd1c4776e9c3960cc9b070e5b
  | 6, 4 => 0x3874ed4415ccddac76f1c3568d573a76c9ca9711a3408235d936ce58
  | 6, 5 => 0x4672ec6328d1ddb670c9c3976ddba976bd7475ea57a866bd8b76de9a
  | 6, 6 => 0x249ca864f5abf60c9ebb50c9d3b60e1db0f6bd8b1751d8475cedd
  | 7, 0 => 0x3264c9c3870c993864c993264c99
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 63 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 63 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_224 : ∀ i, 224 ≤ i → i < 236 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 224 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 236 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 176 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 32), (1, 5), (1, 17), (4, 5), (4, 36), (8, 24), (8, 40), (9, 13), (9, 25), (12, 13), (12, 28), (12, 44), (16, 17), (16, 24), (16, 48), (20, 21), (20, 28), (20, 52), (33, 32), (33, 37), (33, 49), (41, 40), (41, 45), (41, 57)]
def r1sG : List Nat := [0, 1, 1, 4, 4, 8, 8, 9, 9, 12, 12, 12, 16, 16, 16, 20, 20, 20, 33, 33, 33, 41, 41, 41]
def r2sG : List Nat := [32, 5, 17, 5, 36, 24, 40, 13, 25, 13, 28, 44, 17, 24, 48, 21, 28, 52, 32, 37, 49, 40, 45, 57]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [22166529115409]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe3c1d732cbf4f987782e51cd77f3a2c91010b7e4
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00000000033333333cc88cc88cc88cc8b333333333003300cccccccc00000003333000033330000c0c0c0c0c0c0c0c2222222222222222
  | 0, 1 => 0x4444444444444447333333322222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x327195827105271065325105432105
  | 6, 0, 0 => 0x327105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe00fe003fffffc0fe6fc0fe0fc000003f000038e18fc0186
  | 0, 1 => 0x3fe79fc0186
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe12fe001b7aef9bfeeff6ff1fe485193f5244b8e9ad8938e
  | 0, 1 => 0x276c71fedbdf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 4 => 1
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x4e3ad505
  | 5, 0 => 0xe335c3d3d56418a185f41953788d0285653667d830ead96714accdfe
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2624
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505050505050, 26, 30)] (by decide +kernel) (by decide +kernel) low_58

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 32), (1, 5), (1, 17), (2, 34), (3, 19), (4, 5), (4, 36), (7, 5), (6, 38), (8, 24), (8, 40), (9, 13), (9, 25), (10, 26), (10, 42), (11, 27), (12, 13), (12, 28), (12, 44), (15, 13), (14, 46), (16, 17), (16, 24), (16, 48), (18, 19), (18, 26), (18, 50), (23, 19), (51, 19), (20, 21), (20, 28), (20, 52), (23, 21), (22, 54), (30, 26), (58, 26), (31, 27), (59, 27), (30, 28), (31, 29), (33, 32), (33, 37), (33, 49), (35, 34), (39, 37), (39, 38), (41, 40), (41, 45), (41, 57), (43, 42), (58, 42), (47, 45), (47, 46), (62, 46), (51, 49), (51, 50), (58, 50), (55, 53), (55, 54), (62, 54), (58, 56), (59, 57), (62, 60), (63, 61)]
def r1sG : List Nat := [0, 1, 1, 2, 3, 4, 4, 7, 6, 8, 8, 9, 9, 10, 10, 11, 12, 12, 12, 15, 14, 16, 16, 16, 18, 18, 18, 23, 51, 20, 20, 20, 23, 22, 30, 58, 31, 59, 30, 31, 33, 33, 33, 35, 39, 39, 41, 41, 41, 43, 58, 47, 47, 62, 51, 51, 58, 55, 55, 62, 58, 59, 62, 63]
def r2sG : List Nat := [32, 5, 17, 34, 19, 5, 36, 5, 38, 24, 40, 13, 25, 26, 42, 27, 13, 28, 44, 13, 46, 17, 24, 48, 19, 26, 50, 19, 19, 21, 28, 52, 21, 54, 26, 26, 27, 27, 28, 29, 32, 37, 49, 34, 37, 38, 40, 45, 57, 42, 42, 45, 46, 46, 49, 50, 50, 53, 54, 54, 56, 57, 60, 61]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [69540874559520]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 98
  | 6 => 675
  | 7 => 763
  | 8 => 208
  | 9 => 21
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8e730701
  | 5, 0 => 0xb6eed59cb09231cead99b230a949d307a613181f9ef13a5a9660f85291a3b1729102caca8fc9d11d8f9455a08d818b8489c801bf849a8dd482140f867e5f0d247d7559c0739dbf0372da6c4372b1093c6f1753336891fb8f685b7b8d641d8b676403262860cbe1f05d5a79425d1443295a71b95e5573c1c854bb66dd5383cc2051a448b34fb48a9f48fd513947ccadf646ac697d40c391dc3f8a982f3f6036833efd4e8d3e8c6f7f3e4ffa6c3d4f6ad73988c8d138b6d6a1388318d734d0260d305384ee28d7f3c027a8889623f2dc57208b03961df2769a1dd2f7ff1da381eb153f0534145323a01416cc241134eb550ca0bdde0a32807009e799f00991d57f
  | 5, 1 => 0xfd764ca9fd267f7efadf2db3f940cc9df8fec793f8f2e33cf78d7508f7155103f30a0b9bf1a8282cee83ca36ed4c2f79ec23bb71e845bb17e818a77fe7b23e40e776916be6a03140e3ba2684e1e2ea60e067d8c0dcfafcf7d8c5b1e6d875e0cfd7991d6bd4bc59c6c7cbbb0dc79529f8c7037e97c319a531bcd3dbd7b9529c91b914432db7bad9f3
  | 6, 0 => 0x1e29dbf81ddd5cfd1c78fc451c1dcdc11b655f511b1df2601aaa2ddd1a5a354a1a55eaa719af0e96185e10ca182572c217411fd91728dbcc1728782e168c9019168561ee16597d23155d49201526b80b15268f36143c44bc13d5939912b5424c1269e9b011de81ce1164c3401059603c0fb71aff0f256f9e0e87407a0dcac9950dbfdebc0d6ae7b90d213aee0d1b33590cd041020b5678010a6569ea0a1247a5097cfaec0920d6f408c89a8c0847a79807a314cb06e42aa4068a07550673fb5005e4340405d7069a051faf4f04fb17e204f08ed604ebb28c04d08f66037b7f5803388f9f026fbc420168d6e7016047e200a2b350006244bc00598859003ca43e
  | 6, 1 => 0x34d0260d3488f81f3445ac78343eb64833f5e53b3365e48a335921ca3337b10332ec563232eafe2c3220ea8a3209c3cc31c857e331b24bde318f3f2930a5003f305c2f323031282e2f8eeb872f0fc6952f01e3332e9d9b7f2de8773b2d937e052d28a3392ce72c902cbdd7f02bd5eb3d2bc7bccc2b6d215f2b1231df2aa393332a7a352329da972229bcb7a129b56a2129838399294d7687290ad31b28e23983282b08112813a49027f32a88275f9c692648da43260e5de8256b7bfe249b79c92491a9bf23de5d2323a003bf22e6c0e322cf80202244ef5e22204f3c2219a1cb21e917de2168edf520d921aa2050e3be1f72b7411eff7a931ed921511e630966
  | 6, 2 => 0x4af193184ab80d914a9ef3bb4a6be7d84a57998f4a3ada7e4a2aecf6497327954906d2314835e4c748226d8046894df54668f82b461f508646107fa245e87e6b45487085451f031b44f7173443aebfc64363c350434944894312b3744301a16142ad9c654274edd6424195f54224ddfd412e5a2d40d8be8940cae3c84092a5bb4064dfc44046c3873f7a954a3f481a583e08f3493df40a213dd7536d3dbad3cf3d24a4793cd6190a3c9ff6dd3c733be33bb97f193af3208d3ac4b0eb3a86cabd3a331fe03a207c2339ff4ccd39f4c3c139d7878039d114b63956271938f5c08d3857ec0c3851655337a57a9b36e698143635e6bf3535ecd8351c8c7935018cb7
  | 6, 3 => 0x612285e3605add076059dc2c5ffa84fa5f3682fa5ed180905e88ee3c5daa20a75d5a6c475cf85b635cd723815c60cef15c33e8be5bb505eb5b094cdf5a9c56f55a6e02c159b717c959600fe25951b0fa591f80a658696f1a57ecc20c57c40e83579fe6fe57668ba95738c8965700e66956af7c0356a4b3c255a56c1955a4f74b5596d2f1555ee83d5518a5c154f2cc3b5476ec2c54761e8b5415b54f53c3999e53bb317e5369589f52e6be0452e64f7e52a46811528669ea523dfed25234fd4f51d26d37512202ac50d4f56750a17daa50129db94e55cc234e4de2614e4c7e254dc4a2ff4d70d4394d4f03ca4cb19c2c4c73adc54c6eac734befa84e4bd09dbf
  | 6, 4 => 0x7a1b27d479dba3b779639075794cf5e478a408fa77b8fe90772dd007772c7e70761df74c76035821750fa46c74cbbd6474be4102743e9cc9741d9611730afe8472f985aa72ef6dca72b1ffbc71edc9b470f0142870c4b9547020915d6fbb208b6f2b58d06f1a55966f0a0b2b6ea242546d2c65886d1dcb976ce65e746bca7cfa6b96e33e6b350ffe6b10eb7c6abed57e6aa7ef636a0153b268020d3b67b24010679425e8676894d767251f7566cbc9076657dbca663ce075661467a165f4e90665ed84b865cad37665bc40d065991cab6535392464fe0cb9648b642e63f1937c63260d5762facecc6261351f622cd82461f8c59f61d813c061a85a37616219fb
  | 6, 5 => 0x91877c628fac2e848f9455a08f870d988f4887578f4176b68e6b8df88e551fef8dc9d6ac8d95f8c68d1c26428cdf2fcb8c258b4f8c1a86b78c0341138bec24878b26eecc8b16c4288b15042f8ad316708a0e90e688a1ef30887e372c885eb891882f427d8761a0f9871f3f94871a56e487028d928681fa08866a872585b009ec85717391856e8e03852529d4851dd989850bce0c8482210383a51d7883a423cc837a8c6f82afdc5c82427e60816f7e818167e3fe80cb49b9808545537fcac5c67fa08e237f6664ab7edee4327ea28cb67e7c6a067dc5b77b7d523e387cddd15e7c595c1d7c1aa37b7bcbb30f7bc75a0f7bc0abe77bac5a4d7ab6d2f37a65519b
  | 6, 6 => 0xaaec0755aa297164a9890f1fa96ee157a96e8c2ca92cc8b6a9183011a8dbbafea8c2d320a8a8a808a8079d64a79a5a4ba705aa9da5564fb6a546708da5380d02a5363430a507e2e2a454ee3da4148963a24fce0ba24cf4f0a21e100ba122dee0a051d6a7a00660949fba129e9f8734329f5be69f9f1d8d3b9ef453ed9edc0f919edb88ed9e9505119e31851a9e2838989d9dd8b89d9609859ce677719cdd57e49bdb9f649ba5bd279b13c5cb9a9bdbd29a7a136c9a14263599bd0b2a9954d9bd9948ba8d99210b67986cec719850ec6497e7c1fa9783ff35972cadd696b2a56c95d7bec693a204ac9370f752929ce8d89246fbb792344928920a199591ca5e1e
  | 6, 7 => 0xc2eb25ebc2e376fac29fd9fbc276095ec2572047c240439fc15862d9c12f4d16c06bfa56c0600beec05fca4bbffa5979bfdf39bfbf47276fbf3ee786be45c140be0f8cb2bdd5c701bd826c17bca0e9c6bc411b58bbc4fb0ebbba7202bb0821abbaf19ca4baeff055ba404b31ba2630fcb94b03b4b86175a4b8086eaab61c7b48b5d85599b5c7a63cb58e00f9b5455a49b506524db4ff5fc1b4470850b434601db430cc6ab38911cbb2ff7c9ab2eee35ab2754a90b1ed975cb180fb1cb1382a0fb0df9398afed5dd7afa3f1f3af4a33eeaf3c577fae4cf411ae22e842ae146348ade74513ad526014ad165c6fac3f7c6eabe006baab99d814ab5018ddab1324c8
  | 6, 8 => 0xd63c9a6dd5f354edd5a47930d59e56b2d55df554d55ba823d4f3bf24d3f250b1d3b9c55dd376d5a4d3225edfd31dbc21d2e7b0edd2e73c1fd2a235dbd1c5a1a2d1a71cecd18e0737d0bc9dfad097bdcdd038f059cfbec811cf54d149cf1f3b3bcea94bf9ce7c7f1bce644780ce4cef78cd917726cd816370ccd06390ccba9725cc0aebfdcbf09b37cb06e7d3cae028accaa48a89ca6af4efca4ef162ca27f16fca1c26acca033158c9c7ad83c9c0c485c9890522c8a63997c82ea66cc81ed7dcc7e639d4c7e0e7bac7a003bbc76d08f5c70911d7c6217e7cc5bf5c8dc5b50f6fc581faa7c527379cc51e1032c4fd79f0c427607bc3889ef4c35e2279c35954da
  | 6, 9 => 0xf019aeedef9a55f2ef2a65e7ef264e66ef1b487fee70be08ee57f5bfeda9ca0bece56b8bec9fd018ec8bbb32ebe74499eb1d8a4deb0ff893eabfc867ea667b91e987f37be8eacdb6e8ca5dbbe8c491c0e86a432ce8122c65e8011a52e7491f5ae726125ee664e034e658ceb3e606b435e4dd538be4dc52b0e4c253c9e4661563e438e84ce3f28665e3b03040e3a5b8cee2cef3aae22d262ae1ce3c1de1058e65e0ada0c2e08b6078e02ef0fadff616b6dfd9f7c4ded08da7de3823c5de297f95de090f9adde588e7dd41e8efdd3cc9cedc686b0ddc31c7dfd9f9fb5ad9baff29d9a313c5d8d802bed8b4e72bd854acfdd7ee45f5d7ebcf23d6cc3a1ed6524316
  | 6, 10 => 0xff80092eff7b3cefff6542a5ff15c1abfea2afbffc0219ddfbf027dffb68e8e7fa201632f9dc96a0f97145d3f94acfaef8f2e33cf8edbfa8f8cfc7b4f89864f2f8729721f7a2a1b5f7611e39f75e25b3f6c41d6cf5d7f55ef59588a4f50eb183f4b7de46f453c251f449419cf425f4c8f3c12a05f349f62bf30a0b9bf2b811d8f2ab5983f221ca1bf13dc959
  | 7, 0 => 0x1a76b50e1a59990d19f1274919af0e961999832f18aea8d4185ae16017de20a617c4103717919cb6168597dc15dbd96f15613a2614c64409145be6f11425a52613e4a61a13a893ba138bc72e12935df6112ec5f5108dfb001082e40b0fd2311f0fc7221f0fb89c5c0fa349150f7738da0ef2837c0eee80ce0d52fdb80d16ec7b0bd00f4f0b84a54b0b49b0210ae4e73e0a668a080a51d1c70a2632930a200d4a097f42550967d023094760280909fc9008b3f92a07cb813407a314cb074a9e1906675ff605f7878c05c6c8a20505d3fe04fa6d9d04ea58ec0446c5820408974203accbf90265ec6202120cf801dd076b01b60d1500e9bcf400bcc889009c45e2
  | 7, 1 => 0x33b3dc6c3385f8263355b65833102a5c326ca84c31f3ad7631d3c6f331d230fe3107d3ae30fab30230ec4ec23098c381301c9a442fcef3112f3d7c162ee6a1a12eb3210d2e80ed852df2d40c2dd5e4112d903f452d54bb0d2cfd4cb22c621bba2c60eef42c002f4b2bf7c72b2be4236b2afbe5a92aebcc802abf74ef2a9e670e2a861a0b29ebfa57283c9c4b282ec36b27d6774d26b85e4826249950257d5d3625305a4024ec15a823e4b7822336074322ef836722ed363622a940eb223ec96b2171d80121677a5120cb0c8a20a83bda1f9212df1f6445561f3b6d031ed2c8e21e82e74f1d9ebe2f1cbc6c011c3932451bde7d8b1b6b542a1af5031e1ac426e2
  | 7, 2 => 0x495c4e3948c3e45748ae4b264894d02c4887d501488041ea4860daab4819470e481905044804f0f947b74cd3479792e146f42b9f46c5dd0646a5aa93465237e945e87e6b45b5059c43e12dec43c5ff0c439c61584363c3504362abf242496c59423d3c4e4197cdb1409b99ae400633023fbcee743f96f1e83f7f7fb63f67eff73ee60e733e4585ef3e0296363dd1d9ef3d68e4823d2df66d3cbbf3fa3c4e2a8a3c32dd7e3bd23dc43b97b0ca3b27d3a13ac4b0eb3a9e17353a8916763a76f99e3a70e42a3a48df3c38f9f1d038a186a6380d2402367a2d4235a3ba78355a85df354c0f9d3547682c34d3ac5d34b3b20134ac12e734a7e73e340c055d33d52259
  | 7, 3 => 0x5b7342755b212d615ac4f8ad5a96d7c95a656b815a5f46385a4e17235a47d40659cb464e59b6267959a709115962d80658fd3ef358dd2e8f58304ff0580aba2257d412c6578258d057712c1d55ac70c5559bb925557784d65539a68b54f23c2353d6fdcd5369589f53561e4d5350525252bc8da352b13d62529decf752996d6751ccfdab512202ac50fc017750e48f4550db7ed050d9319f508168075073a0255048c82e4f968dac4f09552f4ef1dd984ef1d5f54eabf50f4e5a8cf94e40162e4e3bf0d24d27686c4d121f5c4cc3be474cba213e4ca43fac4ca255224ba266b94b8f344c4b4480574aee95694ac781234abab18c4a058ddf49ca78f449b6faac
  | 7, 4 => 0x6f9d17036f987e2f6f8affe66edf7c9c6e8795176e3433cd6e2821e66e073fea6dce963a6dc450316d2479296d0bd7a06cfba4ef6cee2f236ccf66e66c8d3bdf6c6caabb6c3bd3fd6bf497796ba8875c6b5844706b2e73e26afb3f026ac0678d6aa7ef636aa680f3697d941d69548d24692e705168f9245d6862f507668d820f668c088865f4a97964f8c5f064ef0a7e64685732638fb5e1637ea3ce637bac95633da97363290d3862e9c1c9629b960b6245d479622e62476218058a61a59074616dfee361597ca761515b05614fddfe611e79236092d946608a602b605add07603fdd455ef22cfa5d8ff6bf5d0c7e285cb2738c5c90af7e5bdb091e5bb9c0fe
  | 7, 5 => 0x8964e1e389148cd388b59c8a88a972778898bcd5888b0dc687a221e2874a584a87276c6e869ca762865f7def85f11fe38574e552849e6070844f1631844d2e4583b377ea838cae8a82de378c828b485b82771924825513cd8232e66481cce06b81a6e3df819b4b0881957b358167be34809d38cb8077f7197f7cb5047e9f37be7e151cff7de22fbb7d908acf7d6e9ad67cddd15e7ca027e27c3f68397c3700197bdfce387bba2dba7b38ee6a7b09e3c779f15f8f79d53504789e7b0c786dfc597862d68978568a27776db15b775c019476eef222761777c475c5b47475319faa744522bf73609e9971afb552715da11471541dde7090df7c703567c26fc2e213
  | 7, 6 => 0xa2e3ac9ea2dd25e5a2a80778a2845a4ea26028aca1b60c829f5be69f9e99c5e79e2dbe589c926e6c9c6f382f9c14133a9be75a369bce6d3a9b9a956b9b2dce579b0590289a5e5fd59a58a6249a56ee569a1dcd2a9a1aac199a030f4099e092e2999b8727987437cd986e80b7984429e79836ef2697cc689197499882973626919708cd889677bd2a95cdd5a694a95f5e94412ab3938d5b47934f2dc49340ec70930bf36e92eed31492e4a4069281b4d3920a199591d9339691d7069f8ed3aa658e8e94798e5910f58e4b49138e49b0f18e29d7d78c839dfd8c74d8708befb9a88be58ad68ba432de8ba1dbf28b34a47b8b226ac38a88182a8a70cca28a3184f0
  | 7, 7 => 0xb4b6ad88b4728320b3e969ddb3bfa749b369edcbb32aaabeb301dfb8b2e664a6b2a00218b29c2d66b2831dfdb271b32cb1d2d40ab1a60c98b176d427b1514e89b0e55733b09c4034b04425c4b02ea413b00e18b2afebb45aafdbb200afa5906faf8ad50eaf7e5c2daf0b96e6aedbeef0ae448bcfae43e66cae40f7faae1bfba2adcd7a96ad9e7406ad74bff1ad7136f2acd05984ac2c1e29ab647f1bab584893aadedeb1aad28419aab538d2a9e87709a84a90f6a7b0650ba77db8c7a7454648a7352dc1a715035ca7147ac5a6fefc75a6eaaadba68fbb5ba65571c8a5f61e06a57ee11fa54b1580a45cd548a455c670a3b74bbea3a12717a37df0daa3614cfc
  | 7, 8 => 0xc67e5ad2c66c1ee5c5b863fac5333cdfc442d85bc4359a57c3dd718cc3c143e6c3ab3cffc25f2efac1fd94bec19cda02c18ca6fbc14db770c0c5fa01c091b6e1c0250ef6bf7e8ccdbf7262babf11ad0dbeb019d9be4f5a30be46f210be16890ebdb9d175bd569d44bd4cae9ebcd904bbbcc0bde1bcabe3a9bc92439cbc5e2dc9bc4e049dbbecc5edbbce6b82bbb4f983bba6a554bade97aeba7dee50ba606b29ba1aaad3b9a8cac8b954389eb8da6036b8ba750fb8b4c543b88ec8b7b853a286b8506391b81d8059b802dc33b7dac45cb765a26ab74191a1b73d5cbeb7370895b72bfc32b6fa6d05b645a547b5ca4c10b54a1540b52fe6ddb52ab44db4c69b10
  | 7, 9 => 0xda46e11dda1a3f7ed9b71962d9a61628d995cbbdd95b6233d8ac13ecd88225c5d854acfdd823951fd7a0e62ad7899138d7721f06d73f0427d6d828a2d69eb6ddd60e0d7ed5ce2eafd5b41e40d59cac0ed475a5e5d3fcff7dd3e6f896d3cbe778d3af67b4d2f50777d2b65212d2b04a79d1f4f67fd1d4b423d1b93100d17225bbd10c1a82d0eb8f21d0e39c5cd0c92ac9d07055b7cf933ecbcf1ee104cef97211ce644780ce43ae61ce317d5acdebb28ecdc18071cdb1cde9cd10a458ccd121cdccbf29a0cc980a21cc51631ccb902735caf0ddccca243338c9f8ee7ac9f3d846c9d81675c9d3559fc972d9b9c95d4122c93615f1c900de10c76d31cac722c4af
  | 7, 10 => 0xee201e3dee064d01edc90ab4ed2d3eceecd30ed8ec6d9da4ec4191a9ec38359dec15bfe8ebfea1f0ebf3a490eba52384eb9e1ad9eb44c916eb38aa07eaa78c21ea97df12ea6043fdea2ee938e8dbda89e8bab8e2e851780de7e58adae7bd6f55e7480676e63c5efae50cd6afe4e8984ce4966ad9e4676449e42d1ab6e414a759e3dc344fe3b83e5ce3518b52e32fc98ce2d0f16ee2a2a8f1e29557f5e1d56546e116a627e1028565e0addcd6e0a9b7dee068b406e067ae13df6f1cf8df6ad04adf138139dea768b3de9849e3de858caade4dbcd2ddb39b1edd4c907edd3dc04edcc2d6ebdc798a46dc56894adb6dff49db5b64bfdb5079e6db3dab48da4931d4
  | 7, 11 => 0xffff0634ff89b8c6ff0a3806fef815ebfeb52632fe5df694fdfcb7e4fd90ee05fd8afa16fd380cd7fd03f230fce56d7afc37fc8cfc133cf4fc02cecffb50f6a5fb2e4632fb2abd33fb26bad0fa9321d7fa201632fa12ce2af8cfc7b4f855973ef821a1bdf7c43d1bf7493c8bf7270c59f690dbe6f66671a5f635a2a4f62b4b74f5d4c644f55ed702f5592d33f5471d38f5373f08f535e655f4d2a7daf41c0488f31f3848f2d6ebbff2ab5983f21939acf1fe0360f18e4e24f180e19df165d328f12742a7f0ba83bff07522b8f03bca7eefcf5facefb0ea66ef7db586ef57b8faee461ac9ee297679ee28865d
  | 8, 0 => 0x51bfab7251a2f1b550ba5f8b4f2308104e2dd3f54c6125d848be36e94749554c409f8ab43ff1a89f3eca17bc3d7b1e3a3bcc4b8e3afc16493aefec36376a4f6936fa74a834bd92e33263f9b831c32ec33044248c3028a97a2ff00c9c2ea7d59d2e00a7792d505d862c8995d12aa950482900b4f72595651923937e8521d460ea1d42c60e1c3bd1d81b9b06e3179ba56817237154168319a415d62fa015303b881439cce4141a2b1713b478a212865704128177ed11f546a61026e8da0eccb7400cda57470cd4669f0af1fed60a5133e109efeca509d69a7108012779075d3abb04e466b60499b2c1031fab5e02c7e1c601dd076b01737d88010c7f3d00f26ece
  | 8, 1 => 0x97181da995feb81b94dbd1b49492ddb2917f8e9790dec3a290943691902d5b0c8faa1b9f8f0950aa8d8425078cac4f718c8fab938c0b847c8b3625d8881c49d68646d6de859d96c684fccbd184e5599f83490ab0810644fc8077f7197dd7bdf57c3a52057c19cf5e7b7c8fb0797a416076b73a4776abcfae75a3370774e1c74f73e927a173d320ba739f2b3971e3fb2171a8d4f06d7b8cdc6bf5ec266afb3f026ad542766a0e5a806983d67d6940e6c467712e0c67360e8c6722ad0067108e526438425e608a602b6013f4555fe4edc55faaa4325daaf8da5c5597f65b7badac5a910ab55931249a55fdc57d55da718055c46a9955239fa453fb90b352d41b94
  | 8, 2 => 0xe8a202a5e7ea3437e78c552be72b167be6527f1ce27df1c3e183f5d5ddf5fcc6dabcacbbd69e5019d533aff5d304bc80d2eeb599d11942a1ce1b7673ce16f6e3cddc3d11c9d81675c92fe007c9123a57c90dcec6c70cbdc8c66c1ee5c6579413c5547d17c4d9d7b5c3753fb4c2d474bfbfd6d0e9bd880469bd4946fdbd15572dba11faf3b9a45e1db7b328feb7acf0edb68d3f41b5c668b8b535655eb141b29aaf8e44b8adb8d1c0ad7136f2acd99b96aabb0592a9536d8da92e1f67a8aceb64a7de7870a77db8c7a77550a7a3ac4ce7a184c90da06ff0389deb9d439ddb52d89cee05e09ca6bdbc9c4dfd449bea8a5f9bce994c9b0132a19972845b9790a9e0
  | 8, 3 => 0xfffdfc59ffb3f673ff0a3806fdf4a2a0fb1f7172f98cef47f8ec2452f8350b36f6b22f67f3c7c4c5f029aa86eecba126ee18b783ecdb2a90eb406b8fea5d0618
  | 9, 0 => 0xf9554771ee12c54dc43bc065bc1d1430ba47a138b749d50ab03b1c5fa0e187958061f03262a89ff75d017f514e31041e46d95771448b58423ef2c9303e51fe3b358f846f242a74e0196926bf19570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa5555aaaa5555ffffffff0000000055555555555555553322332233223322ffaa0000ffaa0000f0f0f0f0f0f0f0f0cccccccc33333333aaaaaaaaaaaaaaaa
  | 0, 1 => 0xccddccddccddccddffffffffcccccccccccccccc00000000f0f0f5f5f0f0f5f5cccccccccc88cc8800000000ffffffffffaaff55ffaaff55cccccccccccccccc
  | 0, 2 => 0xffffffffaaaaaaaafcfcfcfcf0f0f0f0333333333333333300005555000055553333222233332222cccc8888cccc8888030303030f0f0f0fffffaaaaffffaaaa
  | 0, 3 => 0x9999999999999999ffaa0055ffaa0055ffaa5555ffaa5555ff00ff00ff00ff000000ffff0000ffffffffaaaa00000000ffaaffaaffaaffaacccc3333cccc3333
  | 0, 4 => 0xcc88cc88cc88cc88ffff00000000ffffff00ff00ff00ffffccccddddccccddddf0f5f0f5f0f0f0f0f1f1f1f1f1f1f1f1cccccc88cccccc88ffff0000ffff0000
  | 0, 5 => 0xccddccddcccccccc3377337733773377ffffffffffffaaaafca8fca8f0a0f0a03333332233333322f0f5f0f5f0f5f0f50055ffff0055ffffffff0000ffaa0000
  | 0, 6 => 0xf0f1f0f1f0f1f0f1aaaaaaaaeeeeeeee33333333332233220000000033333333ffee0000ffee0000ffaacc88ffaacc88cccc0000cccc0000ccccccccccddccdd
  | 0, 7 => 0xffaaff00ffaaff00ff00ff55ff00ff55ffaaffaa00550055ccccccddccccccddf0f0f0f0f0f5f0f5f0f0f0f5f0f0f0f5cc99cc99cc99cc99aaaaaaaa55555555
  | 0, 8 => 0xffaaffaa000000000000333300003333ffeeffeeffeeffee005500550055005500000000ffaaffaaff00ff33ff00ff33aaaaaaaa000000000000000055555555
  | 0, 9 => 0xf5f5f5f5f0f0f0f0ffff0055ffff0000ffffffffffaa0000fffff0f0f0f0f0f00000aaaa0000aaaaeeeeeeeeeeeeeeee3333333333332222ffffffaaffffffaa
  | 0, 10 => 0x550055f0f0fcfcf0f0fcfcffffffffeeeeeeeeffffccccffffccccffaaffaaff00ff00ff00ffccff00ffcc00440044004400445500555555005555
  | 0, 11 => 0xff00ff00550055cccccccccccc8888ffaaffaaffaacc88ffff0044ffff0044ffffffffffff0000ffff000000000000ff33ff33ff00ff00aaaa0000aaaa0000
  | 0, 12 => 0xffeeffeeccccccccff22ff22ff22ff22ffff0055ffff0055eeeeeeee000000000000ffaa0000ffaaff00ff00ffaaffaaffffffffffeeccccf3f3f0f0f3f3f0f0
  | 0, 13 => 0xf0f03030f0f0303ccccc0c0c0c0c0c000000000ddddddddffaaffaaffaaff00ff880000ff880000f0f4f0f4f0f4f0f4aaaaaaaaaaaa0000ffffaaaaaaaaaaaa
  | 0, 14 => 0xffffffffffffcccc0077007700770077ff00ffffff00ffff0000005500000055ffffccccffff0000ffff0000ffff0055ffaaff88ffaaff88ffaaffaaffaa0000
  | 0, 15 => 0x3333777733337777ffffffaaffaaffaacccccccccccccc88ff00ff00ff00ff55aaeeaaeeaaeeaaeeffffffffffaaffaaffaaffaaffaaffffffbbffbbffaaffaa
  | 1, 0 => 0xff00ffffff00ffaaff88ff88ff88ff880c0c0f0f0c0c0f0fff00ffeeff00ffeeff00ffffff00ff00ffaaffaacc88cc8800000f0f0f0f0f0f22222222ffffffff
  | 1, 1 => 0xffffffffcc88cc88ff00ff00ff00ff33ff33ff33ff22ff22888888888888888811111111111111110011001100110011ffffffff00550055ffaaffffffaaffaa
  | 1, 2 => 0xff00ff11ff00ff110055005500000000ffff2222ffff22223333000033330000ffffeeeeffffeeee005500550055ffff000000000000ffffcccccfcfcfcfcfcf
  | 1, 3 => 0xaaffaaffaaaaaaaa3333333300000000aaaaaaaa88888888ffffffffffeeffeeffffffff222222220055000000550000ffffffaaffff000000cc00cc00ff00ff
  | 1, 4 => 0xffaaf0a0f0a0f0a0aaffaaaaaaffaaaaf0f5f0f0f0f5f0f0eeeeaaaaeeeeaaaafffffcfcf0f0f0f0ffeeccccffeeccccffaaffeeffaaffeeffaaffaaff88ff88
  | 1, 5 => 0xfffffafafafafafaaaaaa0a0a0a0a0a000ff000000ff00ff00000000ccccccccffaaffa0ffa0ffa0ff00ffffff00ffccff00ffaaff00ffaaffffffaa00000000
  | 1, 6 => 0xeeeee0e0e0e0e0e03333333333773377ffffffeeffffffee0000ffff0000ffaabbbbaaaabbbbaaaa22222222222222220a0a0a0a0f0f0f0fffeeffeeffaaffaa
  | 1, 7 => 0x1111555511115555ffff0011ffff001100000000ffff55550000ffee0000ffeef0f0f0f0f0f0f5f5ffffffff0000aaaaccddccccccddcccc0055005500ff00ff
  | 1, 8 => 0x55ffff00dd00dd00dd00ddf0f0f1f1f0f0f1f10000aaaafffffffff1f1f5f5f1f1f5f5aaaaaaaaffffaaaaff000000ffaa000000ff005500ff0055
  | 1, 9 => 0x555555555555ff00ff55ff00ffff3333337733333377ccccccccccccddddffff0000aaaa0000f0f0f0f0f1f1f1f1ffffffffffffffaa0055005500550000
  | 1, 10 => 0xcccceeeecccceeee00000000ffffaaaa0000cccc0000cccccccccc88cc88cc88ffeeffee00000000eeeeeeeeaaaaaaaacccccccc888888883333303030303030
  | 1, 11 => 0xffff8888ffff8888ffffccccccccccccfefefefefafafafaffff0000cccc00003333333333330000ffff0000ffff3333ddddccccddddcccc5555000055550000
  | 1, 12 => 0xffffcccc00000000ffffffffcccc0000ffff4444ffff4444ffffffffffff8888ccccffffcccccccc0000ffff00000000cccccccccccc00003333333322222222
  | 1, 13 => 0xffffffff33330000ffffeeeeffffccccffffffff44444444ffff5555ffff0000000000005555ffff5555555544444444fffffcfcfcfcfcfc4444444444444444
  | 1, 14 => 0x5555ccccccccddddddddffff3333ffff0000ccccccccccccffff11111111333333330000000000003333eeee0000eeee0000000000003333ffff
  | 1, 15 => 0xffff0000ccccbbbbbbbbaaaaaaaaaaaa8888aaaa8888ffffaaaaffff0000aaaaaaaaaaaaffffaaaaeeeeaaaaeeee00000000eeeeeeee00000000aaaaaaaa
  | 2, 0 => 0xffffffff0000ccccffffffff11111111fffffcfcfffff0f000000000ffff000055555555000000000000000011111111eeeecccceeeeccccffffffaaffffff00
  | 2, 1 => 0xffffffff888888880000ffff0000aaaaffffeeeeffffaaaaffffffffeeeeaaaaffeeffaaffeeffaaaaaaaaaabbbbbbbbffffffffaaaa00000000111100001111
  | 2, 2 => 0xcccccccceeeeeeeeffffffffff88ff8800000000ffffcccc0000eeee0000eeee5555555555550000ffffeeeeeeeeeeeeffffcc88ffffcc88eeeeaaaacccc0000
  | 2, 3 => 0xffffaaaacccc8888ccccccccffffccccffff0000ffffaaaa5555444455554444ffff1111ffff1111ddddddddccccccccffff0000ffffccccaaaaffffaaaaaaaa
  | 2, 4 => 0x55550000ffff0000000077777777ffff0000ffff5555eeeeeeeeeeee0000eeeeeeeeccccccccffffffffeeeeccccffffffff555500001111111155555555
  | 2, 5 => 0xffeeffeeffccffccffffffffffffeeeeffffffff00005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x307404080a287004010006d42e1a0180810a060c808300050b80c2c0800281806020a85140c100180826a0301048000a50300c100008a818200301011406020780014a0e018081a0550300c180800280c040b0002940c09010200ea06018080a045
  | 5, 0, 1 => 0x30a8100014a818062c0400140c030100056a060109c0a2950300c54000aa808001514829450021380014a2612808100050300c04240a281806230400140c030100026a0610070441f501808420005288038020f82940c1e0102000a060180800045
  | 5, 0, 2 => 0x18a8100005280c042702829464021880014a06018a81e00503040060207a81806021800140c03010bc00a060800c0424513070040802a818380c0401d40602000b814a2d0d00c040850300c040b02a818201d01021406020405014a060180824145
  | 5, 0, 3 => 0x10070040102a8180602000d540c03010145ca030103400345130640408002818062204001466021380014a1c01060000a5030080a1514a81850021381540c030103c00a0601000082950300c042102a81806021200140c030b0200aa10018084e0a5
  | 5, 0, 4 => 0x3080043900281838020c01543802040e036a260e0080015503070042403a81820031502140c031b82000a06018084e145010200a2905284006020a82940c030602028a061900862055018080a1505280c04000202940602040d814a060e0080e155
  | 5, 0, 5 => 0x3070041f0da8187c020401d440190100400a06018a8100050109c00290528807a020400140408000a414a0601808780050e008100705281838020901d40c100183010a060103c002950300c7608002818063a040014401c010e02aa06198084e055
  | 5, 0, 6 => 0xc031509c00a1001808240a5
  | 6, 0, 0 => 0x313832020400189a0601808001561000c04270002980c4c10064001560306404150d92d80c200e008941f60308038020012580c48018084e0060311c06021380180c19010c400466031140602138018400207800880a60300c04080010d8404201020000a61007004410a9018403f010002a0a6
  | 6, 0, 1 => 0x308004270015d8401c2b020000a60001838020c0014501901020000a62a81806020400180c2801020004460306406020285580c542980862006030803222040018a40204000360a603080040f0014580c1c010480a1b60308004270011180c1901808000460300810052806d80c200e13c0a156
  | 6, 0, 2 => 0x3080ba02040018a81c010c40a0a6030640408028a580c100c80c041560308038220285580c3e010200a1b610064040d000d180c2029008100560317004080011180006198084e0052d96832020005580c202c8080a1560807004580a82980c1c06020b01460706406020680181c06018084e006
  | 6, 0, 3 => 0x304006020005580c6601020001b6030702c080286d80c650c808001560300c04640400180c200c808003560306404080298d8c40204000360a63081806020400180c2012808100060308038600285580c200c8080a2e6168180602040018400204000be0a6030404019011798401c01000260a6
  | 6, 0, 4 => 0x2d968d802040018401901000080a61006404081b02980c1010064042e6101ac04080002980c203502000446100084e000510d80c2001000084460300c04080681584062010002a0a6169683802041a58320204014360a6031a040190105580c1c01090001b60319c060204001840450109c000a6
  | 6, 0, 5 => 0xb93040190400180c100c808241b607080040d0011180c030102000746031cc20190102180c1001020881b6031c83202040018407101020000a603080e0020401580c1c04000de1b6031b004080006d84019010142a0a6031304019370018401c010002a6d60304032020418d80c100e00810076
  | 6, 0, 6 => 0x304040020a91180c200c808107b60b8180602000558f406018081005603080d8020005580c203c808100060300c04000a81180c203c00800156030cc32020005580c2a04000881b63b81806020400180c2011820004461000810003b0298ea0200054360a60806404080d82980c1c27820001b6
  | 6, 0, 7 => 0x1806020001140c5901020001b603040380c0416180c6515020004460308054000a9118401c01000fe0a6031f840021380180c200c808fa0060304040700102180c203e008100060808032020a8298401c01020704060300810002806d80c200e13c0015603080320c0405180c103280810446
  | 6, 0, 8 => 0x308038000aa1580c2042008100060313040080011180c0204110364b60b9503802189058f4060800c040860307044080006d80c2041808100560320806020400180006018080a1550308032022f00180c190102c001b6030803208002058401c010002a80603080380c0401580c203a8080a156
  | 6, 0, 9 => 0x3080382200055912060180810006030f804080006d80c200c8084e1460322004080006d8f4060109c001b6030810e020400180c200e0200a1162d81806020401590c0204000360a62680c0408000298000e018081a0050c808101b2582980c030103c100060308032020405182e060102000296
  | 6, 0, 10 => 0x807004122c02980c190109c0029603080640204015838020680036346030803202000b980006010200a2950001820030105540c10100645408603070048c4586d8401c01004003460308004270022980c200c8dc100060c80c04080282980c03010002a0a603064040f0006d8401c0b02000406
  | 6, 0, 11 => 0x314c04000a86d80c100c80c041260311406020005580c190109c006360306404120006d806020409c000a60304006020411180c2046808100060b88038160401589a4701808100060319432020780180c201f008001562d9680408001118401c010480a0a60304006022502180c190102000636
  | 6, 0, 12 => 0x4781806021380180c6501020004460308004080024980c2021008100560c8084e000d82984003010002a0a6030084e002206d8b42501020009160300c54080011180c200e240008164781806020400180c480180800156030811c020400180c4701808001560806406020402980c0204000520a6
  | 6, 0, 13 => 0x31140408000a580c20018084e056268184002138018200301020000a6031a040020411180c204b808100060e15810000d82980c0301020008b60304006020900180c2038008100063286404080002991220010200096603080323b0400180c950e0080094603080323a0400180c930800c04086
  | 6, 0, 14 => 0x308032600005580c0301020009160314804080286d80c9901808100060308004000aa618a819010c4000a603080e0021380180c1901808160063d0808e020401580c4701020002960e0080a150d82981c0601808001560304040190602180c54010c4004460319404270011180c20010bc00446
  | 6, 0, 15 => 0x4e01840021380180c200e030100060309404080006d80c201503c0044603080062a040018f406018084e006030642c080006d80c200e15810056030a03202040158b65a12808100061007004240002980c10100081e4460308032021e0018406601020000a64d87004080006d80c2015020009a6
  | 6, 1, 0 => 0x30404002091118406c01020000a60b8803802040e19440301020000a60308142020400181c20500081a0060308032020427d8661901020000a60300c0408002798aa200e0081a9d63d04040470102180c330102000446070180408000a58aa200e008c88c60306406020780182e4c1007000156
  | 6, 1, 1 => 0x319804000a86d80c1901808240060300c044a138018402a04000880a60300c040800111800060e0081007503080322a13801820200c808240a6030807c021200180c2012808001560808004082202980c200e0080a1360b80c04080002980c1901084001b60307004580a85180c100e008b0136
  | 6, 1, 2 => 0x3080040b001118b41c010200a9160324c06020400182e4701808100060c80c04270002980c0301020005760e0086200230298a80301020000a60300c04270011180003010200a0a50304034030102180c20228084e0560328c401c0401580c200e0002a8162d81806021380184075010200a0a6
  | 6, 1, 3 => 0x30800408531118001001808100a50304040450109d80c200c808941260001820030104940c2052820004461007044080002980c200c830100060300c0408000d18401901290100a60308032021392d80c200c8094812610064040b0002980c20012901044603080320202811800060109c00295
  | 6, 1, 4 => 0x320c04080286d80c19018581000603040401901011840190103c000a60308152020005580ca80180810006100f804080002980c200103c004460308032a70400180c201f008240063d08004270002980c1c060200a1b60708032020681580c75010142a1b60b87004410a86d8401c30020000a6
  | 6, 1, 5 => 0x324c40190104980c4c102ac100060180810000510d80c200e089188b60328004080006d80c8701020001b6030803802029fd80c2055008100062400c04080002982e4c10070dc0060316404000a86d80c1901020361462280c04080002980c8401020001b610070048c4582980c200c82000116
  | 6, 1, 6 => 0x300810005686d82e200c858100063d0a08e020400180c1001808101460306404001706d80c4e01020004460308032020a85180c101006404136100640412000298f420238084e0060307004242c05180c190180842006018081000052b181c1010064040d603080041200111800060180816005
  | 6, 1, 7 => 0x32c006020400180c5c0c808100060001806020780140c1a01808100060b880ea0204105800260e0081000503080386e0020580c19010002a2960700c04080002980caf1007010ae6030a032021380189a060180810056100084e002202980c2050008001560313040190401580c200e1b800ae6
  | 6, 1, 8 => 0xc80800150d8298000601808240052d96832020401580c190102000b460308038222523180c0200054881b6030811a02000558b65a38008100060318804080006d80c19010002a6360180810000a82982e200e0200081603080380259ac982e1a10064040860308038020004d80c200e0200ab16
  | 6, 1, 9 => 0x319404000a91180c20018080a1561009404080002980c4801808420060308004270010d82e200e008bc41603080c402000558380204160280a6032d406020400180c1c01048b01460308006020001180c200b020004460300c04081381580c7001020001b6000803802040e1440470102000576
  | 6, 1, 10 => 0x1686838020416180c20012e40044603070ac080286d8401901084000a60308004210011180c1901808101460300810005c06d80c2038008001560306404270286d80c200e2dc100060308032560400180c200c9a8100060308032020001180c200c80810366030803202002d9800030109c000a5
  | 6, 1, 11 => 0x30640602000b980c1915020001b603080320212051974200e008001561019804000a82980c20010002ab860308032230400180c200c808001364d87004000a86d80c540c808620563d01806020005580c3e01020b01460307018080006d8401c01178000a60300c04080022980c1010064047f6
  | 6, 1, 12 => 0x300c04000aa79838020400036bd60307010000886d80c190102000bc60328c40190400180c200e2ec100060300c04080010180c200e0300015603040ca19010218000601858100050308038021201580c100e008485860328404080006d81c1c010340a1b60300c04080005180c100c8084e1b6
  | 6, 1, 13 => 0x32880602040158f40610008002e6032f8320204001840a901020000a6000180602108014b41901020009160300c044a000558000610070041f5030cc32020401580c200c808002b63d0180408000a580c2001020f64463a80810050d82980c20418080015603194322a0400180c200c8a800156
  | 6, 1, 14 => 0x308032020905180c0204001801b60308004082205189a06018084e0060001804000a8a540c4c100644e0060306404270d92d80006140084e005031c006020400182e1c0b020001b603080322c0400183203010002a0a6030803202042fd80c03010002a4460e00824000d8298b6060180800156
  | 6, 1, 15 => 0x3130401c02855840a001020000a603080b202040158405201020000a610064040861029840c101020000a60b81820030102180c19018084e0560306464021880182e03010201a0060307004310291980c540180810056030800408029418401901020280a6030089408000a580c200c8082a4b6
  | 6, 2, 0 => 0x1006404001702980c03010200a0a61686840190102180c200e088100560e00810000db1180c20010005c44603040402a0411180c200c808007f60319404080026980ca9010002a1b60c80810001482980c200c808160564e01806020400180c0207800881b60308038c30400180c020400052446
  | 6, 2, 1 => 0x3d01840021381580c100c80c0427603064062a0400180c650103c00446030803860040158320204000c60a6032a804080006d8f40601808160060319406020400180c030102000c760308004000ab1980c200e314100063d11c04080006d80c0204000886362d9683202138018401c300002a0a6
  | 6, 2, 2 => 0x311406020401585acb0e008104160308038ca040018f42023808001560001806020405140c1010064040b62d96838020285580c200e030480060304040190109180c4c1007120006031943202040018040800110360a6030807c02040159920601808100060308004080032180c101f00810586
  | 6, 2, 3 => 0x31a040190109d82e7501020821b63280810002202981c200e008020061000c0408028298400200054880a60304006021380180c200e009980060312006020401580c4701808100561307004080024580c200c808600060319432021380180c200c8085e006030400602040298401c010340a346
  | 6, 2, 4 => 0x701806020401580c2067008100064481840021380180c200c8a81e006030408a030102182e200e020001160e008948c0d82980c200c80800cd60304040190103d8000601808002e50307004000986d80c200e0084800603080040f138018407001020000a63d01820200109d80c280c80800156
  | 6, 2, 5 => 0x3130401c3701580c330c8084e0060300c04080285580c200e0302400603080320259855800200e008020052d89838020400180c200c80810cf6268808e020400180c450109c001b60300c040800011898200e0200040603080f002040018f40301020000a6030408e0301021840190109c0a0a6
  | 6, 2, 6 => 0x306404050a86d820200c8084e0a60701820030102180c0301020009660b930401c0401580003010002a0a51006454080002980c20010213e4460304040021391180c192b020001b60b81806021380180c1901000081b61007018080002984a0204000360a6101d404000a82980c030103c00446
  | 6, 2, 7 => 0x5d07004000a86d80c201f030100060180810002202980c200c808480060001806021381540c2012808100560001864021880141c1901034001b62d80c04080002980c200c8581005603130401c003418b41c010002a916030800408001418060225020000a6030805427001118f4470180810006
  | 6, 2, 8 => 0x308110020400185a060800c040860308006020780180c200e008bc056100640408258298403201020000a60308032021081580c100c8082a1b603080380802a0580c1c010900a1b60308004082212d8000204000520a53d0808e020580180c200e088100060308038020fa2d80c200103c009a6
  | 6, 2, 9 => 0x308032026a00180cd301808100061000810004d0299520204000360a60300c04d20400180c200c8081e0060001820030109d4aa200e009a24160e00810410d90180006018a8100050311466021380180c201f008100060320c04000a86d80c280c808160060300c04270002980c10100642c086
  | 6, 2, 10 => 0xf406140084e0060307004080385180c1c278200a1b6
  | 7, 0, 0 => 0x32d440190102000e0e03080ea0204001caa0610070044a4638184019010204e0573b88038020400014e0610168320204015c00061014c04000ab018401c0102000d670001840190104800c171032c380204105c0c200c80810050db818401c010200040703080380204015aae063f080320204001c2e1c01020001b053800400301020000a6
  | 7, 0, 1 => 0x3080380200055b6e7a0306404080006dc0c201f8081000053819b4200e008100070308038026c8200ae200e00810006c029c40cb0e0081000053950380204000360a70007004080286c14c00100640427000298000e0300c0408003018ea02040000a1b70312040190108400e171007004000a829c0006100084e0022301838026b820001b7
  | 7, 0, 2 => 0x308032020434400e000b930401c040018401c0112810050539e80c200c808001572a08038020005414e001007004050a82980c1c01020001b1a3818401901020008a7030404019010204ee1c01020008c0d829c0c200e3742c080038000c4c10070dc0063b819b81c0102000e000300c0408000558aa200e008c808003819261c01020001b7
  | 7, 0, 3 => 0x307004080286c28e000001806021380140c932a07004310038000c2012808100062d81832020400036e0610064040800101c00060e00810580a30000c200c8581000603064044a0400036e061007004000a8d1c0cde100640408003818401901020001472d88038020401414e000306404000a86d80c200e008946446381926200e00800157
  | 7, 0, 4 => 0x7018403f0102000e1c01020001b052b1c5a0665870040800396c0c200c808001570001840190108400c000308038080020580c1901808100d00381840190112800157030803802043840ae0610070040800381c401c01020240005396c0cdf0e008100070306404080011036e061006404000aa79c0c10100701808003818201c01020b00a7
  | 7, 0, 5 => 0x31504019010200ae060d07004080006dc0c200103c1000223838380204000360a772018401c0102000e060e009c6080006dc0c200c8081000713818401938008100070b818ea020400036e0003080cc020005580c200e009a40802b818ca190102000447030803203010200ae061006404000a911c9a061006404080038b40c200e008bc007
  | 7, 0, 6 => 0x4e01840190102000e0673880380204015c00063a80810050db070040800054360a74481840020400088ee603080320204001c00170e00810410db1e80c1901808100071007004000aa5014e200e008100045829c20200e008240005385c0c1010064040870308038020401558e1710064040806801c0c1c010200a1b713819ca200e00810057
  | 7, 0, 7 => 0x3080380204015d4e000307004120006d80ce926080380800381840dc0e008100570308032020401414e200e008100005245c0c200c8084e000db8380c20500081000703070040802ba036e060d080380200055c1c060807004082c3818401c11020008b716818401c01020d2e5503080380204275c1c200e0080015053818401c010200a947
  | 7, 0, 8 => 0x308004080680088e200e009480800029c0c200e0080a150db818320301128100076481840190102000e063a80810000d829c00060c80c04000ab019d8200e008100572a818401c010200ae062a040401901021c0c200e008100075b9e80c200c8081600703080b4190109c00e0632880320204001c00171007004410ab16c0c203600810007
  | 7, 0, 9 => 0x16818201c01020b0e0624080320204015c0c200c91c040802b818ea0204000821b70308038020400026e0608080320204029c0c19018081000223bbc0c200e00800157030808a19010200ae0610168380202855c00061016404000ab019dc200e008100070001840190102028ced03080380204015c1c200e0081a004eb96c0c190180810007
  | 7, 0, 10 => 0x18320204000c6c060e00810000d851c0c200e008c80802b81840190102000d5700018401c300002ac00030803202000b980c200e088940800381840191900810007030803802040148ce002a070043100029800060c808100014b038401c010340005716818401c010200ae060807004080286dc0c1010064042700396c0c200e00824007
  | 7, 0, 11 => 0x3d08032020400014e0608080324701021caa061007004d10038380c200c808100570307004080006c80e06100700408003cdc0c1c010200a1b6ab818401c0102000f270b81840030102000e200e009e20800029c00060e05810000db1e80c2001020004470304040450c80810e06100700408003c1c0c101007004050ab81840530102062007
  | 7, 0, 12 => 0x30803202040142ae000300c0408068018b65a0e008100034b818401c010002a1470308038022523116e060808038020004dc1c063a80810000db81840a20c808100070006404080006c14c060e00800154f06dd26200e008100005383820200e0081a0070308032020400008e061007004f404001c00060102000440db01926200e00824007
  | 7, 0, 13 => 0x3080380204001eee000319404080011182e060e00810050db85c0c200c8084e007000184003010200ac000308004000a9118b6060e00800150db818380204000d21b703130401c040000ae061007004000a901c0c200e009ec08003818408601020000a70308032020780088e060e00894000a86dc401c01020000a1a3819ea200e00800157
  | 7, 0, 14 => 0x3080380204001f2e0610070040034855cb6200c808100005396c0c20010200044710064044a0400014e0003070044a4606d8ee0610070040802b9e84019238081000703080044a0400088e0003080e0020400181c06080803202043818401901020009670307004080006df0e0610064060213801c00200c80800150530803802040c40a0a7
  | 7, 0, 15 => 0x1840020400170c200e008100505101c2e1c010201a000db8183802040013a1b703081961c010200ae062a07004080286dc007a0300c0408003018a8200c8084e00703080380200055f0e200c808100022029c000610064042702b018400301020000a7030404019010202ae202d070040800101c0c1c01021f4000db85c0c200e0080a157
  | 7, 1, 0 => 0x3150401c010142ae5b03080380225231c2e202d070040802b8b40c10100640408703080320204000a2e0610064040870801caa061007004080038000c200e03010006000184075010002ac06100700408003a9c0c2012808100048b818401c010002ae272d9683802040000ae200e00810007e829c0cfc0e00810000db818401c01021f6007
  | 7, 1, 1 => 0x3068401c0104800e061006404d204001c0c202380c04080038001c200e0081a0560001820200c8084ec000001806020005540006100645408003018405301020001b703080ea022502000e0610114060204001c0cfc1007004000ab818401c013f8001570307004080286c14e0610064042700029c009b1007004000ab018401c010013a157
  | 7, 1, 2 => 0x6406020400014c5b030804a0204001c0c2022864042700381926200e008948c703080380200055c0e061006404080010dc5a06100700408003818d0200e008100570001806020400088c06100700408003fdc0c101007004003fb818401c010142a0a703081a6190102000e00030803808000458005b0300c04080030000c030112810006
  | 7, 1, 3 => 0x30700408002c836e0610070040800409c1c061000c0408003880380204015d00a7000000c020400052a0639880380204015c0c200e008009459381890200c8084e0070308038021200028e06100648e0213801c401c01404100005381840190102000ac7030803802040480ae062a070043100015c0c1901020001b71381a00202980810007
  | 7, 1, 4 => 0x3080380202c0c2ae0e03080320213801c00065480810000db1540c200c808100070306404081380036e1710070040818905c0d05100702c080038000c4c10070100560005c401c0b02000c5b0308038022f001c401c010200a0a823800401c01048000a603070040802c0c36e0673880320204001c0006100c80408003080380204014360a7
  | 7, 1, 5 => 0x307004080285436e0610168320200055c0c200e00810005fb840401c010200a0a70001840020780088c061007004050aa51c0c200e008100545b81820200e008240570001840420102000c00030807e0200055a0e060e00810000db8184019010002a1b783018401c0102000e1710070040868905c380204000360a48b8380c1c010200a1b7
  | 7, 1, 6 => 0x308038021202000e200e00810000a029c007a1011c0408003018401c010002a4b70007004000a86c14c0610070041200051c0c200e008100548b8b40c200c808100070304032020400036e002d9683802040158401c01021a200053818401c01020010870001840030109c00c7703080380204001c1c061007004050ab85c401c0102082407
  | 7, 1, 7 => 0x3080ce190102000e1703150380218801c0c101006404000abc240c200e008001570001850190102000c200e008100005359c002001020004405316c380204000360a72a838401c0103400e200e00810c200029c401c01020000a203818401901190100070e00894080006c14e000314804080006d80c547e070040800381840190102000467
  | 7, 1, 8 => 0x304040190102024e5b1007004000a829c401c010200069053818403e01020001470308038020442800e200e00894000a829c0c200c808100d02b818a820298081000716868401c0102000e1710070040800411c0c200e00810054f38000c100e008b01560308038020005426e061007004a404015c0c1901020001b6ab9340c190180810007
  | 7, 1, 9 => 0x80ea020400014c200e00800580a829c0c1c0134810000db8803202040c4000a703080320204000e8e0686880380204001c00200e008948c05305c401c01020821b70b81832020400036e0608080380212001c0c20010206200223c300c200e0081000700018401c0100026c061042c320204001c00062a070043102b05c401c010200a0a7
  | 7, 1, 10 => 0x7308038020400014e062a070043100029c000001808100005281926100e00810587100700408003a014e1703080320200055c0c200e00810008738000c20228084e0063d0184019010200ae061006404000a811c401c01020009d053818401c013c4100572a08038020401414e060c80c040813801cee0610064040800381820200c808100d7
  | 7, 1, 11 => 0x308032820102000e00030803202028558f40610008102700381820190180810007002e838020400036c062a070043100105c0006100640400023018401c010200a3470016838020400122c060e00810008186dc0c540c80810000db88038020005414347030803203010002ae000306404080286d80c200c808100b00381926200e00810057
  | 7, 1, 12 => 0x2a81838020400036e7707080380206801c0c200e00966000ab8001c200c8081a00600018ea020005436c000304032020406da1e060e00810000db96c0c2038008100070308032020782000e061007004080033dcf406080803202043818320204000360a70307004000a86dc4e0610070040081855c0c541006404000ab85c405a0c80810007
  | 7, 1, 13 => 0x307004000285436e00030404019010558401c0102000b2053818401c0102000917031a040190102000e061006404080018dc0c200c808001505381a22200c808100070001906020400036c8903080320204001c0c200e00a2008003818ea0225020001b703080380202b602ae5b03080320204015c0c200e008100045b8000c200102000766
  | 7, 1, 14 => 0x30803816040000ae0608080320225021c0c73100640408003818901901020001b70308004080011036e060c91c04080006dc0d11100640427003818405301020001570308038020400228e200e0081005052b1c0c200c8081012003818401c010200b1371696cb41c0102000e5503080380200055c0d121007004080038188a1901020001b7
  | 7, 1, 15 => 0x304040190102088edf10070040800029c2e060c80c04080038803202040001504703040403e0102000e0651064060204001c0c20010204e00223818405a01020004470008038020410480c200e008100005455c00201f808100005316c0c1010064040871006404080006c14e2d0307004080006dc401c0102000d505381838020400036ff7
  | 7, 2, 0 => 0x3080322a0400088e002681806020400180c1a10070040802ba3c0c200c808100070319440020400088e000313040190400180c481006404000ab8000c1901020364b603040341c01020b0e06100648e0200055c1c200e0081005053818380232020001b73b818401c0138400f16030810c0204001c0c202286404000ab88032020409c000a7
  | 7, 2, 1 => 0x307004080681436e200e00810050a829e32200e008100005385ca8200e0081041703040401c0b02000e9b03080380200055c1c060c80810000db818380204460001b70324c38027882000e200e00a2e0800029c401c01020004b05385c0c200e0082400700018401c278200ac2d03080380200055c0c100e00800150db8000c8601020001b6
  | 7, 2, 2 => 0x306404080005436e1010064040800029e12200e008100005381898200e020008170308032020005528e061006404080022dc0c10100640412003818401c0102000db70304040020400088e060e00800155906dc0c540c80c0408003818401c01190001570324c20200c80810e000306406020401580c4c100701000573a3c0c200c8084e007
  | 7, 2, 3 => 0x311466190102000e0649880380204001c0006018081027003018320301020000a70308032020400122e5b030810c0204001c0c991006404080039dcb65a0e008100070016cb4190102000c06101d4040800015c00100e00810580530000c200e00824056070184019010002ae064a880380200055c00060807004122c31e80c200180810007
  | 7, 2, 4 => 0x346c401c0102000e061006404a404001c0c200102000444d38000c190109c001b60308032020408400e0610070041200029c0c200e0080a1545b85c0c1c010002a1b70308038020400068e000308006020005582e200e00810005639e80c200c8084e0070307004000a86c96e0610070051a04015c00060806406020431dc0c1c01020001b7
  | 7, 2, 5 => 0x312032030102000e061000c040800111c2e200c8081000053818324701808100070001820030102000c0003070ac080006d82e061000810002238188a19018081000700018ca190102000c200e00810e100029cee061007004000abc74401c01020000a70308038020401638e0610064040800279cf40614064040800381840030112810007
  | 7, 2, 6 => 0x30800408001112ce000308038160401580c1c0112810050db8184019011284e00703378401c010200ae7703150380218801c00062a0640431003018401c010200a14700080c4020400014c060807004082c051c00060e0080a150db080320301020000a70347c401c0102000e0610070040868815c000634080320204308038028f020000a7
  | 7, 2, 7 => 0x2a08032020400014e061007004080044dc0c200c8084e002238004019010200a0a60304034200c80810e061007004050aa79e4406100700408003818a820010200044700018401c0109000d2103080380204015c0c200e008100090396c0c1c010200a1b72d81840190109c00e1c01020001b053e1c000e0e0081a000db018401c010200a407
  | 7, 2, 8 => 0x10070040802b6014e200e00810004a029cb6061007004050ab85c0c203a808100071007004000a829f0e003a80810000d8298aa1710070040820b81926200c80810007030803802250142ae17100648e0204001c401c01020000a7cb81820200e008bc0070701832030102000e061006404080015dc0c1c010002a1b05385c405a0e00800157
  | 7, 2, 9 => 0x3080040800110a2e0634080380200055c0c1c0148c10000db8000c1010064041261037038020400014e000304040020411180c1c0100082150db8002e0601808100060001944030102000c060c80c040800055c0c1c01020001b873818401901020003470308004080011014e200e008100d00101c000619864040800305c401c0102082157
  | 7, 2, 10 => 0xc03010200aa0610070052300055c0c2022808100022385c401c010201a0571007004000a86c14e0654080320204001c401c010206c000538b42e200e00810417000184075010200ac00030805408001118aa200e0081000053818401901020620570e00810000286c14e0008080320204029a1e200e0081000053818401c010200ae27
  | 7, 2, 11 => 0x304038020900036e4810064040800029c0c73080700408003818401c010200b0470b818401c0117800e000306406021380180c481000810002238195e4c10070100070308038022523014e061011c040800111c40450c80810000538803802000142a0a7000183802188008cce603080380204015c00062a00c040800308038020005415047
  | 7, 2, 12 => 0x308038029202000e200e008100023029c401901020000a5638000c200c809480860701838020005436e0626080384a04001cb65a0e008100048b838401c01034003470001840190102c00c06101d4040800029c401901020000a21b8b4401c01020000a70807004080006c14e2d03080380209001c00062608038000ab018380204001161b7
  | 7, 2, 13 => 0x3080ea020400082e0e03080040800111c20200e008001505381838020400037147000810c020400014c0610070180800051c0c101006404080a380000060800c04085030803802040024ee061007004000aa2dc0c200e008100093381a4a200e008100070307004080006d22e000300c04080002980c1901020001b31b8000c200e08810006
  | 7, 2, 14 => 0x188a030102000c061000810000a911c0c205806404080038000c200e009188b694818401c0102000e200e008001559029c0c200e008001548bae80c1c01020001b70016cb41c010002ac000308032020780180c1a1006404080038000c201f008100060708032020400014e1c01020001b6a829e5006100700408003800f406100084e006
  | 7, 2, 15 => 0x1c01020001b25829c0c209514c0408003818401c01020001470001890030102000c000311c06020400180c19010201a000db8803202040002a0a72d96838022502000e060e00810004f06dc00062980810000db000401c0103400346
  | 8, 0, 0 => 0x7018401c01020000582d818401c01128100080b818a8200e008100080005c0c200e0081005707018401c01020001b80016c0c200e0080015700018401c011280015707018401c01020009d800000401901020000a600018401c010002a9e7000000c2001020004460016c0c1c01020001b700018401c010200040703040401c01020000a8000000c200e0581000600018380225020001b7
  | 8, 0, 1 => 0x3040401c010200015803150401c01020000a800018401c010200a0a70701820200e008100080324c401c0112810008003980c200e00810007000000006018081000500019f8200e00810007030803802253c4100080005c401c010201a00700018a8200e00810057000000c203a80810006030803802040000a15800018401c01000b01570001840190102062007000000c200e008948c6
  | 8, 0, 2 => 0x1685c0c200e0081000800000380204000360a607018a8200e00810008000380c200e00810057000184019010204e00700018405a0c8081000700019be200e008100070b818401c0102000158000000c201f8081000600018401901020001b72a85c0c200e0081000800018401c010200b0370705c0c200e008100081681820200e0081000803150401c010200041803080380204001180a8
  | 8, 0, 3 => 0x701840dc0e008100080b81840cb0e00810008030803802040340005800018401c013481000700018401901808100070005c0c200c8081000700080380204000b00a703080380204000821580016c401c01020000a7030803802040002a0a800080380225020000a7000000c100e0081058600000401c010002a0a60001820200c80810007004240c200e0081000700018401c010200a157
  | 8, 0, 4 => 0x18401c010002a1b7001540c200e00810007000183802040000a1b7000000c1010064040860043c0c200e0081000700018401901020000a72d818401c010200069803040401c010201a00800018401c010200ad87000000c7501020001b60001838020400036e273b818a8200e0081000800018a8200c80810007000000c200c808100562a8380c200e0081000803040401c0102024008
  | 8, 0, 5 => 0x3b8380c200e00810008000380c200c808100070001838020400036d570001820200e00800157000000c20430081000600018401c01020004672d818401c0102000058000b40c200e0081000700018201c01020001b703080b41c01128100080001890200c8081000700018401923808100070001840450c8081000703080380225020001b800018401c010000a15700018405a0e00800157
  | 8, 0, 6 => 0xb818401c011281000800018a81c01020001b7000000c1c010200a1b6000000c200c8084e0060005c0c200e008001570324c20200e00810008001dc0c200e00810007000803802040c4000a70005c0c1c01020001b7000000c20018081000600018380204000364b700018401901020001572d81820200e0081000800018401c010002ab2700018401c010201a05703040401c0112810008
  | 8, 0, 7 => 0x2d818401c01020008c800018d0200e0081000700018380204000821b700018401c010002a0a72d818a8200e008100080016c0c200e008100570008038020400014f87000001c200e0081a00603150401c011281000800018401c011281005700018380204000360a700018a8200e008001570005c405a0e00810007000000c200e0080a15600018380204001181b72d85c0c200e00810008
  | 8, 0, 8 => 0x18401c010002a94700018401c01020008b70001820200e00824007000380c1c01020001b703080380204000b00a8000000c4c1007010006000803802040000a0a70304034200e00810008000803802040001504700018401c0148c100072d818401c01021c200800018401c01000821570324ca8200e0081000800080380204000360a700018e6200e0081000703080380225020000a8
  | 8, 0, 9 => 0x5c401c01020000a703040401c0102000148000184019010201a00707018401c0102000588000000c20298081000600018401c01290100072d818401c01020001582a818401c01128100082d8380c200e0081000807018401c011281000800018401c010200091700000b65a0e00810006000380c200e00800157000183802040002a1b7030803802040c40005800040401c01020000a7
  | 8, 0, 10 => 0xb818401c010200040800018401c010200034703080b41c01020000580b818401c01021a200800080380204001180a7000000c1901020001b60001926200e00810007030803802040000a1b80b818401c0102062008001e80c200c8081000700150401c01020000a700000401c010200a0a603080380225190100081696c0c200e0081000807018401c0102000348000000c540e00862006
  | 8, 0, 11 => 0x18401c0140410007000000c19018081000600018380204034001b7000803802040002a0a7000002e200e008104160b818401c01020001b800038401c01020000a7030803802040c4004180008038020400014ac7030803802040c4000a800018401901020004473b96c0c200e008100080016c0c200c808100070001840190112810007000000c200c8080015600018401c0102062057
  | 8, 0, 12 => 0x2d818401c010200091800019bc200e0081000700018401c0102000147000000c1c010002a1b603080380204000821b80315020200e008100080001820200e0081005703080380225020008b8030803802040000a0a803080380204000360a80b81820200e0081000803150401c010200005800018405a0e00810057000000c200e0082400600018401c010200a1b700018401c010200ae87
  | 9, 0, 0 => 0x18401c010002ac000307004080006d80c200e008100d0038000c200c80810006030803802040002ae0e03080380204001c0c200e008100020b818401c01020000a70308038020400118e062a080380204001c000610070040802b05c0c200e0081000703040401c0102000e0610070040800015c0c202d0700408003818401c01020001b7
  | 9, 0, 1 => 0x18401c01020620070008038020400014c0610070040800161cb606100700408003818401c0112810007
  | 10, 0, 0 => 0xc200e00810006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa6c000b118176769ffffff28100000005924004ee7f767690001c70000071e06ffe400fd18000000ce3830d7e81f01e0fffe3828f0e71e67a6dbffb118089896
  | 0, 1 => 0xfffe38fffff8e1f9ffffffff1f18e198fffe382810000000ce3830d7e81f67e9fffe38fd1818e090000000d7efffffffffffc0fd181fff69fffe38ff1f18e198
  | 0, 2 => 0xffffffb918089896fffe38fff81f01e00001c700e0e71e6700000000001767690001c700e0e01806fffe38ff1f0880900001c70007e0fe1fffffffffffe89896
  | 0, 3 => 0xa6da38b1f8ef86f1ffe400fd18000169ffe400fd18176769f93fc0fc001ffe00001bff00001fffffffffff2810000000fffffffd181ffe96ffe5c7ff1f071e67
  | 0, 4 => 0xfffe38fd1818e090ffe40028101ffffff93fc0fc001ffffffffe38ff1f1fe7f9ce3830d7e81f01e0ce3830d7e8ff07e1fffe38ff1f18e090ffe400ffffe00000
  | 0, 5 => 0xfffe38ff1f18e1980001c702e7e71f6fffffffffffe89896fffe38fd181f00800001c700e0e71e06ce3830d7efff01e9001bff02e7ffffffffe400fd18000000
  | 0, 6 => 0xce3830d7e8ff01e1a6dbfff71f18f99e0001c70000071e0600000000e0e71e67ffe400ff1f000000fffe38fd1818e090ffe400ff1f000000fffe38fffff8e1f9
  | 0, 7 => 0xffffc0fd181ffe00f93fc0fc001fff69ffffff2af7e00169fffe38ff1f18e1f9ce3830d7efff01e9ce3830d7e81f01e9fffe38fdf8f8e0f1a6dbff66f7f76769
  | 0, 8 => 0xffffff28100000000001c70000071e67ffffffff1f1fff9e00000002e7e00169000000d5081ffe96f93fc7fc001ffe67a6dbff201000000000000046e7f76769
  | 0, 9 => 0xdf3c30dfe81f01e0ffe400ffffe00000fffffffd18000000fffc30fff81f01e0001bff0000089896ffffffff1f18f99e0001c700e0e01806fffffffffffffe96
  | 0, 10 => 0x2e7e00169ce3a38d7e81fe1f8ffffffff1f18f99efffe38fffff8e198fffffffc101ffe00f93ff8fc001fff9800000002070001085924004c00176769
  | 0, 11 => 0x6c03f02f7e00169fffe38ff1f088090fffffffd1818e090ffe400ffffe00108ffffffffffe00000ffe4002810000000f93fc7fc001ffe00a6c000b118000000
  | 0, 12 => 0xffffffff1f18e198f93fc7fc001ffe06ffe400ffffe00169ffffff2810000000001bff00001ffe96f93fc0fd081ffe96ffffffff1f18e198ce3830d7e8ff01e0
  | 0, 13 => 0x31c5c72817e01e07fffc30ff18180180000000d7efffe7f9fffffffd181ffe00ffe400fd18000000ce3830d7ef1f01e8a6dbffb118000000ffffffb918089896
  | 0, 14 => 0xfffffffffff8e19800000702e7e0016ff93ffffc001fffff0000000000000169fffe38ffffe00000ffe400ffffe00169fffff8fd181ffe90fffffffd18000000
  | 0, 15 => 0x1c700e0f77f6ffffffffd181ffe96fffe38ff1f18e090f93fc0fc001fff69a6dbffb31f08999efffffffd181ffe96fffffffd181ffffffffffffd181ffe96
  | 1, 0 => 0xf93ffffc001ffe96fffff8fd181ffe9031c7cf281700fe1ff93ffffc001fff9ef93ffffc001ffe00fffffffd1818e0900003cf0007e0fe1f0001c7d7efffffff
  | 1, 1 => 0xfffffffd1818e090f93fc0fc001ffe67f93fc7fc001ffe06a6da38b11808809000000000e0e7066100000000e0e00061ffffff2af7e00169fffffffd181ffe96
  | 1, 2 => 0xf93fc0fc001ffe610000000000000000ffe5c7ffffe0180600000000e0e00000fffffffffff8f99e00000002e7ffffff00000000001fffffffffffff1ff8ff9f
  | 1, 3 => 0xa6dbffb1180898960001c70000000000a6dbffb118088090ffffffff1f1fff9effffff281000180600000002e7e00000ffffffffffe0000006c03803ffe001ff
  | 1, 4 => 0xfffc30fd181f0080a6dbffb3ffe89896ce3830d7efff01e0ffffffff1f089896fffe38fff81f01e0fffe38ff1f18e198fffffffd181fff9efffffffd181ffe90
  | 1, 5 => 0xfffffffff81f99f6a6d830b11808008006c00003ffe001ff000000d70f18e198fffff0fd181ffe80f93ffffc001fff98f93ffffc001ffe96ffffff2810000000
  | 1, 6 => 0xfffc30ff181801800001c702e7e71f6fffffffffffffff9e001bff00001ffe96a6dbffb1f8e898960001c7000000180620c3cf2017e0fe1ffffffffd181ffe96
  | 1, 7 => 0xe0f76769ffe400ffffe00061000000d7eff76769001bff00001fff9ece3830d7e81f67e9ffffff2810089896fffe38fffff8e19800000003efe001ff
  | 1, 8 => 0x2e7ffffff06c03803ffe001f9ce3830d7e81f07e1001bffd7efffffffce3830d7e8ff67e9a6dbfff7ffe89896f92400fd0800000006c00003ffe00169
  | 1, 9 => 0x46e7f76769f93fc0fc001fffff0001c700e0e71f6ffffe38ff1f1fe7f9ffe400b918000000ce3830d7e8ff07e1fffffffffffffe9600000002e7e00000
  | 1, 10 => 0xffffffff1f18f99e000000d7efe89896001a38000018e198fffe38fd1818e090ffffff2810000000ffffffb918089896fffe38b91808809000000000e0070060
  | 1, 11 => 0xfffe38ffffe88090fffe38ff1f18e198fffffffff81f99f6ffe400ff1f0000000001c700e0e00000ffe400ffffe71e67fffe38fffff8e1985924004ee7e00000
  | 1, 12 => 0xfffe382810000000ffffffff1f000000ffe400fffff06108ffffffffffe88090ffffffff1f18e198001bff0000000000fffe38ff1f0000000001c70000001806
  | 1, 13 => 0xffffff28f0e00000fffffffffff8e198ffffff6e17106108ffe400ffffe0000000000046e7ffffff5924004e07106108fffe38ffff1fe1f85924004e07106108
  | 1, 14 => 0x176769fffe38ffffffe7f9ffe5c7ffffe00000fffe38ff1f1fffff00000000e0e71e670000000000071e67ffe400ff1f00000000000000e0ffffff
  | 1, 15 => 0x1bff000018e198a6dbffb118089896a6da38b118088090ffffffffffe00000a6dbffb1181fffffa6dbffb11818f99e000000d70f18f99e0000009108089896
  | 2, 0 => 0xffffff281018e198ffffff28f0e70661fffe38ffffff01e0000000d7efe00000592400080000000000000000e0e70661fffe38ff1f18e198fffffffffffffe00
  | 2, 1 => 0xffffffb918088090001bff0000089896ffffffffffe89896ffffffff1f089896ffffffff1f1ffe96a6dbffb1f8ef9ef7ffffffb9180000000000000000070661
  | 2, 2 => 0xfffe38ff1f18f99efffffffd181ffe90000000d7eff8e198001bff000018f99e5924004ee7e00000ffffffff1f18f99efffe38fffff8e090ffffffff1f000000
  | 2, 3 => 0xffffffff1f088090fffe38fffff8e198ffe400ffffe898965924004ee7f06108ffe400ffffe70661fffe38ff1f18e198ffe400fffff8e198a6dbffb118089896
  | 2, 4 => 0x1fffff00000046e7f77f6fffe400fffff76769ffffffff1f000000ffffffff1f18e198ffffffff1f18e198ffffff6ef7e0000000000046e7f76769
  | 2, 5 => 0xffffffff1f1fff98fffffffffff8f99effffff2810176769
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa2776db13934d55dffffff02849445495db6694ec6d66749f249d6c1606f1ea6f24104fd7b62b214ce38b2c3e01f09e20db628c3647b5baea24996b1392998b6
  | 0, 1 => 0xdb6293e9f90e159ffffff3e9f94e5590db6280204104108ce3efbc3e01f4deb0db6283e1f10e118000000fd7b6bbab6f27fedfd7b7fff5d0db6283e1f10e118
  | 0, 2 => 0xffffffb3bdbdddffcfbebac3e41f49eaf249d7c1e0ef1ee70036690000144549f24996c1e0eb1aa60d80003e1f00a0103041453c1be0b615ffc996ffffebbab6
  | 0, 3 => 0x50004170d9c68651f2412dfd7b62b35df2776dfd7b76f75df03fc0fc425ffe00003efb00001d4debffc9960284800000f27fd6fd7b7ffeb60d88d33e1f0dacf3
  | 0, 4 => 0x36003c1b10e010ffc10402848908a2f03fc0fc425ffea20db6693e1f14e559cfb8bbc3e49f09ebde38f3c3e0df0fe30db6003e1f10e010ffc104ffffe2b214
  | 0, 5 => 0xdb6293e9f90e159ffc9ffc3e4ef1fefffffffffffffffffc23e92c1601f48a2f249d6c1e0ef1ea6cfb8bbc3e49f09eb0dbefb02849d4debffc104ffffe2b214
  | 0, 6 => 0xce38b3c3e09f09e3a24996bd3b29b8b6f249d7c1e0ef1ee7000000c1606b1aa6ffc104ff7f62b214f27704fd7b72f2140d80003e1f00a0100db6283e1f10e118
  | 0, 7 => 0xf27fc4fd7b7ffe14f03fe9fc425fff49f27fd600001444000db6293e1f10e159ce38b2c3e01f09e2ce38bbc3e01f09eb0036013c9b90e051a249964c42422200
  | 0, 8 => 0xf27fd600001444000008d300000d0ce3fffffeff7f7fffbe0d80290284800149000000fd7b6bbab6f03fd3fc425ffee3a2499600000000000000004c42422200
  | 0, 9 => 0xdfbefbc3e49f4debffc12dffffe2b35dfffffffffff6f75dfff9b6c3e49f09e200089200000908a2afffbebf3f39f9bef249d7c1e0ef1ee7ffffd6fffffffeb6
  | 0, 10 => 0xce3ebac3e01f49eaffffffbfbfbdfdfffff72cfffff2f31cf27fd6fc425ffe00f03fe8fc425fff080d802802040001085036694c42566749
  | 0, 11 => 0xfc03f02848001490db6283e1f10e118f27fd6fd7b76f614ffc12cffffe2b31cfffffffffff6f75dffc1040284800000f27fd7fcc2dffe41a24104b139209014
  | 0, 12 => 0xfffffe3e1f14e518f27fd6fd627ffea6ffc12dffffe2b35dafffbe0204104108003ed200001d4ca2f03fc0fd7b7ffeb6fffffffffff6f75dfe79b6c3e0ff1be6
  | 0, 13 => 0x31c1453c1fe0b6150db02002041001000000007c5b42a210f27fd6fd7b7ffe14f00100fc5b42b210cfb8bac3e41f09eaa24996b139209014ffc996b3bda998b6
  | 0, 14 => 0xfffffffffff6f75d0fc03f03a4a001eff03ffbfc425fffeb0000290000000149fff72cfffff2f31cffc104ffffe2b214f27fc4fd7b7ffe14f27fd6fd7b76f614
  | 0, 15 => 0xf27fffc1e0ff5fefffffd6fffffffeb60db6283e1f10e118f03fc0fc425ffe00afc9beb33d2999befffffffffffffffff27fd6fd7b7ffeb6f27fd7fdfbfffef7
  | 1, 0 => 0xf03ffbfc425fffebf03fc0fc5b5ffe100186493c1f00e419f03ffafc425fffaaf03ffbfc425fff49f27fd63c1b14e4100006493c1b60f61da24996fd7b6bbab6
  | 1, 1 => 0xffffff3e9f94e559f03fc0fc425ffea2f27fd7fde2fffee7000000301900801050004140c0c606410000010080800041ffffff0284944549f27ffffd7b7fffff
  | 1, 2 => 0xf03fc1fc425ffe410d80290284800149ffc996ffffebbab6f24104c1e0e21204ffffbefffffbfbbe0d802902848909eb00000000000908a20db6693e1f70f71d
  | 1, 3 => 0xafc9bfb3bda999fff249d70080840441a249963019008010ffffffffffffffffffffff83a4bd5def0d80000284800000ffffd6fffff6f6140d8028033d2001be
  | 1, 4 => 0xf27996c1601f08a2afc996b3bda998b6cfb8b2c3e49f09e2afc996bf3f29b8b6ffffbec3e49f49eafff72cff7f72f31cf27ffefd7b7fffbef27fd6fc5b5ffe10
  | 1, 5 => 0xfff9b6f3fdbf99f6a2499681200908a20fc00403bda000b60000003c1b00a010f27fd6fd625ffea2f03ffbfc425fff49f03fd2fc425ffea2ffffd60284944400
  | 1, 6 => 0xaff9b683241909a2f249d7c1e0ef1ee7fffffeffffffffbe003efb00001d4debf24996f1f9eb9ab6a2499681202918a62041043c1b60b214fffffeff7f7fffbe
  | 1, 7 => 0x50366940c0d64749ffc105ffffe2b255000000fd7b62b214003efa00001d4daace38b2c3e01f09e2ffffff02849d4deb0db6283e9f90e1180d802903bda001ff
  | 1, 8 => 0x908a20d8029029d800159ce38f3c3e01f0de3000892fd7b6bbab6de3efbc3e0df4feba24996fd7b6bbab6f00100fd7b62b2140fc02d03bda0015d
  | 1, 9 => 0x36694c42566749f03fe9fc425fffebf249ffc1e0ef1fef0db6283e1f10e118ffc104b3bda09014ce38b2c3e05f0be2ffffffffffffffff0d80290284800149
  | 1, 10 => 0xdbeba3e1f19e9ba000000fd7b6bbab600362800001041080db6003e1f10e010fffffe0204144508afffbeb33d39d9be0db628321d10c118f24996c1e08f08e2
  | 1, 11 => 0xffc104ffffe2b214fff72c3e9f90e118efffbef3fd3fd9feffc1043e9f80a010f249d7c1e0e61645ffc104ffffebbab65db6287edfd2e3185d80004ec6c22200
  | 1, 12 => 0xfff72c0284904108ffffff3e9f94e559fff72cfffff2f31cfffffffffff6f75d0dbefb3e1f14e559003efb00001445490db6283e1f10e118f249d781a0ad1ce7
  | 1, 13 => 0xffffffc3e4f6574dffffbefffff2f31cffffff0e86946549fff76dfffff6f75d0000004c424b2aa25db6690e86946549ffffbeffff9fe9fa0db6280e06106108
  | 1, 14 => 0xdb6287e5f52e318ffc9d7ffffe6b6550db6283e1f19e9ba500041c1e0ef1ee700000000000908a2afc104bf3f20b014000000c1606b1aa6
  | 1, 15 => 0x3efb0000144549f249d7b1b9ad9cf7a24104b139209014ffc996ffffe2b214a24996b1392998b6a27fbeb13939d9be000000bd3b29b8b6000000b1392998b6
  | 2, 0 => 0xffffff0284944549ffffff42c4d64749ffffbefffffffbfe000000fd7b62b2145db66902849445490000004040420200aff72cbf3f30f11cffffd6fffffffe14
  | 2, 1 => 0xffffff329d94c559003efb00001d4debffffbefffffbfbbeffffffbfbfbdfdffffffd6ff7f7ffeb6a24996f1796b9ab6ffffffb3bdb4d55d0000410000040441
  | 2, 2 => 0xdb628bf3f39f9befffffffedfdfff59000000fd7b62b214003eba00001949aa5db6694ec6d66749ffffbebfbfb9f9befff704fffff2f214afc9963e1f00a010
  | 2, 3 => 0xffc9963e9f80a0100db628ff7f72f31cffc104ffffebbab65db6284ec6d26308ffc145ffffe6b6555db6693e9f94e559ffc104ffffe2b214a27fffb1393dddff
  | 2, 4 => 0x366900001d4deb000000cd626b3aa6ffc104ffffe2b214afffbebf3f30f11cafffbe3e1f10e118ffffffbfbfb4f55dffffff4ec6d667495000414cc2c62641
  | 2, 5 => 0xfffffefe5f5fff18ffffffffffffffffffffff0284944549
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 299 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 299 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 299 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 299 then wireAt i else 0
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
  | 5 => 287
  | 6 => 1511
  | 7 => 2631
  | 8 => 866
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x36915c6e367ee69b352e520c34fb73a0349538793491cca93468935b32dec13331d4d6983189683530a647b83086777a2fdf6f0a2cffc5802bea49682bbd987a2b407584293198a628ea55d0283c593426eb532e264306422604c94525b2598125ae68822373317f217780812037fdd41fb08a231f0063171ede97f31cb5a2751bf639761bc771ce1ae5b2ff1a936ca81a5daecb1a59990d16dcea6e15d62fa013c3fd8e11cd9b8b112eedf6105dadcf0ec135520db7b7c40b77978f0b2842820a83e3da0a3ffcd209ec0ffe09864767094262c709388a3408f8215308542237085356be07cae2d506f786ca0603c58b054ab4f50467430003cb433d02790a71
  | 5, 1 => 0x6c103c216bfcfbeb6bb0d9db68a57f7467db894d672d706e667731ab65cb1fc96533077f6486ce7664560512638fb5e163354951628688bd5f76e72a5ee5e2ef5eb1dfe45db443715d420ecf5c7758c55b294edd5acc3f315aaf26a059c5805559022d9557da8a6957cb5fb555123ae654a21ba853c4606553ba00ae52bc643b528dfc17518a3f0b51393a7c50f6bc754ff9a76e4ebf43224e0a92aa4d0bc2944cd75e004b4b3b7c48cc812f47cebc8d462bcb2545d52d2744b096ed4415d34043a825a643823a94426676f941a861b840ba5b3540b5004140017a773f950e9b3f7d65843cf5a5533b78c5fa3ae3282f3aac4c70377d550c36e4113436b577b0
  | 5, 2 => 0xa71d73b9a70633c6a594ee85a2fb9d29a0429ed0a038f0bd9f7a5de39eb042b69e7da0929e6c55399d19fb089cb6955e9bc418eb9a8b1f3e9a85f2c09a6f57509a58a62499a73606971bc9609524a15a948a01199488098592985ff3924842b89040b3658f61e7f98cd55da78c8eded38c8d3e8e8b9c93cd8a82f0f18a7a619388532f4e871b949186f5210b86c4810885b009ec832da07d830088c782ac796d807adf858027be527f9571727dbf113c7d26d44c7c88b9a479868b5c7958d4a2791c3d13785051b87843331877cb72c477b6298476954a767679cdd37469759d730afe847267b57a7076a9db6f2f3e976eb321426e8795176de2bad96d47d6de
  | 5, 3 => 0xe3345668e2877ba6e20a58b0e1c428e6e051e634e01141d7de616f63ddb5365add86ef43dd1a5b1cdc784baedc1fe1a1db7e5f8cda95f881d9c48d6cd8d802bed4fef9d3d4ab8b88d3ef6c57d36516f2d28d092ed1556e71d05ceb7fd038f059cfd4aa60ce26ce0ccdb492aecd19ba09cc4435e5cbaa262dc9980d90c8abf071c4f33d7fc3de51e6c3a52380c30660ebc2658410c0b5f32ac0026d60bfee7491bc411b58bc2a5fadbbbd19b1bb129817bb0821abb85b0051b777dfd4b4e6f6afb3f07972b2489eb5b1d5c981afad4e7fae7454d2adf37c5fadbceb4aadb40f2aacb691b3ac9cb79cac6b6625a930a5bda8728574a848afa6a7f90b00a7e62363
  | 5, 4 => 0xff96645bfb0be655fa3e8d76fa210620f9ebae8cf71b4d1cf6ea2bfef6d31ea9f6874ecaf5592d33f1d270def1617f61f149d1d6f0e49168f05a41c2efe2422fef6ca042ed48c9c7eb7d63beeb49c56aea97df12e96f0d91e8122c65e7b67604e7b00257e6763ec2e5ecb232e59fb600e485db8de3c2f777e34e40d0
  | 6, 0 => 0xd43642b0d26bcb40d0a60820be0aa640bbd6d130adf71750ac4b14f0ab461420a945bc10a86407d0a061e75094760280909612408d7f62e08c25f9308a714d30832773007a5bb9a075b3a910759c822074255f006d6eb8c067a67630678a510060d28c706051eea057147610529895f051d64840502ddfa04e466b604a4952a048acab804834d980470056d0448c12a041b54f603ddfe9703dd4ee703d0b8ca03accbf9038e6100035fcea9031fab5e02af974302a663da0280170e025ab3f50253e85f02490c8301f737e101eae11801b79ac201b3055e01a789f2019dd2b7015d1969011c75b8010c7f3d0100f23900cb1dd7009f4309009c45e2004c81e6
  | 6, 1 => 0x1615b491161312c515e0cb1c15d62fa015b4bb4d15ac2a151589168715027dcd14c27d32145e7f4914230f88141779ff13e41b8f13bc664f1395ffd21371ea3b13688dd71365c85113566f2912fe460612d470381286d944128657041284cb921271e3f51240b330123618ff11f7aaf711ef7e1e11b9230c11a9344b1194e2b1116923371139f3311123dc551115284c110c79011100fb3f10e7a1df10cee5d0107e23351068ae401020af170ff712230feca8e60fb2b09b0f74457b0f197c460efd143c0ef542660eee80ce0ed212710eccb7400e9fc0db0e6880cd0e2146200ddd3da30dd015840dc5cc340d9a77b40d8d25cb0d875dbb0d8621160d587b96
  | 6, 2 => 0x21c73131215637d5214bc169211d202920d3d932201e97411ffff4061fe34fc91fd528dc1fcf205b1f9212df1f32b6a61f0e1e4f1f09cf241ec9d5a61e9014ad1e8c28661e69c9711e606d0d1e5d01b71e4065cd1dc680671dc1dcad1d7550671d4cc50c1d4a39ee1d2d55d31cced3aa1cbf8a3c1c7d73901c6cc9c41c69b91f1c618a131c18311a1bd6766d1bb9f6c01b87ef7f1b76026b1b5444181b49f20b1a47b8891a406bb01a0b62021a01bb5019c16db319c0ab4d19b9c868197e5ef61863fe96185c9519185ae1601848abdc18347cde1823fdfb181f5fc117f65a8a17ba9f9317b9fb3117425245173f9e6016dae89f16bb1a6316ab8c8d1620265c
  | 6, 3 => 0x2f2c82c92f189d8f2eefd7962ee623c42ed02c682e82a1ca2e5bad002e5574d52e30e4122e00a7792df2d40c2d4ed0932cf144a22caa65ff2ca7cc942c5ac6462c4711d82c1735d62bd47e112b733ad42b7031d72b5925ee2b41b3bc2b3163af2b1934422ab3b9702a8e2df22a1d9ecc29f628f4297ad690293198a62921bb2e290fed9f27561b7f274d730427430ccb27065c3826ddd90626a0448f2691432b26170d4525e3b21e259e58a9259ae1112500500524df4e5224d25dd224c81d6124ae2f3924abf432244cca3b2402d3e723fb0b5d239187bc2387b4f0235d45e12305f11522fdda5c22f1b08522c7b82f22c3cf3a2284bb162203a06621e1406b
  | 6, 4 => 0x3a606af23a31872b39c9086839c80b9e39c0a0c13954b1923941750539236347390e7f5639039e2538f2304838d58c6a38c471a438b45c8c386673b238405340382baf333707b3ff36d9b4fc36d6c92c36cff677369f127c3693c3e3369015323689b529367c9017366e3501364d8167363a5f0b3612c938352b559b34d4440f34bd92e3347d8d753457dad03407ccd53400b021336c14393322ce8032dc4f9d3295111d3267de99324e2065321769a032124cbd31e99ce631c5184e31c3f5af31a90e843190fe983172c346313fda033123d1e4310ed4d930c5e47b30c2e3c530b3305b30629bd03040afb73034f1e73024775d2f6155352f5f720d2f3697e7
  | 6, 5 => 0x4447b1f7444564c643ea0f7e43e4d1b543ceee1b43a4ce5742fee4d342c4c09f424b1022424498f2421e5f3741ff933541a861b841a05d9741826078417ecd7641551204413002274126cadd40d6e24740cc880140c2b53a40c2a889409b99ae40939b934070c6fb4054aff23ff9db443fb9c1a73f699ed53f3a67de3f328d423f25fd303f1ba27c3f082ffe3efb67733eef160e3e91306c3e8abf5a3e88570e3e7b2ce93e599f8a3e3881ff3e242ad43df392da3de30d8c3d7b1e3a3d6089e83d3ceb933d36ac1b3cda17683c7170173c6368d63c5378da3c1908f93be654c73bcc4b8e3bc408253ba880133b9159273b4f31813b1a8d8d3a7a9b573a6f5c95
  | 6, 6 => 0x4e22d51a4e0a92aa4e08c2864dda01624dba4a4a4db593914d87b0104d7eddfe4d4ce0c74d4bf5194d133c384d0ced414cec15784cb5d10f4c7f9d1c4c2f60cd4c26926d4bef001a4bcb27e54bc0ddfd4b7220a24b5630e74b294c914b0b17e04adda6c64ab76f764a317e1a4a1f5f6c4a1daa524a1954ce49e6f54449e0b47b49829e90497426334969ba194933e6b749002d3b485dd2f4484da17e48306b3647e5f29a4747137847040c4046d58bc646d1d881460a201e45e26c8945be32a945b8653245ac58af4589bf6d454ff16e45407027453be978453171104521b9134505ea0145005fe044fcea2d44a54b1d448e35d3447fd654447bba1144504dfe
  | 6, 7 => 0x59f9b536594dab59594d5d8b5931249a59100d82590925a258d02910585efc9357d48a5957c0de2757a97b625717d57a5702a0ec56fbe908566b1bc1564852af563ba7845622067055fba6e955e336b255e2e1dd55a88e4555a644b3554216e8553fc82355239fa45516c73854e9d93354c40c2c54bcda89549db3bc549b957d5483357b544cbfa354245947541d3785540044ef53face2353ed5d7f539379b353465784532cb0b053284a6c52d9e090529fd4715216040d51f23e4c51aad1d9519f80d0519326a250c5c0d450c056b750be3ba7507bdd2c507872c450049ecf4fb865554fa4fd2b4f2cf1304f119c1f4ee4194c4ebf4acd4e838fd64e3b60b8
  | 6, 8 => 0x63a19ae9638fb5e1637ea3ce637dd55d6379ff8a63768884635e23ba633f992e6307a40662f6c821625ed43b625429c76218058a620c498f6201fa3e61f3c83e61f3746161eeb3da61d2147161d1004061c0a98461b904bd61a85c2561a2353161569aac6124a68c611f8b6660d5834a60651d3a603fdd4560217d0e6020365e600ea66e600365095fe4edc55fd8dde25f587d315f513ba35f3c4d2a5f114b5f5ebba2bd5eb1dfe45ea128205e14228a5dc9e8b75dc9701e5d97b4845d900afd5c63d1545c6222725c2b19735c1939e35bff68055be80f765bd592685bcf282e5bcaf8065bb55b165b3d2b4d5ae602545abe5d3e5a5361505a50a5335a4e1723
  | 6, 9 => 0x6c87b1306c49263f6c42bd1b6c1e99236bf9ec0e6bf69beb6b467db86b2ed6a86a4730886a41da9a6a3c55526a2224ed6a1cc26069d44aeb69a24dc1699d5ae369904ec9696c486b695f5e08695eee986930cedc692616bc6871fec76862f5076859eedb681bba6868168dea6803735367f9341f67e244ad67ae2a06679fe645678fa550677ea6c867734ea9672d706e6722541e6716f66866fa535166bf861a66ad06a5667163046666ec9866557dde6620040a660f12ec65ed0a986597a6e76572215665492409653d59ad650613eb64eb336364daa81564ca4e0864ac648a6441eeb36434111b642f74bd64201dfd641d25ff64182a7d63e0c13663bf2ccd
  | 6, 10 => 0x77efbb20778245b9777fa359773af4a0772d50a87721d81e770682a876ccafd47693927c764a6ab375b80651756581a8755d90c57553af9d7548eccd75050aa974c2296c74b8d12f7477d09074297a2b741207f974096bf273f197fe73ce235973c44ac673a501df736c3eab731f84b872abecfd7267b57a724d4ca172066a1f71c830eb71bba17271a8d4f0715da11471375cf970fa776e70fa58cb70f1bc22708c3aff704a0485703bd372703567c270170ee06fc85b4c6f56000c6f2dc9df6f1e76456ef0fd586e8795176e5703cf6e5459166dd0a4426dce3ec56dc98be76dbe4c296daf88776d6917e56d2707096d2462836d081f8e6cc7a4906cb5921b
  | 6, 11 => 0x844379378436cdab840982358393756383379cb68305193682de378c82ce3d77824393da8231c22281ba835b8160dbc58108f5d5805e44418056590480519ef1802bc0267fe1dbb17fce30dd7f9eaafb7f707bdf7f5b88137f5676647f4231517f31549b7f1d5e307f100bf67ef95b797eb1071a7e5fcb207e5dc07f7e11cb8f7dcaccc77da14b1e7d8e09817d2a16627d27fdac7cc585e57cb729807c52afb07c437ab87c3bea8e7c19cf5e7c06f5ba7c04effc7c030cc67b44aa547b3832d67b17b0a87b0e55097aaf71917a8823087a6377e17a5cd7ba7a3561e27a2269da79fa3d2a7998b8a4797feefc79113c1b78e9a6f378894706782415f17822218c
  | 6, 12 => 0x8f7538648f3aa0618f2f69968efb67e08ef4204d8ecdf5448e468e548e367cb48e33b70f8dfef2118dc4d94b8d93088a8d4cc6098d269cae8d1551f88cf7554b8c0b847c8bdfb77b8ac3be668a6376c68a5ff91c8a472eee8a3c4ab58a0cff1b89f8d20e89df78ae898c23a9898accc68989ed48892b7069892520da88ff030e88f7ed9488e8713588c93c0688c17b5588bcbace88ba37188898bcd58888c9e787de97488744cd6f8741630787191cef86f5210b86a45425866ded6e8621016d85c8a9d2857ca7af853652b1851f2d3a8503d0e384fccbd184f6b00384e96f5d84e5599f84dbed3e84d985728459466c84575b04845419d184509c018447ce41
  | 6, 13 => 0x9b856afc9b67b3eb9b2e8e1c9b12380c9afdfc7d9ae0eead9ada798f9a6ef3dc9a6b2f9c9a5e985a9a58a6249a51c30e9a46c5a09a3f78c799fbee8299e5b93a99e092e299bfb86499b6c0ac992e5bea989d0be2984c5d2698332bf197fe8bcd97a7848897a07dec97864c6697094fc89708cd8896c48f3496bc0d4c96b4667e96a8270196a2e6ef969a8ba7965dfc629649590c9629c09b96053d6d9602e23c9593b8689570d314956a186395521fb29539ce0794e3535594b1cd8f949d3f269482abfc948022a493f9af5e93bd593893545b7e92c819c692985ff39288659b92061b9090a3c228909f891c9096fc15907e46e0903a2914902d5b0c8f964d7e
  | 6, 14 => 0xa7f3db10a791003ea743ffb4a70ac69ca6eaaadba641e8a0a63adfd7a6069ca6a604e1c6a5d8cde3a57bcc25a571d5c1a56ee8c1a563ffd6a53b618da5320529a4e0dc78a4a0ea3ea450fcbda435290ea426ad4aa3e6bbdaa3b84e1ca39094d3a32e3a92a325f6f2a2c2dc51a2c09647a2b6dba1a26028aca20645e4a1f7c6eba183d2f8a10aa72da0c02c2ea0bf761da06ff038a04df24ea035290ba02e8ed29fa7a67b9f63aed09f2c21d19f20f90b9eb63d339e3c3eec9e302ffc9e2dbe589df2f75d9dca5ceb9d13f6189d04a42f9cec72299ce8f44d9ce633969cc07d259cb6f3629c7e66799c78d10e9c60972a9c12144c9bfd33f29bb587509bb15990
  | 6, 15 => 0xb4c3263bb474b0cab46eadabb3cf3019b3727226b369f629b35841c1b31aa30ab2f970cdb2f6302eb2a00218b2692c8bb25a7d1fb0e6776fb0971bbcb092b641b01816d0b00d48f8afa254fbaf9af3daaf8b9ab2af6064f6aee36e06ae821ed7ae0dfb26adcf72ebadb569b6acf2378bacd99b96acbcd32faca685adac7528feac498916ac420587ac0bea5fabf9d74aabea406eab8c48b8ab89b380ab52d306ab45d184ab40c0d3aaa33bbcaa8d3b09aa4edbfeaa20cf2daa1ba8b3aa092616aa08e6d8a9f71bdda98ce447a97c057ba95c14e2a958e588a9565332a930a5bda8f12ebba8d53f8fa8cc5a0fa8c87fb1a8711726a86ece1ea85c13d5a810745e
  | 6, 16 => 0xbef21a8bbeb73b7dbe90db6dbe6adee1be3b277dbe2a70efbe2947dfbe139075be0fdd30bdeeee03bdd81e3ebd6bb6a7bd4824cdbd3f88c6bd3d4cbbbd279bb1bd15572dbce783c6bcd70bf3bc3289bdbbdc6d40bbcc3a82bb98d8bebb85b6a6bb836975bb7f03f3bb129817bafe0e6cbad964f1ba856800ba5bfb4eba27d8f6ba258489ba170c41b9c71582b98347cab967ef2cb931ca15b9249721b91a75eeb8b137b5b87aec77b857a0e4b81d8059b7d1a042b7c2bf7bb75ec621b7370895b72c9af9b71c01a3b71a8f34b7177026b6e03558b6b2aa9eb69714b8b68ff8e0b68d3f41b679c064b63e3c62b6396c22b60eb366b51d79a9b4f221bdb4de2b96
  | 6, 17 => 0xc7480661c730334fc70cbdc8c7031957c6f57ff2c6ea62b5c6912979c661f438c6536b2ec62a954ec61d7a4bc60655a9c5f73f3fc5af0796c58825bbc579978cc557ffc3c53e5dffc53ae732c539299ac5256427c4ff6cf7c4f84ef9c4e6d6e9c4e2c158c4b17033c4acc54ec4abe846c45140e7c448986cc3dc88dec3ba7026c2d474bfc2c8fa7bc2b1b8dec2a4d4e0c2a241e1c28a9bcec2664afbc264fb50c1fea900c1e8b9cac1d07aa7c1a954a1c19cda02c125c4ecc1145a7ec0d5ef5ec0cd3770c0c1c251c0a868f1c099a3bac0920075c06570b4c05647eec053f2e0c053bd09c031eb0ac021bcacc01a274ec00bf33ebfc9af50bf9dfb78befc5a5c
  | 6, 18 => 0xd49324e4d4906393d482d94ed43d47ebd3844ce3d30d2cddd2f72c48d2db501fd26749dfd257e6b1d215a0d7d1f9bc49d1b93100d1a9def0d1a85ea7d1793065d137b9e5d1353bf0d10c6695d0b88d60d061f1fed05436acd0225c70cf994254cf128f08cee1c5a4cec03db6ce39edb7ce1dc8c9ce1b7673ce10bd20cda7723ecd71102ccd26ff85cd150e54cd12494fccc445c1ccc23d60cca46978cc39c357cc1b0ff5cb892c67cb2680a6caecfae6caea151bcac81641cac18e86cabba79aca327103ca205255c9d3559fc9c4f4b6c9995479c971a381c95241fcc8d7d18cc8d12b51c8a00258c821000bc803b5f7c7dbf01bc7cdcf61c7b7219cc7532bbd
  | 6, 19 => 0xdee7a8b8ded964a1debf8920dea5caa2dea4dd2ede7b137ede3480bcde041239ddc6eb95ddb39b1edd86ef43dcf3760cdccb3a10dc7c0061dc64c43ddc411534dc1ef069dc07d8eadbb96274db8e20ebdb660eafdb47ae8ddb26fc24db20fecbdb19ed00db026a6ddadf9f98dabb3a45d9f9e288d9e25243d970df08d94e9e42d9438228d93a3e7ad931ccedd90874f4d8cf3627d8ab5538d86e7b6bd809222ed7f56e8fd7f4e241d7d48127d7d39770d7bdabc7d7a5179dd7979b6ad7328f67d716e291d70a7acfd6ef311fd69bfcb3d688bc7dd60edc18d5e4bd61d5ace93ed5522739d541986dd5382a44d50d5fc7d50ab7f3d4f74eaed4cb34d5d4bbe7a0
  | 6, 20 => 0xeafe40eeeaea0956eab56fb2ea85fe8eea7eb1b5ea3b6269ea213204e8ea7e60e8c5605ae8a2b168e85c76ace84ad1cee80a176fe7ea3437e7d206d0e7880934e77c6697e7480676e70a37b2e6f39f6ce6e03e8ae68b6b6fe68a060ee6646590e6548af5e6527f1ce63c5efae5fd545ae5f699f9e5b53478e5b4834de59a0f94e57d2d2ce4ed14c4e4a398e0e494ac88e460b090e458c67ce3f8c59de3a7fda5e34271bfe32fc98ce2a22ed1e286c68be241ea16e228a5abe22238c8e217e931e1fd7feee1cf3bdbe182af3ce1210b08e116a627e0fb4a22e0e498f6e01f4375dff5b8f9dff22a20dfd9d0cbdf6f1cf8df485550df07e75edf02f006dee7e14e
  | 6, 21 => 0xf342f4abf32d38b1f31f3848f26f60eef2644912f24c59b8f23f7728f236ffd9f2215959f1caadf9f180e19df1750596f1601fd8f0fbcc03f0fb6a57f0f0c939f0d9e08cf0d1fd4af0d13919f0ced0cdf0c1c55bf0ad64dff0ad550ef07a1c88f079126ff051a0a1f03bca7eeffd7ab0efeea5c0efd5c5d9efbc1374ef7727a5ef489846ef199bb4eed4a278eec03c89ee9e00a2ee717e61ee46e2d8edf013deedde2a89edd1972bedbbe582eda498a6ed8c4959ed886f62ed7b9ae1ed38c0c9ed2150faece0d81fecdb2a90ecd731cdec4582deec269e66ec071a80ebf3a9aaebf04543ebed4b1aebcf91e8eb8da11feb5ef217eb522039eb4770a1eb06a017
  | 6, 22 => 0xfc1db866fc02cecffbcb7151fbafc72cfb62567cfb459d3dfb2a67e5fb12faeefb0f47f2fb0aed12fae858c0fad3ffe0facc73f7fac267b8faaeb4e1faad2b10fa8ade6efa76e4f5fa10a9a0f9b4162ef9adc51af98820aaf9449ff0f92deb93f8dbffb1f89681caf85db49af859f57cf7d0392cf7493c8bf718ff20f6c233d0f692b891f6929f93f68bde85f685e050f65866f5f64971fef62c85d4f628545ff60718b4f6044b0af5e2db17f5dedc51f5bcad07f5b8f93af58e3b9cf57f1f75f554a286f5474caff53fffd6f5062225f50417c0f4fecc89f4d65e1ef4c44cddf4bea8a3f4998b8ef4772400f4087909f3ffd669f3ef80fbf3d87690f3cfcdc1
  | 6, 23 => 0xffc557bdff9cf290ff834111ff64ab25ff2ee50eff151072ff10f3e3ff0be989fefa4e62fef815ebfea4e05efe911be2fe7e8b05fe76cbaffe6d8d11fe560c07fe2517e7fe0eabd9fdf9659afdf4a2a0fded9a48fdec5f37fde39c2cfd3b5006fd242085fd03f230fce56d7afcd4034afcc55477fcb4516bfcb3934ffc847625fc813e75fc6bed45fc6b3af2fc516273fc5115fefc4287cffc2cb9cb
  | 7, 0 => 0x6afa0d906a947f10694c235068d4b1306864c4b065b88aa064d8f9d064147e20620bd3c05ba4eae05ab6a7705a82a2b0584bedf056caf3f055450540532d23705205a4f04e70ca904ddb57304d4175504c71a4f04b1bc0e0499b2c104715e16043d33b9043b1561041cbc3103f28e3f03e863b503ddb4b703d42f3f03afd08103ad58cf03931c01037feef9036321e0035dd96e0331cac602c256eb02beec8302a36d9d023de7c80229321f0221091901eb76ea01dfe0b3019e8ae90195105a018e0d15017d26160178a597016dcd98015f40100147cdde014657c0012ea7810104396600fb7f9100ed4cdb00d64fc300b5812d00a8eff1002526510014ac10
  | 7, 1 => 0xcd35b190cbb9b490cac17b70c9328990c3025590c2d1daa0c1f09b30c11c00d0bfacb4f0bdec8060bb7522e0ba8a9e60b9ea8320b66943c0b2284d00afaed940a9cd3050a9c486d0a5db90d0a4b7ec00a2d480b0a01adfb09f0a3aa09d41c9d09ca1cde09c8d28f09baeccb09980d660993718c098a34cd097a53e0096d9aea096007a60954ed4d094b711c094262c70933f6f0091a04a80904fa140904360508fbb0f208f2644d08cb9ce108c04d1d0895d519086df8bb08359101081475360812e9d208028ac808020f3107fc058607f8a01807c8d1c207983db6078c5152075d40f70750f592074491b00742b3f40735b008073325e006ebfec006d1977a
  | 7, 2 => 0x12a15cce1290fb0a1288b04612865704127f9ba212724685123727b51231c29f1227f09d122391de121f887d11cfc046119a20571182c6e911664cfb1157991f113c00b61138b0dd11319c9311209b47110fc78210f31c5810e7a1df10c9a57610c791381056c74b104dd56b101cf3100fcf05c80fbdc5bb0fb19ba80faba70d0fa403fd0fa21c940f5e8c8c0f52f7e70f44efe30f4449ac0f2caad00f27162b0f232de10edabba70e6cda8c0e677d710e61175a0e5684bd0e5350640e4468b30e41de8b0de54b1c0de050250dde4b6f0dcca99c0d83a50c0d6a41550d4c56d90d4b6ee40d2f75e70d2e8f990d2e4a990d2ccb870d2562560d1f677b0cfdf231
  | 7, 3 => 0x18b8ed9a18917f94186b8f5c18667dc9184e84e3184376711840553e183e4131181b6ec817f65a8a17e17fa417e0543f17d900ce17bee38a17bc20f0178f9dc8178cea6b1783d36c1781f163176707ad172babbb1700e99016e53d6716c7550716c4ecbb16a0d74d168319a41682538b167ebc1d1635ced61620269715d62fa015c5698315c44f1c15bd0243159b56a6159301331585b98815653d6815460aa9153d41e015303b8814c1c47914b7c4bd14aa5247149a4ea11491a4f11482dc6f146907d914563a57141a2b171419704e140f45a613fda56313ec0a3313cb4ab1136100211357233a134446bd133bd65512f5088e12dd98a112d6417512b62121
  | 7, 4 => 0x1f904b671f4ee6cd1f0e1e4f1eb906901e9a33da1e99e7201e9742441e90f7041e6e6ef41e6120171e4065cd1e0dc2821df4fadf1daf8ff81da4e0dd1d7fe65b1d7b23f11d7aa8531d7550671d64beba1d1a31a91d0839f91cfddd5e1cd264771cc999b01cb356241c9533741c71cf231c54452b1c0377111bd07d241ba9074c1b9b06e31b8f4bc21b8240731b23c71b1b0cee2b1b01564c1af426b81a8dde0a1a812e9f1a7ee44a1a23412a1a0fd8341a0a201f1a0397ba19ed676819ec258819b9c868197a92de19729319196c97d4196926bf1968ee0f195e483819570811194a9f6819324a89191c88071915a6ab190748be18f4e10a18f4153718da7e67
  | 7, 5 => 0x24b3998824ae2f3924a4de902495026c2485e17f247297eb245dbecd2457de7a242c635c242a74e02405f5cc23efb98523e95a4623b057b32394dca1237b121b2346b73722e3617622c1e04522b12ef022b0f35f2284b33322670883225d60d4222a6a2d22272e9b21f5914321cdfa6821c06e8b21b82f642193e1a3218b094a21883b572181ace6217a002e216f8e382161cccc214d3e85213b829921377717212934402122d54a211bb9722118d8ca21125065210940e420edd6ff20e5768320d3d93220bc90ad20b14afe209a73f820814bc42070a08e206d00e3204cfb9c20448ff3202b40b22016bee32014b884200f57e91fcef5c61fce16b31fc1b365
  | 7, 6 => 0x2aafe6892aa950482a71985b2a556fe22a3c23122a1fbbbc29eedcbd29e3d32f29dab51829d6735129bfe79b2988c78b297cc0d4297add0d297400f8294cfc672935e746292cb8d4291ac24329083cb2290449ee28f2496d28e07b2128c6e80f289b9dc2289b697328992b9b2898a3ce287632fc28708577285eafc82841347c283a5cab27c003a927bf8f0327a98b80278f668c27872db92773e486276e21f72718f8a7270999bf26d06c1026be4a4f269d0485268316fa260ac4852600b84625f87f7325f197ff25eb7b9e25c7bf3b25c57f8825ae6568259e58a92597e269257d279f2578e98625613c1524fce11724f858f224f266bc24cde72424bc32c9
  | 7, 7 => 0x307c5741305bb512303ac8283034e8e0303247ff2ff39f242ff00c9c2fb4080e2fa75c792fa0d4092f9ebac62f8b2d892f840f8b2f63e8272f4cd03b2f3d30c52f33f4072f2664432eee210f2ea07b222e9e1f372e939f012e6849702e1f778a2e1add622e19b6e22e12fcf82e11824d2dfd8d012ded15fc2dc672312dc1bfdf2db0d1882d9502332d7eac952d505d862cf5eb502cf45da32ccc5da32ca922b82ca651be2ca5acfa2c9ae42c2c7c11932c42fb072c01dcf12bfc03b82bf2a7542be088a62bc1b1ad2b93415e2b8ad2742b6d142c2b5099a02b4d82e32b411ce62b343acd2b08aee72af131462ae3339f2adf7d9b2ada82fe2aca669f2abdab9c
  | 7, 8 => 0x35c472663597574d35937adb358f846f3572de9c3564cd08355ab1d03545db6c353ffe893535d36d3532e67c352f04e935017f8434d1c21a34c3851934be319534b3dda734a388d63490cfe2349084c7348ee9a334824e4b3472477e346c53a4346473883434cfff343104be342c2e133403b3df33fb4bbf33e6190833de028e33cd0b6c33c385f433b8069c33715e5d3363921e335cebe333598140334f6f94331102a833036e7132f5b1f632efb38032b0148932acc09d32ac8e8132a1551e32998b1f329818b0328aacd0327951d13276ea7c3217679231b6f59e319beb65316e3c87311656bb30b655e030b5147d3092a0e2308ead5a308a8d7e3082ffd1
  | 7, 9 => 0x3c359f823c25f26d3bfbc27a3bd146853bc37a773b9f76a43b9777a23b900a923b62a3043b444df23b22fa393b0fb5c53b02a7df3b01a1ac3af5e5423aefec363adff73e3ac40a993a9deb413a46f6ad3a2a98543a1fbb533a046aa139f7320a39f5ae2a39bb472c39a6d15b3977cb6c395f96ae3911447f390561ba38ef733138df448338c5ae4938c12eb938abdd893893beba38879a0738816de9387cf53238650d4238610513385db80938168c59380acf4537ccf07c376cca45376a4f69375224b5374100aa37302a0a37223166371fff31371be0213715fedf3709d18b36fc90e836f8386a36f04d9436b3f57536936f6836607174365b88e635d968a5
  | 7, 10 => 0x434d00234334ab1843327a6c432efcf8432c864e42fd434042f9159c42af24ac4295a5d34280a2d34258c7cf424c63d041f4dbb941bbd4fa419a071c417af1b140ee780340b04b79407cf67340677ecd40277e1a3fe0c39e3fdde7cb3fcfecc43fcd58ff3fc6f07c3fc3ead63fc327663f36e8fe3f1506d33ef2c9303ef1fe203ec4f5c93eadf8b13e9bf4f73e964f9a3e82574c3e7a10813e51fe3b3e4848ff3e4191e33e4085f23e354ada3e2a98cc3de6cc3b3dc8296e3dad09ed3da80a963da22b0c3d98ed6f3d927cff3d6b71c53d4d12c53d35d18c3d2d1dd73d1bc8603cfa499c3ceaa2313cbd1f853ca233863c771e663c5fea2a3c5378da3c3f4bcd
  | 7, 11 => 0x49309dc0490997204906d41048d4dd8348c91b3648a98b88488fd2cb4878fb7a486b9cc5485e935b4859eb604852ac274827f3ac4807ea3e48026f4a47c2ddf34798997147869c2c475a45e5474faf68473de1b2470b4f5746f8474e46f5e80846da15bd46d9577146cfadf846c1ae0546aab0fb4697f60b466a8462465ec409462ac211462101e545df76c645bd00e645b2bcb64597e2294591ff1b4566e491455cdf53453f5dcf45256a4c4520d30e4516de6e450fbe90450d58f644e9c20444cab21a448b58424485a31a443b24d844242da6441ac05743f8662a43f73adc43cf42ba43bdd24743bcd98743a70ae543a4a4f943734da5436f3207435ff13d
  | 7, 12 => 0x4ffb3acc4fe0a5e34fc4320d4f91cd7c4f84e4414f5a6fd74f2f59724f25ad804f2308104f0a25424f0945814f06e9054ec6057e4ebf4acd4ebdb7684e84270f4e4532634e42b01a4e31041e4e2ff7f04dd1aac44dae62e54d7c1ea04d6d7cb44d62de5e4d5e5d8c4d5b6d054d5415874d20604a4d08351d4cadf95a4ca53e9f4ca3de694ca0b7c64c99da144c8b8f134c87034d4c5afc6d4c2e2dab4bf87aaf4bef9b8c4bb6a0f34ba363834b9c124d4b940b2a4b8379624b6d7f204b5abdb94b5a26174ae58e0c4acc8af24a97a0934a7deab24a53b16d4a07ce474a04c69849f1948249d78fd049d5ab9749d415e249c137dd499b52454993a7f0495faea7
  | 7, 13 => 0x55eaa36555e7a0d655e3586255d9162255ca84545593c9de55825803553eb09b550d954955073dee548cc5b55478803b5469c3a65466d4b0544cbfa3542a9fec53fbbe5e539944a45385715653763ef2535c33d45359b3fb535120ec534c3a7b532e71fa530dd69552fe543752f219fd52e5c7fe52d739cf52b8d9aa52946c0d527c77db5271f78f5270ec6c5266b942525dc762524b30b6524975c852368d01521c231652162d2851e1ba9751d54e5151cea8ce51c3d1ac51c18d9f5195f844517c49c551750ba6516bff1c51172c0150fece0850fcb6f250f4e59f50e8a9c950d632f750d022c950a187cf503e3f225039711c5036a9805013ea855011dd49
  | 7, 14 => 0x5b3c72875b26af105b10def85b0a164f5b04d3015af33ad65aef23a75add61335aca5d735ab8a9c85a9cf1fb5a910ab55a64b4d15a56ee1d5a24f22f5a0603555a01ccf159f480a959e261fb59d88ff459d2e09259c5ddbf59bf3e1359b7ce73599d706c597165865943b1655931249a59276f5e58fc5c9c58c2ef5958ac94e158a76e4c58a40ae158a0143c5874c9ef585d57bd5847a614582571e6580cf40058039e4a57db40a857c41e7d5785626657792f8b574a3c075718f8f75714d8d75710d068570a160756f73cc156f3747f56d1b67056aa40985697767c56951586567c05d55679d043565e118d56498a45563a3637561961b155fdc57d55eab2a9
  | 7, 15 => 0x60d6c19560ba84b360a3fb55608f820d6088d7de605c2bfe604d60856044b9cc603fd0126013f4556006ceba5ffed7895ff7d54a5fe063185fcd3a315faaa4325f8fd8525f83829a5f6459b65f63bb305f59a4cd5f1a8cf05f165cf25f0fe0325ee0352e5ed1d7c75ebaaa545eb355125e8bce515e8b96fb5e88f3ec5e85061a5e6437225e4e7aea5e1f89135de06f1b5dcd12ab5dcb1cfa5db8f9435daaf8da5da62f275d2de73a5d05d38e5d017f515cf009a45cb8336e5cad19eb5c8c99095c6222725c5f9ddf5c46243c5c4617e25c2c90b25c1389b15be7e2d45be23d125bb7f0d95b9cccf15b96d7675b7c89cb5b791fcb5b6d297d5b5cf9ab5b5a915f
  | 7, 16 => 0x673f53e16739e7116724a5556722ad0067084ae967068df5670425a966cfa9b566c18c796678e4496673126166704cbc66661737665731e36653f889664bccff6625159d662141df6608f77b65ee170e65b8ebe565af630c659ebb80658fd5736564da5565611cc96555e603655258d66551e045653bb5a9651a057865131c6b6502a58764b5ceca644ca876643c9fe56438425e63d0608263b72ebb63b2961b63a5592a63965c28639387b8636680266354dce7633cbe4b6322425c62a89ff762796e4d62415fa362387e78623567bb622d0e096226b0da622150c761d9161e61d3b15861d21e8961d2147161c7627361a7f2f16178d6cc611e602560fd5a82
  | 7, 17 => 0x6cdf4af96cd1684b6cca26066cc879026cb455396c873f416c6f25de6c6e52b56c453e1d6c24c4ee6c0ecbaf6bc738476ba70ca76b9ca6a46b8cb2cb6b78b4ba6b408f3a6ad963c86accd4e26ac5e7666ac1261e6ac103f16aa9d6126aa02f9d6a9e81306a5e2e496a51184f6a4b76f66a0f01a36a08220869b46fdc699d812669904ec96986998d69860ef46983d67d697da35769627b6269506ea269431b19693d9ecf691e7a1968e6746468e0d73468e057d568c3f13e68bee2ec68badc8d68a3fc9b689eda7668939ee0688509b668832f4968750ab067f8c41b67d6a2c867c3a34567a7d460679b211f677670876773c1ad67712e0c676ae4a96742a7d3
  | 7, 18 => 0x73b11193739f2b39739605b4736c3eab736b23c97367eba9734d34767349cac2731d845a7312259072d87a3472ab5f4f72a64171729b2e077283f4cf72796bc3724e750b7210290f71ece1b871ebea7c71686d2e7162ac1e7127655870f6939870e8ab9670db175f70cd5ae470ac39d170a9919e708c3aff7084376f7081a13c707543f1706fc19e7025aaa36ffd07f36f93c2616f8e9e8c6f8602856f508a4a6f43ea976f1f7e7a6f0f0e2a6f0c25ae6eec8df16e6813916e6656486e62b4746e2ca2d66e27620a6e0c2cba6e09f0ed6dc9e3346dc5812b6dbdca856da3d86c6da19bfd6da0e0b56da0706f6d939a626d8340c86d72199c6d31c8a06ce67487
  | 7, 19 => 0x797a41607976ef16796125a8795d766978f708f978db4aa878d8d13c78518cc6784d1d88782718a177f91bf477ce9f7a77c708b577c666a777c0114b77af7d4477af2cdf7787b707777fa359776bf483774bfb86773d6e78772d50a8772b419d771e70057711717b76e595be76e3013076d3771076d0c1e376abcfae769ada32767c459b767b2076766c6af6766a83c4765f42f57647dc267630d8f8762c3e5d761ade5975f001ec75d26a9f75c01453755f4484753c1a057532208c7527fdbd75201c5374fb6bb774e4177e74d49ade74cc570674c7f68274ab750f7480d24774653a047440dbf174381a62741250437404923d73e7dc1673d2f70573c4e757
  | 7, 20 => 0x803070bd80231ba07fda735e7fd996ed7fcb0c4b7f821f9d7f7e231a7f68fc7a7f617f3c7f5b88137f4a638f7f45c3837f348d087f2c3b7f7f18940b7f08859f7eeda02d7ede64a67edd58257ec462ed7eb7f9e87ea33a917e9e811e7e6fdc217e5eb0787e4c27237e2ed4767dfdaacd7df44e697de629e77dc1594a7db8f8e07da992dd7d6ef37c7d308eda7d1299d67cf100207ca023387c9f7e7c7c9266867c85f1297c765a027c2e85b57c1ebfe47c19cf5e7c07eeda7c00a2017bd9c1ce7bac4d1a7b8cbbd17b8055d47b7c8fb07b6af9b17b5f89e47b07922d7af607237ad120b07a9eb29b7a5716df7a5120837a2269da7a038d9179fd9b5b797b37ee
  | 7, 21 => 0x85b1d8b385a3bc0f858ef5c185721f6a85437c8085401d7f8510a58d84f3169584eb872d84d6fa6084b1beab84aaecad8498ca8e8457d78384366cf78428a1a983d7eb6d83b647ca83b0974b8394a9d48369a80983660a3a834f6b1f834689b88346864d83079e2782ff2eb582e87a7982dab29782c9e5be82c16af282c03d7082b6236a82b0af5c828c74e7823c15fd8236f38f82320d4c823070a881e1f67981dc083d81db245381a9776c819ab9cc8189d035817fea488147aab08146daf58145da45812d517a810ac0a180c6784c80c5473880b8c97c80abe6ee808d6ce0808067768061f03280583af68055f8b0805199b480500fae8048c2d58032d812
  | 7, 22 => 0x8ce6acb38cd297818ccad26d8c8fab938c8d50fe8c4458048c3afb688c39f18b8c13567c8bd6858c8bc200e88ba664528b90331e8b55b5f88b4eeeb38b3b80918b33bd8c8b2f2b7f8af1cef78addff2e8a8bb4988a7a9db88a6f105b8a5e23ca8a4f9bed8a1656d28a053d5f89f3be1789dea0d689dd480289c7447a89c21aea89bf6807899d86de898c341e894e9e1a89284873891c294588e78e8188ddb23a88d6051288d08bc488c3bb4f88ac191588a143d8885bec338856635b8838fbc38820d24187f2185f87d4a50f87ada55d87693cd58764b15b87377158870c485c86f88a56864e09f286453eb9864345b385fefde185e004aa85cf5b4385c3ded6
  | 7, 23 => 0x92ddd80692bd2e2e927b06c792646ea3924e31199238a3df923619c091f26bdb91f0135a91ecb7d991ec9f6e91d39d7891b813ea91950952918848ba915e54989129b391911fadd9910a122a90d177e590bd70ec90aa020d90943691908ece02908d554b9083054490825d66907751c8906c0573903b5a439007e3a18fca94378fbfd9898fb464b68fa4fb548f8c10978f7891658f69047f8f53ddf38f4ddcde8f39efcb8f2f8aec8f295bc48f042eb78ef1cae28ee8cb438ed88acd8ed1d8468ecc8e8d8ebc5e088e6302838e3d634f8e3270a98e1d627c8dd3064a8db72a9c8da5d4788d927a558d9225708d8425078d7d71178d7869e68d0a84aa8cfb942e
  | 7, 24 => 0x9811f11d97fafd0c97fa955c97d861f897d1cea797c9d3fe97c30c2d97b2375997b0ed7f97a3ebd59781008d977abe1e974a5a3996fce5c696d72ef9967edfc8967e209096603ea3965f7c33965c9589964c72dd963c09ef963193be96305e1095fefb6695feb81b95e2991095cc8b0495c7433b9588eb7e9556175c9553881e95522fc3954c91e4954c1bfa954a07bc94f20c5594e8795694d8a18b94b8dcd4949a1183949410e39492ddb2948722919481e9869475b1e394726a86946f1f6a9466b5f3945c20c6943673ca941f7fc493e120c093d647e993d56e6b93a98caf934eabff9344a7aa9341c3e193384e8a933784ad92fb6e8992f74da592e53e37
  | 7, 25 => 0x9d8cd93b9d78660b9d4e037f9d44baad9d3f16bb9d3df8079d3c54e89d14bd429cee05e09ce503cd9cdc8e519cd5fbe69cb402869ca6bdbc9ca1e3d89c755d789c6d66999c50d8e09c4f9bc39c13384c9bea9eb89bdd22859bb404629ba8ca2e9b7ebf0d9b65def89b52b2589b3429579b2df4969b0132a19af3a5179aef61679aee5c629ad9e68b9ad2e1509acc70499ab8455a9ab04c199a9a44729a84bbe69a759f419a4f8c709a4724509a4707359a43ff8699eb329f99c997e499b2b20c998841669972845b995d02aa995421089944d26b990e95b299016ebb98f5fe4c98dbb86e98c6cc9598aadf4f98a20661984f0df3983d13b89839f57d98267747
  | 7, 26 => 0xa2971898a28a69a4a282eb8ba27497a3a26fa34ca26c1df5a26b8c33a269922ba24b4faca241a4fda223d9d4a21667e8a214e643a214873fa207c741a1b636a0a1937491a18ed7a9a14a8c27a13bd84ba1146739a0eca533a0e18795a0c800cfa0b0d0eba0a63845a0a0262fa0809e73a07a6a93a06bbb55a06a0ba9a05bb1f0a0573ceca04acc1ea0430a9ba03a73ba9fd634209fbed9729fab95ca9fa9c7779f9f4eb09f8844ec9f7a2af59f6c35d39f67cab99f56ae149f487e6f9f2debc79e8fb9389e837a919e7b41be9e722cba9e6f30de9e68ddc59e672afb9e5912e49e4d099c9e33d4ec9df7d4cb9df02fc19deb9d439dcf7e389dabcbb79daa7bcd
  | 7, 27 => 0xaa820f7faa6baa8baa631bb8a9fe6fc9a9f55f67a9f47719a99fc019a97ad6a0a9744f92a9536d8da9167feca91417a0a8fa0dbca8d17e70a8cc5a0fa8983c61a86f31f2a86ece1ea862bd1da8255610a82101fba7de7870a7db6d6fa78d22eda78974f5a785dcf1a778c454a77550a7a7752a14a76cd643a765d7faa76199bca75d1072a73369e3a721479da6e4eccba6df396ca6c09631a6877131a6768364a65cb2a4a5f1ecc4a5daf213a5ae4bb6a5a64e1fa5a3cc47a59b2848a59a240ca57de989a57dc04fa573b270a5669223a541de1fa511c71ca4f94880a4d4300ea4b7b929a4add89ba4626ff5a3f3bc78a3d38329a33be304a30914bca2c09647
  | 7, 28 => 0xb2069b61b16daea2b165918ab15d9913b1200722b0e12fb9b0df3a84b0d33885b0c810ccb0c0470eb09a7092b08687b5b085131bb03e1077b03b1c5fb00c731fafcba01eafa392a4af957413af8c2072af81c9c5af2bc6ccaf20b614af2022c0aee36e06aea16477ae49084eae45eeb5ae129a99adfaec91adf95653adf473f8addc392fadd85335adbb5be8ad73fc81ad642a73ad508131ad444677ad1760b6acebc603ace7c7faace3ce9caccfe86cacc344cbac8550d0ac6a27a0ac08d977ac08012babf9e0bdabd61055abbdea01abbbc2b9abad731dab965b8bab94a992ab65e7feab4e75ccab4e691bab49c28aab1f5c25aaf7e2b6aae07084aadcfb89
  | 7, 29 => 0xb9a1b450b99a00ffb96455b7b95bf854b93df28eb93a9098b91f90c3b8fa157bb8db78a7b8d80bcbb893cf1fb87a7005b8460adcb82ebfcdb804a938b7ec80c0b7da88b1b7d3b0e4b791368db763de43b749d50ab7401fceb72f4b60b70b5daeb6e2d1dcb6e02c80b6b24b4fb6af85aab6aacb56b6967739b6942656b67d10dab647135db63e8ff7b62871f1b5e1844eb5c668b8b5ba85f3b5aa49adb5a64868b5902909b5739d95b558942eb554a760b5151766b4bd3eacb4ab1ffeb4265a72b4122ae2b3fa7eaeb3785f25b36b082ab3686ebfb35f22cfb33ae863b3129c5ab305c3a4b2f88354b2ed23ebb2bc2bc8b299699db28cc84eb275c1e6b274a0a9
  | 7, 30 => 0xc09a8ddbc06ea26fc062bd7dc05328aec00f909ebfdda1e4bfcdd77abfb0bb14bfa287cabf8fc338bf8928b0bf851e63bf74c458bf653cc4bf625b31bf1f539ebeef2f27be9f0fa5be937088be4929dbbdc5a021bdbc3f11bdb59ca2bdae04d1bd9e2a49bd9d384abd9047cbbd63b217bd55ac4fbd2dda18bd25eb34bd16353ebcf03cf9bce0ee17bcafebb1bca9ea1ebc8cd216bc878051bc7607b4bc36926bbc1ee734bc1d1430bbe6e79bbbdfa26fbbd5c741bbbb2494bb623255bb35131dbb151e4fbb067030bad603c7bad421dfba905f61ba78f0efba6ddb7aba47a138b9f8020cb9f6f76eb9e25545b9dd9279b9cd3fe6b9ca7d3ab9b16abcb9a82248
  | 7, 31 => 0xc703088cc6fe3e7cc6efaa1ec6e14c64c6ca0f67c6b536b4c69e7be3c686c8f2c673f56fc65ae8c0c64c00a3c5f87b2fc5d82793c5af0796c59ce8e8c53b428bc532c1fdc4e571b1c4d9d7b5c4c61561c48575c8c4828b8bc45b15b3c43bc065c40ed679c3f04a81c3db5c70c3aa5cb7c3827a75c36f4d02c35cbd48c3552577c3499464c3101f35c3077362c2f3dd45c2e53db0c2d317e5c2c49cf4c260275fc24d104cc23da4f7c22b236ac2290d86c1fb6626c1ce592cc1b1df49c187a99ac16eae9ec158b17ac14fc581c1438dfbc13bbc25c127140dc124aa0ac10c93d2c10adb92c10593c9c1009540c0e8ca8cc0df4715c0c3705dc0aefa8cc0a7fd53
  | 7, 32 => 0xcdd100f8cd8e8064cd6d5593cd2585cccd207d1bcd18a10acd0bb4e3cd083060ccf7e195cce6e03eccc52a17ccaf2f41cc8ae98ccc7a28d9cc6e980bcc5dd503cc5cc0d2cc54468ccc4e89a5cc4c6a16cc42fc48cc32a41fcc2a050dcbfc8ba3cbf50b6acb914436cb69ce5ecb50d9e6cb5012d4cb349801cadd9f3ecac05273cabe2c2bca8f259bca54dc08ca3cd449ca011952c9f1574ec9c45eccc980ba33c966dd57c947634fc93653c2c928a34fc90b667ac8ea1c45c89fe31cc88c5676c8833829c87d6749c87c4895c85530b0c85246a6c840f805c82744dbc815b42fc8144c74c8084020c7e4a317c7d63409c7b58e37c775e74ec766568bc75da8f3
  | 7, 33 => 0xd4f0f799d4dfb9a3d4cb34d5d466f399d45b27ced455c97ed42e0e53d40806fed3f580b8d3eb1e9ad3eac63ed3d3e2c2d3c51035d3a8e0f7d3a57e94d39eec29d388e184d3787394d35d4250d3571d07d33a7929d338bdb8d32083d4d300a3e0d2e4209ed2d4b27bd2d200f6d2c42d7fd2b1f273d281ea23d2818fffd25fdb2ad22df939d227a095d21b65e2d1e84d7ad1e29601d1d95c54d1cce4d6d1bac628d18613e3d17bdfe5d1793065d16ca0bed12654edd10ff778d0fd2396d0d31777d06fa9abd062548ed01d5aded008a737d000bef7cfed907acfd785f5cf9d6ffdcf73c5f6cf6ae6fbcee27a34cea694c5ce846d20ce6c81c8ce4aed5fce4ad0ef
  | 7, 34 => 0xdabcacbbdaa2cf72da803c01da6a175ada61dd2cda541bdeda53f26ada4f6143d9fcea24d9fa4268d9e1c09ed9c6cb2fd9c3afa4d971458ed95402cdd94804e8d93d87e6d92452c5d91eb794d8efac19d8ed43cdd8b7b395d85c64d4d853c8cdd8513566d83b4909d825c4b2d80f767ed80e38fad808765ed7f5b952d7e15ad0d7c12904d7ad4458d7806269d7660953d75c83dbd734ab98d71e836ad719f753d71460e3d6e2b88bd6c540fad697a97cd687bc3ad6827ea1d6825c7dd66ef9a4d6659f56d6135f59d5fe0fffd5fd10dbd5cf0959d5a576d8d59398d9d57f7a4cd558a97bd54c6ad4d5443201d5340983d533aff5d52c7513d5220327d4f171c4
  | 7, 35 => 0xe02e78d6e01d51f1dffb16f0dfdf702fdfb96348dfacfe39dfa83d6ddf90cb3bdf739b43df5e7ba2df4de9fedf382235df273f89df130c3cdf0bc77bdee4c313de8a8201de7f0b8bde7d5890de5587e5de498400de49630fde41b497de3480bcde3125a0de1ab4d7de165839de123f38ddff65f2ddf7daf6ddd97f6fddc760c1ddab454add8d14badd2ed9c1dd29ad5edd12e907dd076004dcf65b6edca985b1dc8e32f7dc885626dc53f17ddc530cc6dc476204dc46d9ccdc15be7adc0788b6dbebde8cdbc31d8bdbba7fffdba90328dba4c9b0db94eee6db7d7cb4db73d64edb56675edb4ac3addb0d61cedb02e79fdaef14cddae3d806dad3c4a1dacbece6
  | 7, 36 => 0xe6b6f618e67be0c3e626c786e5fe5522e5fd94e7e5f37bbee5ad3492e59a4bdce563d517e562a744e54f234de5419b8be4c7cb89e4c24696e4c12274e4ae5858e48f5f95e4844c2be458c67ce44e104ce42f31a7e4247936e41a242ee40d1f0ae3ef8843e3d77857e3b93d05e398d376e38d9811e37cbfd9e3764d97e3412cc1e3247725e3106e12e2f59de5e2e75c7ce2dcb27ae2d1c9bae2ba2073e2a82170e2a3a791e283c095e27552aee25821fce244b55ee23a18e3e221226ae1f74cd8e1d8c22ce198f737e179326ce1587066e1560784e1431b74e1340614e12ddecce11f530ee0ea8b2ce0e4ad7be0d36f7fe057fc0ce04d6edde04c5b18e043c6e3
  | 7, 37 => 0xec99ef6dec7800eaec4ffe10ec309f4aec20b13cec1d97a3ebfeca63ebbdf7fbeb9e1840eb9304d6eb84c763eb406b8feb222eefeae6ea5dead8cca8ea5d0618ea2a6b8dea181b8be9f1eafae9eb6b25e9e08265e9a59219e99bcc88e996270de9851c0be9840b59e94e2dbee94bd022e940a7a9e93d90ece935373ae9060583e8ec555fe8e77ad7e8e13f4fe8cf8ba4e8cea76ae8adb9a5e8a202a5e89acd90e881f5cbe8384e7ee80b65fce7e8d16be7deeac6e7d853b3e7d106dae7c7a543e7c060b3e7bc1e00e7b3be3ee75621b1e731742de72c0a9ce72b167be7253829e71abdcee71705cde6e489dbe6d3c175e6cd35a2e6c7ab20e6c57e21e6c40734
  | 7, 38 => 0xf1ce1097f1b3849bf195bf85f17c7acbf1784439f153a027f136cbbdf1358fcdf13014b7f12222e6f1167821f100029ef0f73096f0e4d49bf0d13919f0c67649f0be3d76f0a4ef4bf05897d3f0546a64f047ce9cefa9e66defa703a7ef95be8def8f9175ef827095ef5ebb5def2c4c96eee8ad45eedfda63eedc5c93eec28e3deea663e9ee9a1a7eee9542c7ee937605ee91d2c2ee894606ee37f083ee33f0d4ee1f35f5ee12c54dee0b492fee091011edf34286ede6024cede5b731edde780deddbee4dedc35d48ed81607ded7b3b92ed75d9f5ed35b18eed34212bed27dc13ed26731fed105b43ed07d4aded0525e3ecfead04ecf6989eecdb2a90ecaefd5d
  | 7, 39 => 0xf8bf77a1f87c439df85099ddf82e5cddf82530ccf81aa65df7d0392cf788e2e1f7813a1af7717167f76b866af768559bf75b3d8ef7568747f739e369f708134df6f4507cf6da13f8f6c233d0f6b5bc52f69beb92f68e4a3df68bde85f66b780df6071419f5ed84a4f5e05daef5dbf51af517e2e5f50dc04cf4ebb9aef4b893baf4b303e2f4aedb14f4a6bcb5f4a423e9f4a1f9dcf49f418ef48e01d5f48492a0f47dafc5f4782ca3f469dc77f4168d58f3e6b4a2f3de52e6f3c44277f3a8a818f3a77070f3a1f4fef396896af37209e4f36d449cf367d1f7f345f7aaf32a4c71f30d830ef2fcb59ff2d7cacef2ccc65bf285ca1cf280ddebf21bf636f1dc0baf
  | 7, 40 => 0xff1875cdfef3cdb8fef2921bfedd3cb7fe7e7e7afe770e46fe69f639fe24198cfe1fe484fe178c23fdeaed64fde87715fdb3f8dffdb3356ffd9d02e8fd676c26fd3ce5b2fd242085fd23078afd1304b1fce8103dfca86e1afc7614e9fc71364efc1e6b2bfc054af5fbe1b6edfbce720afbcc8b3cfbc7ad2efbc1bc8dfbb66340fba0428cfb9c1d90fb88fb78fb62f4eefb3e6e67fb2f82bafb1b61d4fb16ad49fb0a0772fafd96fafad792e2fad3ffe0fad2fb22fab0dfb1fa76e4f5fa33b007fa25ad8bfa24d06bfa0187f4f9ffdd1ff9f779d9f9b38880f989d721f983ac7ef964d1c6f9554771f9552142f94f0daef9208f7cf91c22e6f8ffd0fff8c23d46
  | 7, 41 => 0xffc58e99ffc557bdffb3f673ff86098aff73a40eff46578cff3d1588
  | 8, 0 => 0x13ec0a33133606d9131d3b5412fd05a512d88d1712c7ac7e12b53745126f593f126ac74e11c9fc5911afac1a116093e11106cdc710eee49c10dfc44d10bcd6ce108a8de8106602d20fff73020feca8e60f970d4b0f52f7e70eb2ba8a0e62c7b30de1f81f0db3a33c0d4c5b2b0d359d660d2e3d660cc838990c3afa680c28dbba0c11c00d0c0c577e0c041eab0b8daa5b0b8bbf6b0b15b6280aeb16150ae68dfb0a4a180909c8d28f09508fc6093db6800907828d08cb2a3507e6419707a389060790ca2a07852a5a07540f0806d33f7406940e5505c078cc05a02dba0544cdf604be9b5d03e572760346c6ec020fff7e01c0cf2f0132a60a009cec3f002f4827
  | 8, 1 => 0x23fc0e442358f6eb22f2b390226d9e5f2238b79e220a9a9b2205790021f40ce021da3c2021b4474221a9023c2136416c212bd532204508b51feab86f1fbe639e1f505e561dbf2e791d43fbd41d0c61251c91f0b51c8d2d2f1b96e8611b54b30e1b36540e1b2750f31ae554351ad3e37a1a52295d1a51558f1a4426601a3039c419edd2a919e4b47719b15e6819959b0d196926bf194eea6e194d07b41917953718ed5c0818b98c20189246be186b8f5c180f157b1803566017c028151773f9151742223f16fc488916c885cc169f5cd9167ebc1d167506e1159b56a61568bc1b14f312d414c25be7147ef837147be17a147387c814445611141f8fdd140ddc32
  | 8, 2 => 0x3a4a87f939ab2b1a3889bf72387f886f386dc6753860df7e385db809380b1a5e37fc88ca37a1d1e4375d2beb36aa157736209e1535e8537e35db239335a83339352ef43834d1c21a34bca48e33e83ed833ac494933833edf3354954533513a6032db8bcc32c96d1e3265f79931c49cd9315f0dca3123d1e430a6803d3092a0e2307f0a6530797d6f303ac8282ff1212a2f21b87a2f1583e82ee5f83b2d6782ad2cf45da32ceb381e2c9d909e2c33b3742b7a0cc62b384c952a9cb8fe2a5066c52a339e292990644b2955dcb1292c0d9728f2496d28f185fd28a5bcb42861581827a4a97827928aca26c74c062639e611257200952563fe1924f1d90e24ba3ed6
  | 8, 3 => 0x4b550f714b0d46544a93910d4a258bc54a0c99e049e5240849d837ae49c137dd4937a4af48a30f48479295b9477294e6470ecdb246e757da46d9577146cd9c5045c57163458b6160455fb1d04541e848452bb7f644aae8624488eff644333198440fed9243fdcee443ee7c4343cfd02243cc419643cb072843a4ce57438a0115434d744142de074341a234a6417604ab412582f0411da5b74102d7c7409e34a4400015073fd89f2f3fd242ec3fc0243e3f643da43f521ef63f1911403e0800243da3a9703da141243d9cd9ed3d41059b3ce7d84a3cc117773ca49d893c79d3023c5cd0913c05e1c63b9517d93b8c25f93b6b92a33aa5adab3a9cdd1a3a97ffb8
  | 8, 4 => 0x5c6c86d75bf8a09c5bc1505f5b8a9b545b5cf9ab5ab5abb15a4482815a24f22f59bf3e1359428c4e592b668a58bcfd2358652e3d57c4634856cff38d56cdce4e567057c4564fc878563a36375619d07f55e7a0d6557a73a05514da2a54bb11625400b90d53fc1e2653e9ff7853e3298153d9ee5053d9433553ad13b6533d435d5325690852c6dafb52b235145123e0195111b38450d632f750c9f45050c1bb7d50a840dd509f8ca3506e3a1a505960925036a9804fed6a864fd352fa4f85907a4f4e6d214f1c75a54f01e97c4ef5be6c4ed13bb34def43ed4dcff4e94d476b1d4d2e4be94cfebf194ca3de694c8d80f44c50a0f34be20cd84bba97004b8b4c2a
  | 8, 5 => 0x70821968706ffaba705b213270519bba70227bd6700149d46fef2b266f36b6b86f321f156f1f7e7a6ee55b736ea16f056d97aec66d42739e6d16df326ce0bd3b6cd46e566cb455396bf2d3266bee9c076be3cd786b3d020a6af4746f6a866f276a75398c6a314b076a20792e69da45856999900369904ec96986998d690b818468f8c50e6874221a685bd80f67a3692b679e3ab8679b211f6640f86d655e0be1655be55d6502a58764ede01564d6e24c64bb1a68644d152063ff7f4763e020e463ce023662a89ff761318505611f665760f5b64260965ffb604bbc7e603fd01260364b426001d5a75ebd6c475e4f53365e4e7aea5e471a635dfdbd4f5db7a25f
  | 8, 6 => 0x84135e958402ce3784013fe783b31a7d838f9fac836a9b7e8319913682fc96368260f229824f20f681a2fbbd816c4ed8814773118129707a8128f3f38124f5e780d29a3980067e947f2d59fd7f1e4fa97ed5e67c7e2a903d7db0481d7d57e2b57c40e7c27c1b05047bdc910e7b4367897ac3e1087ac297f57ab727867a98c0657a7938dc7a5bb7ea7a5ac6337a076bf279fc07f67985c09778e4f5a278d7caf178ba6f2e76e1ad9c76cf8eee7673e45e7663a7c676518918764401fc75b7bbb07584e273749a204b745985b3742c1b037414985b740279ad73f742fa73ce235973793d2472f58c2c724ff73c71e9018971cfa26f71801e44712a2db970e422b0
  | 8, 7 => 0x97b3be8397a2ad88979476b8977c745d967edfc8964fc4fc960bbbd995f9626495cb9afe95b97c5095a70165959b5dd2958aec45956af0e49542aab194ea2150948431fc9452b81d93b35b3e93080b4c92e1305c92a93537928a05769244de839242763791ffdd0791505196903af60b8f9730f68f95124e8f0252678ef8c9ee8ed4acb68ea1b5b78e5c135a8e3118c78dbf9f568d4f66ca8d29a2818ca877188c5ba5cf8c53b6888c27a7848b9a7c8c8b659dc48ac1d3288969c355895dd9a18911bc2488f2ca4188c8f86088c3fb8588ac191588a3b6dc87a846248726336286bb2776867440dc861a5c8185db428985cf5b4385a3bc0f85823cea857f3777
  | 8, 8 => 0xa8dc75baa7787976a7697e48a70cc526a6ea9da8a6cb0c5fa6bea662a65d0717a648124ca643b4c5a61c3eeda5ef21d7a5dd0329a5c5513da57263d1a558841ea553fccda54e664ba549f6c7a52b97c7a4c9dd97a4c92733a451de4ea3dc3944a3d3d878a3bebdf8a30cf008a304b735a203df1fa185d949a156df12a12b7e51a0bdc985a08ce91fa07a6a93a05927dda039bc45a022680c9f9b20929f36c9de9ee8568d9df24a1a9de491ff9dd97e959d717a869d3b975e9cf9c3bc9c6b500d9c31e4e49c26fc249bed4a379bca85189ba44aeb9b4c7f429b2df4969b237b579a8d182a9a7af97c99f9d8c3999e3acc99661cd898fd6fd798a7fe439839f57d
  | 8, 9 => 0xbd541193bc41653bbb553d6fbab4727aba7a062eba53eca2ba427f45ba2b822db9fc0058b9c192a0b981579cb940c30cb93140c9b9046fc8b8db3bf4b800f691b7794bf6b750509fb70d940eb6e02c80b6b375dab5611d4db536f93db51da5ecb41a71fab3ef6d88b3c7f7b0b399a266b35ff266b275c1e6b1f1f8aeb19f34c8b1838f47b0bd8805b0b06ff8b0316723aff87daeafe37ca7af7aafbbaf359018af1d0a4eaeeee7d9ae6ff2a8ae5dd3faae08364cadf473f8ad70b361ad1f9a1cad1974e1aba98afbab8e1314ab858806ab7128a0ab2b8525ab08b705aaea7c7eaa70fe3daa6baa8baa1ba8b3a99d0106a91c00b9a906a98fa8fc3611a8f48ae1
  | 8, 10 => 0xd0c3bd27d0bc3a17cff609b7cf7791e2cf54f589ceb7c1d8ce904c00cdef810bcdc8ba32cd9702facd52d7cdcccd458fcb884e68cb78c448cb694c08cb5da1a9cad7f953cab0ad57ca965058ca94fea2ca93785dca86cefdca5896e9ca3cd449c9ad816cc972257ac88323f1c87c4895c7fd48dcc7abb727c77d5d96c76b3ee8c753aa54c74aa3c2c6dc9e7ac6457565c638f60bc5af49adc58557c3c5825014c5742e9cc52d073fc492f2f4c3827a75c33bcbb0c3101f35c2157f87c1ad5ec7c18ac36bc169a7a0c0edcc81c09467eac08ae272c088584ac026c9e4c02126d4c016ba9bbfeb7902bfb0bb14bfa320febf75efa6bf74c458be769f18bdb79b24
  | 8, 11 => 0xe3cc9162e3a3bb46e3412cc1e337d007e2a22ed1e286305de2182b15e1f09bdde1edd638e1c02f6ee0e498f6e0b0bd65e042b81de03fa7b4df0b1436de2570bcddce86eeddb2f137ddae2572dd44ebefdcf66048dc9be9a1dc06615adbe0235adb7c6105db747efcdb4ac3addb0d61cedae1e332dab6ff36da5e734eda067d68d9e2caf7d992242bd963f390d916e5cfd80e38fad7cf11d9d7c3a15ed7a6873cd71460e3d6fa1347d6a4388cd676da41d6494dafd6363344d58f793dd4b4a79ed45050ead428db12d4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d2c7c583d2b37aa2d277431ed271ba71d23eabb7d118e234d111535ad0e21cd5
  | 8, 12 => 0xf57b24d7f4ed8e48f4da989ff4c886ecf4b6683ef4643038f452118af3caa704f36e4cfcf29f8f19f29bf981f26d989ff24622c7f2084b3af1de1c4af1dccc71f198da04f179c596f0715766f071128bf0457ffeefb5a3deef2e9b0feee8ad45eee28738eeb98278ee9b0dd6ed6973f8ed070007ece124ddeccf062fecc677f9ec9f0221ec663512ec58a0dbec4ae460ec271b1aec01c0ebebed4b1aebe13684eb7d2b56eb6b0ca8eb5bd121eb5881baeb0c2808eace13c6eac36ef1eaa4dc92ea36d74ae9f6ba3be9e3dfc4e9877a69e95ac8b5e9430aa7e8f3ed30e8a9e5dbe892c0b4e6c3db03e5685c65e5563db7e4ee680be4e004dee45de151e4386609
  | 8, 13 => 0xff89d50dff33d146ff257e59ff123350fee73185feceb7ccfe87aae0fe5a0e72fe3ef46efe09dc14fdf7bd66fddc089cfd1304b1fcc46471fc4e4806fc453af5fbadfa39fba0a51cfb8cf931fb25dc2ffab21684f9d0f0ddf8437cc5f8037aa5f7fa7a3ef7e5a0b6f7af6be0f7a272fef78cfa2ef779aaaaf6b00b97f6a010b9f63e7977f5b49804
  | 9, 0 => 0xfe971ab2f92dd199f61649e1eab44034e5f2c308d43a869fc708d5a6c68acfd0c0a94172c02871deb40748eeb158ad0fa42346309437159c8ff96af68f8b65ae8302b3d677cbd18269904ec95c62227244efaef63d084ce73ba4536017a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xeca000b2028080000816300c13988aa8840a00c64d8204064018a9b0408828020000000008401826c10209200b518435481401ec8800b082802dc20441049007aa629a840a008000035081203eca286a1028020000016320818000000040080764c0058c1401000000001c20000354c0008c10000000002080304d8204064016c308408248020035016204c05b26c10203200800c10100e304eca180b21a80800254c0008c1000000000000300000000000026e28aa2102803d940016405005b840a8860a008001a510c1304
  | 1 => 0xeca080b20a80200414c0410c130a6c10203200b5184454814010018002024609d9300163050100060028031823501a51081401000006410040c0036014048c13b22002c20a02364d820412401000006402440c0000000000015b84082c60a008000000000003000aa6000460802068d4205004000000042880714c135081401000000000000e000011430481e2a0d1a840a00e54d820504401829b040a088020030544404c10002c82c609823708100806401000000000c20000304c0010c11b0ca102032008181a35081401
  | 2 => 0x6400440c003040e048c1000c218207182000d5305043042c9a80b1028020030414038c10006082c02182614d820412401e6a026a102803d931016315005826c10220a0080184454c1304001826000c609d9410164150100000190601037550d35081401a20346a1028020000816304c11826a28840a00b7081008124010f1b0408248031d304d4205006326c10209200c70c1350814016c30840804803d831481311005aa6c10220a008009530504304a28346a102802dc20406049004006080c071820000000000000
  | 3 => 0xa29a8a2102803d943016435007aa829a840a009041a3508140100288a02186020030016010c10826c1020320080194304063040020a60a08609153514420500582a29a840a0080145510c1304c29b040804802000000002840000c218209182354d451081401000000018220000254c0410c10000000042080000413000430460a2a6a1028020026416304c12326c10201200800c13001230400180a21826080036081410c04826a28840a00f64c4058c540400180a22026080040500300c11b26c10201200800c001812304
  | 4 => 0x1c20600404d4204c04008680403182000d82041230100102070246020051544204c0400609a840980800d94500230400000600084080000000008418008c98209182000003040e204000000018020c00068d4204c04000100c091820001a204123010022aa21826080036081018c04006c92a82182001845250c3040000000000008002640e048c0400000004008300000404c0204000004a804408006250c008c10000020807100800d8204413010012a80a086080016414038c04000018009102000c50080e304
  | 5 => 0x40a084020000000000004000021a60902000140180e3040000c070246080010440048c040020804031808000030041204000006098040800001003008100040804031808010d430023040018a620046080046414038c04006a2884098080000014c0204000006000c4080030544204c04000028a60902001942040630100000829804080043016434c0400000000108380000058c1204001020301c6020000016204804006280403182000410080e30100082a2102602000000032041800a4a0286182000810080e301
  | 6 => 0x232208806020041504008c10000000801102000005010c201001026080c6020063501038c04000000403102001843041230100232408046020043016434c1000000000708300000454c120400182030246080026514038c04000000060883801814350c301003086a9026020000144304810000000040881801853508130100034a4a1860800000c0008810000d12a2018080000154022040020a40a086020025406038c04000000009081800813040e301001aa6a0826080036081008c040000004071020001935012301
  | 7 => 0x12a0101c6020036441048c04000000009083000c13001230100308608046020051544304c04008a1a84098080184304c0301001820101c6020020416304c04006aa88409808010140006304003288081c60800000d50088100000082021020000001802204001b02080460800354d4204c04000000001081800d905012304001322001c60200464d4204c040060a2a40980800810500e30100000070244080010440048c100080a00071820011930406301002000b20260200264c0048c040000004091020011535081301
  | 8 => 0x18a010246080026454038c04000100c071808001a2040e30100102a0a186020065041038c1000868040918200181310023010030a408046020065081038c04006c82c409808019443402304003286080c6020000114304810000d288409808010530504301001326a00c6080061081038c040000028071020014d531013040000c070246020030402018c04000000000004000000180e204001826000c602000000001841c004c82807180800000000a106000000002420e004350c104c04008c82807182000814350c301
  | 9 => 0x232628046080063501400c04006c8822018080081510c1301000000b08040800610c1008c10006082c4098080184304c03040030840804602000001630081000c0a0a01180800d94000e304003188a9026020036145204c04000000000004800811040e3010022aa21026020056081434c04004080c091808001803812304001b00100c6080010402048c040060a8a409808011545081301001328a0046080020402048c04000302c4098080059058c13010020a8201c6020040016404c100062902621808009905012301
  | 10 => 0x2b04098a6020026416304c040082a08071820000000101103001328200460800404c5400c1000a29a84098080099100123010028aa22026020030402038c10000100c0718200141204c4301001322a01c60800000c0410810008ca8a409808010d35081301000344aa086080061115204c04006c82c20982000c4058c5301002326082460200314d4204c04000d2886098080119050063040022aa2182602000000010040000c0a1a0118200119304c0304001b28000c6080036414018c040020902031808008130412301
  | 11 => 0x30a609806020036002048c10000100c091808018943006304000322a0246020031016314c10000021a601020010d0180e30400004070246020061081048c04006c902031808010d43006304002880b10260200604c5310c10000002c8690200000058c1201001328000c60200000d5410804000018202102000d92040e3010000080a0840200614c1018c10006080409180800994000e301002080b20a6020010016104c040060804031820010d510c13040021a8600c6020016416204c04006c882071820010535081301
  | 12 => 0x182010246080065481410c04000002c82100801845050d304002028001c6020063101048c1000a0a808698080002038123040012a2081c602000000021041c000018a609020011920406301001320a00c6020063101400c10008a902209808010405905304002324081c602000005403880400c222a60980800400584130400082868806080020441048c04002082c40980800d951481301001320b21a6020000141320818006002c609808000040500204001b20b2026080010406038c04004c82c209820018131402301
  | 13 => 0x1b22a0046080031406048c10002081c091808000000006103000006080c4080000115320818008680c091820018520406301000b26a024608003140e048c10008681c09182000d9100123040030a4081c60200314c4048c04006c902091808000035006201001aa0b1026020026514018c0400c0a1a0118080195204c430100232609806020030016304c10006080c07180800000000a107001b2208246080063505410c10000002c8610080000540c120700102a29826020040500018c0400c2182071808018141504301
  | 14 => 0x2326a9026020041504008c0400002080110080119314c4304002326080c6080046414018c0400001908010300000058c52040030a8680c6080020515304c04008c9020918080000454c020400000a22184020006895400c0400c6a020718200081450c13010022a0b1026020061501018c04006c88220182001814350c3040031a8281c6080036414018c10000020264103000411000e301001aa408826020010406048c04008c88207180801854350c3040018a620246080000040038810006ca0801182000d945006304
  | 15 => 0x2002440800000c53008100000202021020018530406301000008a8804080000014018810006c8a809182000000000a1030000060a084080061501400c0400c098a0118200185304c0304002326a0046080000145300810006c8820718080059350023040021a8600460200604c4048c0400c290209180801450588130100318808046080026416314c04004c98003180801592050c301000008a00440200204c1104c04006080c09180800411000e304000000001c20e003040e048c04006c08209182000994100e304
  | 16 => 0x4081c402000010d430810000020280100800000501220400000409884020000105304804000010220900800004150420400000208804080000081048804000020801102000000000e104000004a9804020000002038804000028840900800002544020100000002002080000105410804000018a07102000005050c201000002a01c4080000000300410000002c20900801943140230400232628246080043402038c1000629880118080181314c430100000608244080063501400c10008c88209180800d920402301
  | 17 => 0x8281c4020000006048810000012a8010080000454c5204000000301c402000010d03880400000280910080000404122010000062024408000010d008810000022a6210200000304062010000086a1840200001010388100000004091008000000806201000006aa0040800000c501881000001a8091008000035081201000002aa004020000101410810000020003100800004500620400000628044080000081304804000001c091008000035441201000006aa004020000105018804000018a621020000005901201
  | 18 => 0x21820200000d4008804000008201102000002550420400000629884020000105038810000021803100800004050c2040000060804408000010c018810000002c869008000045441204000008a01c40800000c5038804000022a601008000015002201000006aa0840800000d40088100000182091008000043406201000004a81c402000014430480400000820110080000454c1201000006081c40200000c1300804000021801100800004040620400000809824080000114038804000000c091008000035481201
  | 19 => 0x6282440200001010088040000000820808000030006201000006a024408000010d0388100000082031020000015500204000000a00c40200000810088040000200031020000015002204000004080c40200000c5048810000020a01102000005050d201000006a8804080000141430810000021a09102000001040e20400000a4a184080000000100410000010280900800004140620400000a098840200000d5100804000010286100800004000e204000008698a40800000c50188040000228011020000010440201
  | 20 => 0x86824402000010403881000001026290080000000c1104000008a98840200000000104100000182821008000035041201000002a0244020000145404804000028262102000005050420400000a098a408000010d1048040000102869008000041412201000002080c40200000c4008804000020a609020000031441204000000a01c402000001641480400001a80310200000058412040000020024402000010d104810000008007100800001040e20100000808244080000041048810000021a031020000045481201
  | 21 => 0x80a18402000010c0088100000188091008000050504201000002a9804080000041048804000022a20900800005350520400000a0a0a40200001454308040000000010820000000041104000002a0244080000081414804000028a6090080000434c1201000006002440200000c1104804000022840900800005150c204000008a00c40200000c40088100000202031008000041412204000000b20a40800000d510481000002020710080000154c0201000008001c40200000c1008804000028a409008000053501204
  | 22 => 0x8a0824020000115314804000018a60900800004144120100000a62024080000101304804000020a629020000043505204000000b18a4020000141434810000028a86902000003150020400000002022080000144434810000018a20900800004344020400000808824020000101314810000021a80902000003504120400000a6a02402000010c104804000021a011008000030441204000000b2024080000105008804000022860900800004544020100000a021a4080000101008810000018a0110080000504c5201
  | 23 => 0x4144040000000820820000000100101000000018020200000001004040000000608808000000012101000000018820800000004344040000000628808000000002101000000018a208000000010440400000004088080000000061010000000218208000000041441000000008088080000000c4101000000002420800000000384040000000868820000000006104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1007010150500b0501304811010100100d03c0e0340d0300b028090100801c060140400c0200400
  | 5, 1 => 0x5c0c0b4040b0040102b0a8040a42809c260942408c22068210801f0781d0701b068190600105c16
  | 5, 2 => 0x3441034400881a100300fc3e0f43c0ec0d0103a0e4380dc360d4190d033004040c831010300bc2e
  | 5, 3 => 0x4400341a1404013c4e0104d0bc420344c050331004b1284901048060471182a03c451104308c42
  | 5, 4 => 0x1785d1005c0100416c5a0505916057074030100f0f00408c56154310685401053088041484b14419
  | 5, 5 => 0x9c35198240184d084041002f0286508c040102312c640dc04034631880b184600101f0045f03c14
  | 5, 6 => 0x1c4670c4040cc4d1c06f0106e1b46c034041ac231a81a050200742e0303b1a40408c680605f19c14
  | 5, 7 => 0x3c470344617c040104f0a8051d8391087513004148100507403c0d0501a1cc56018040e07206804
  | 5, 8 => 0x7f0505b0147e00c600103a0640d0107d1f03c08c0f134140484c030601ec7a12c791e0191dc01
  | 6, 0 => 0x26899260972589522c9424c92244900108f0108e2348c2048b2188a2248821c862148420c8220480
  | 6, 1 => 0x170b32c8b12c0af2b8ad100402b0ab100aa2a4a829ca6294a428ca2284a027c04278882749c26c05
  | 6, 2 => 0x314c430c1a010c23044008cc02fca22f8bd204bc2ec232385e2e8042e4b42e0b72c45d2d8b52d00f
  | 6, 3 => 0x27cd434c9c100ba348d13400527c14238810101417c4008ccf2589c228ce334cc32cca324c831cc6
  | 6, 4 => 0x334de1001a338402640d2c4b1204ad010dd014c5100dc354db270da2acd914cd835cd63309c35466
  | 6, 5 => 0x39ca2010930c0402640a398e5334e4100041007830404048b322caf2cc8b27ce33880f204e1380df
  | 6, 6 => 0x238c21000f100f4334f32a4f23c4f02649f3bc2a2dc8b3b8043a80d3b4ec180eb17cea374233a4e8
  | 6, 7 => 0x354c110101010cd371003d8e23fcfe3f4043f0863ecfa3e4a23e0f72b88b3d8d63d40f270cd25c40
  | 6, 8 => 0x42c8e248920ac9e3042a3150a42499418403288b42107418f23040410105100b10a9040350327102
  | 6, 9 => 0x45cd9048400511610004455140106f2d04044c871008e25912444540688b4401a43c2a4390d43023
  | 6, 10 => 0x4880440c9b2392117c8e335203811f478a23f11d2a51c0cc8b46c924691942cd133518288990686a
  | 6, 11 => 0x30925100c53548b4901427c40010922044048cd5100c208c0d010b138040198ce2c4853f4ca33414
  | 6, 12 => 0x49314c00f2cc8a22c5f1000f4bd2e3092d4b00f010044ac0449c404a929334b14a127454042bd26
  | 6, 13 => 0x4e8404f53c3813b4e8af4e5384dd3631040278d5101354d0cc1c46f0c0c5259330cc2a0c13224840
  | 6, 14 => 0x3f4b708d45328db314405106a049432a0043fc14320995080410096504b701096481404fce11a13e
  | 6, 15 => 0x2100f5348a01040224cd2b8de100b11008e0114c3446d52c405288b010c2525262394851cae01146
  | 6, 16 => 0x248995009c3295755556050405540a1009c068d53848b55153548c15455053c0508d4e3446f2a488
  | 6, 17 => 0x57caf2988e5788e574f2010f05715b570402f8924bc040a8140295b3b55a564320c958010c61000d
  | 6, 18 => 0x56404258403e083308d5598a20100d59472590cd22c5358cb830425588a222cd21c5610100456560
  | 6, 19 => 0x5acd53c8783c02a2716a210770349a314403b8932f8883e4a95a48839c403f040100863ed6859c04
  | 6, 20 => 0x54099560c53b8e15c8b13a1625c404288400a9702496f1013c27c9c258995b8a2310401016d08d6c
  | 6, 21 => 0x3c1a101792f8d55e0992c528270b8010332ec970a80436d775d8b1580a65d57401559418af5ccc1
  | 6, 22 => 0x40d54600cd198ca5fd7e5b54a271044cc042057d21c905f17b2f81a3088b3548e328402582d5e804
  | 6, 23 => 0x2a414540b10a985610041000540d832582b2a58222d04010c229c8b3f4f26049a2c433491663f404
  | 6, 24 => 0x18e41804634141018c62cfd62974100663f4e63298924d882c577264cd5d878419870c18610081
  | 6, 25 => 0x25ca0258c8648c52648e52991270ee268a23555b5f49c500a62642333c23239554f08e6418f22139
  | 6, 26 => 0x10a2664402d4a2660042f89f660960a99708c2b248c56589722cac2899503d603a8400519459d93
  | 6, 27 => 0x2e0fd0519e674144e08131c1a204402709c3119c3c4e1050923fc40210c866c400689c228402c59a
  | 6, 28 => 0x22cdb1d1a66948e050a1101a4579a3688fd6850336da0244930a99f27c97270dd244d11a08c2653a
  | 6, 29 => 0x517e05040319ae6b4042d8046b1223d9ab010a26a8ee6a4b0289a83340f100f2384140106f259a7
  | 6, 30 => 0x6cdb21004032d273a840249403a1b16c0fd4213c380b1069393540408c81344992f9af3f40541108
  | 6, 31 => 0xa91c4e84008c406e004100ed3f425539b72ad16309b60144008cb10c08b445b5100892a9b401014
  | 6, 32 => 0x704d5700e54bcd52c4a9304a90ccea198040a90d6fdbe6f500011bc2889e5a0306ec9b6e931011b9
  | 6, 33 => 0x10185350942bc407192e30804715c44b48e051316c9c37089906915100c2494ee288872656d3b48e
  | 6, 34 => 0x5dc40735cc1000434423570984549724c961000f72c9c660403d08472804271c9721061748e71d0e
  | 6, 35 => 0x358d26dd575040011d33448e749d1308c2555bb741cf33c0446c9c381ce01440355324dccd26404
  | 6, 36 => 0x1015976d26101da2c5033f4cd094fd319bf248400dc0d2bc40010fd265d92655b2c5d875dd624521
  | 6, 37 => 0x78497331e04f1504e53277c9f3b4d51002a1bcbe21131334993b4a243dde2b8c83748e70d2d775dc
  | 6, 38 => 0x25c40248963f4af24c41010e072140010d524d93271042893c10139251030289e17d031bc0410140
  | 6, 39 => 0x34e7100c1528b70c0c225c8a100af3540d37404308d83a99731005100447896d57d31289a10680d
  | 6, 40 => 0x60554050400142b79d4e2bd3c22d09799e556505790b60c0f63317c39c0f78c8e2c4402dc4042494
  | 6, 41 => 0x420924bcc23080f7b484264a27b1d62589c051620acff051eb2649c7a9e90a8e3298f22bde83c004
  | 6, 42 => 0x478d563154520040c8046b8b1288a6589286a04042c6a361f07bc2b05004380be33814289ee2c4cd
  | 6, 43 => 0x4cc8e271aa3b89040df53e48d100de7d0043749c379f325c8e01488010140a959334307c990011f1
  | 6, 44 => 0x109c299fc7ed0d7e896010cd6c1077e4b10114f25c99264cd205f810023010d57dc9c3e5f60a81a
  | 6, 45 => 0x8089630a0130897345595ccce15005801c17fcb4344b67f8a9258990a80f2888e2f887329fd4f0b7
  | 6, 46 => 0x820372de0710030210040c892818ba42c041007141984314b85d80544d603ca05334ed8119880ca9
  | 6, 47 => 0xb73f4ca0360933804
  | 7, 0 => 0x8721b0c040869fa0161986030854050140485e168561484c3084a118400583e0e8349f0160c82e0a
  | 7, 1 => 0x840408a62889d0333a26304cd8962488ccd0162222c05884052bc050c00f8821f5ba1e8742b0acfd
  | 7, 2 => 0x84e350c22c2a42b8d040014058ce328c630894d53050d8be2e014308b6218b22b01616354e78a8e7
  | 7, 3 => 0x1021d1008b8ee3a0c239014408b238010a90ae0e3861b8dc30100e18da330ac0540c05014be01405
  | 7, 4 => 0x90c408da420c2419010325805384400ae3f8b0968fa2c8fa1e0c040418cd384d93f42329a3d3b63c
  | 7, 5 => 0x162c6c24b3361b3f4408260d928cd2f8c1926480100591e2c0ae4630506386453b6259100501440
  | 7, 6 => 0xae2c8b2501003088a4f22c05068963361292e110ac305703093a3b0144089a4d92a4c928409288b
  | 7, 7 => 0x100d98b657958058d005954d99500410253708b72163392908904cd014c5906520c225895069460a
  | 7, 8 => 0x8c65d4225e8ccc5976210ae5c1be5b39e12386110140496a318c40540e598c22e39e58654a987646
  | 7, 9 => 0x8bcd110004016150102b8e84022e630ae6287cfd9844022e36872600ae5f8da18100d12a5033b630
  | 7, 10 => 0x79c0525804990ed3523d0ac059a63e8c08580d840c21f304059a267418e199a3e848059963110264
  | 7, 11 => 0x9ce0a9ca71014408ec050c24d9c23b06a119965b87c059be5a3866e9b4bf2fa6c354402a4d59ae6a
  | 7, 12 => 0x22cd996c3039ce795cce0100d9d6262dd719024f93e74878047e95c014a993220974fd2a42b08e38
  | 7, 13 => 0x9f005386733644010218824e19a0a6924409ee7a9e6782984025a772f8969da3b0ae52316752040f
  | 7, 14 => 0x100be8c61f9ad8e8564b2fa1d9727d01405010a2100300120d03e2685a250123f8649f859e761005
  | 7, 15 => 0xae819d84096a3e014969882340e16a000510040014ed3f6468f84089a7f610042043087a7e299d4
  | 7, 16 => 0x57005a1e6d01626a1805306858363d436118c8408ba84a0cd93162287e82896249ce4f014d59ee76
  | 7, 17 => 0x1028c27e2096c8b1009f3866080dfa06a8b0688903cce1024b3f68a0ac05a249f08c04a20ce10226
  | 7, 18 => 0xae73a38cd0ad0892e418858e9f4eda204098e3033a68845d80ae25a34052bcc570840011c201108
  | 7, 19 => 0x344c1a422c8665c014810ae268ec2b8c63d92c050140522cbe100d98b97135244a3e5b878300c24b
  | 7, 20 => 0x9c8c57764a8b2928c41a8602b0c2410ac40100050ae910c184014ed92c0425a1d6ec308ce301022c
  | 7, 21 => 0x874d901430a582b894d582a8027e95a52938b005102318b03086e0b29a219a440014938c55c9fcbe
  | 7, 22 => 0x8f430a610810004252974c4cd0c210314d43f49410287014ab8b16b3840f22c049a8d98ae4a87c40
  | 7, 23 => 0xa7440a725c890059d8ce4209fa6e9a8523627c40014931025ba64301026727e250ac059da8301440
  | 7, 24 => 0x841bb100308cc8ba41bb306460149f8f65c25aa003e5e0c0409ccce9069fa780492a9c0c22110217
  | 7, 25 => 0x9c8400162c8f0e13365b0c0a6934300c0e13066b79e2da8ce792805a880493840518400c210a8646
  | 7, 26 => 0x7ee3198665334e70108596c4008e4122c30014cd1029789a169de1da966b0ac8b40cd589a5fa2ea4
  | 7, 27 => 0x849e701584419ff0c23e422508ee7f84c300162484c2b0ae199510689aa401496366a63069c8862c
  | 7, 28 => 0x84c2b08e128440597005aa6310164a8b2a8434a230508964c51021f91e17a002ba9c05a5ccd40c05
  | 7, 29 => 0x92e2594040346ab8eea1a1225aa8050c2146c040aa8d995830010af0aca62f83085e4b1002b9142b
  | 7, 30 => 0x34440364cd351049ce168d04082a8a900beab6ac22c2b0129f0ae1f9fa5f0104003e1682508a6a73
  | 7, 31 => 0x8ca2aba3baa212762111021222e823569a3f4053f63089440299b01008b878fd2f82b946ad3865c
  | 7, 32 => 0x83dbb8b0308ecd191d3183aa224eb10c0d59ce41ac2188d2414221f5728f57094102410caaf8598e
  | 7, 33 => 0xaca399b630344968c0be848409067f016760ac960125382a76101d4a8430980403f440010400c040
  | 7, 34 => 0x2f8402269c7ea729590992a4b22dbba4184010c50c23b8289fa9e150ad080acd101584102b48c2b3
  | 7, 35 => 0xaac40aceb1016200ae2c85c0440e6001684864233b4be0c2340c2b301432adeb622c96ad4305c0d5
  | 7, 36 => 0x862ba102690c2168b0e7aac2b89a32954ce3f66aa9ab90aea8298810c0be3562c4c6b81023a10273
  | 7, 37 => 0x8f89f708053155c1023c316b56128f8d8a99ad0d33a2c102250140501440386879c8968dc05a0e0a
  | 7, 38 => 0x142b844308fa743f66a9121d100300c005012bb1027e89c40011ff1024c016617fe9e998052f830
  | 7, 39 => 0x9ce6033830884050ae11af6bc418c12dcc1a70401022c1025c0acd52f8c13f440356741004025804
  | 7, 40 => 0xc27d92e168b0309f26f39ebf0680582a2c8b27a06a76848d501005a55f786ebe8eea622ebe38430
  | 7, 41 => 0x316bd88c05010a68b8059608b014cd39e4b4209f87a333656b014cd06a73b0496b00cd25a1e2f82b
  | 7, 42 => 0x3b4e70144027cce9724a8425d2a440338d19ea163369b420d422e172fc408b216100e78ce2c8b0d9
  | 7, 43 => 0x2a4400ae572deaa0ac1a012573140484c400ac4092e378da3e80e1ca1040b10d586281b0ec280e16
  | 7, 44 => 0x8fac501659015064182b1026e0c21383e77a0633354b7012640c23e3b61da02268c63e0c22697903
  | 7, 45 => 0xc1060ac2b0ae4fb1aac920e7a2c2b2a225014308ee60829038990829a8f250968f4300acd5384d5
  | 7, 46 => 0x9ec400ae269e00f3467a22c96886278724b900938e275b1d030168539cfdaee5c8ee2525a6c0126e
  | 7, 47 => 0xa5ca68da413562c39c05101068f43089660015bb982288f0303867d3f48196e9e0120e0125f10005
  | 7, 48 => 0x8c05418e185ce11022739cb790679858052a64d612c80682b0ac2b0ad03354409ae1292a3b27e3e
  | 7, 49 => 0x842b587c052a64a28a5e1021040c309b09fb083096aad92e818c6c22f6120142b0100584a0a3b5e7
  | 7, 50 => 0x84430994d141a8999a1f91a8833a30b26160342b01030250058fa3b934e7a124184eba4348b0c0a6
  | 7, 51 => 0x9a2cb40c8b8c0a92f4fd0ac040c23024c0503440b1ab58403035493b2a3e80e8485c8b8f6252dcce
  | 7, 52 => 0x9282b5c627a950391e0389c2b6560f896bea88be418af2bcce3060e90679102319a5068c4fd01648
  | 7, 53 => 0x100c18b28f0c21f0c0c11000f92cbe8b2303562f9ce4d9081a3f405216cc1008b8a8ad015bb01040
  | 7, 54 => 0x14e13f6a91022caba41314040163e899dd102513648b8b170af8a91027bb067d420309823c8d440
  | 7, 55 => 0x2580584c2bad63786273aea3b25a730c21f2fa959f005316463843003e4b9c4e10124a3f42b3f4ed
  | 7, 56 => 0x16bd08cc50c0cd011fb8942ba0c05a56c96c1080102b068409d8d55702b84a11a029f2fe128462c
  | 7, 57 => 0x8c1ff8b67689646b382b9c62f010302165d8940510212016110aca9971dd0c2cd8ecd50c00408c30
  | 7, 58 => 0x9c89f838e70c0300c0e14224b830963f4fd344042a24101404abcd50c24e99eb522c96896780c230
  | 7, 59 => 0x89c300ae60a988bb18ed6c22c87e64a024198ecf0c0e7016369042398669016ab8c2c10120e98626
  | 7, 60 => 0x8fa178f6a70168a9bccd89a55355ffaac048b0048cc2b0120e0161f25aba100c59ae46af21d9b641
  | 7, 61 => 0x8529d22e4a0c2109d82b9ccc19d63192e470c26d338b701271100402a67184ed087c05448b722c2b
  | 7, 62 => 0x8b02b84c3028ad2100051003084a721bc05876738489fb44e7102ba3162701612012aa3f6c292642
  | 7, 63 => 0x100053383201440364058d291878fd354a21025e8c42bb4ccd8640f896af0acd992ced1002b3b4d9
  | 7, 64 => 0x84a26b12b52dc40896d4014cdae9709040529a8e0c2300ae168fa1080c408c040ae493421d482805
  | 7, 65 => 0xa96b31026d102460ac400ac96306d52884082c4033405100a60143030440a1cc59065ba0ab989e18
  | 7, 66 => 0x10217a86d690a0a8c2599d8932fa3b3f631016413b68e9d10801405894be304308ec40356a1ac805
  | 7, 67 => 0x3b6a910004426a890231aaaad010d9016570ae310106f010041bcd997257922332dce18b246b1004
  | 7, 68 => 0xac308cccd0160322c9610005828a6884d93443025ad8b5cce0164892e470ac812040429805a0971
  | 7, 69 => 0x3140540c2b2a44022c058f840344400ae2c8ec2bae9842a09f8ec8b85a2cb6405b5cad01615862b5
  | 7, 70 => 0xa84309d09f5ac2b8f4408d23da4610898e130430b6a40a069434612846bb8b00582a6b1004001405
  | 7, 71 => 0x7e8042f8fd8ecce3548993adc346af8e2899f804014a6ac82b5b98e0ac30b6d04838c19168901440
  | 7, 72 => 0x3665b0aeb9a8ce70ac048c2533042b9823e016123566b0c2269de4f8f61e846be0c0050c1dd0c216
  | 7, 73 => 0x25a4ea2e4b2f8300ac3022c93b769495c0f9daa29e9030ac960c273102d6852460ac0f88c8b0ac2b
  | 7, 74 => 0x9c4969263192c0501405af66b83c4006a2c8b2354125b2fede0c030904d51024ea96b98369d83a2c
  | 7, 75 => 0x3048b941fb904fd30657a050601612b7a6b010059da6e016298f8be846133f4d98b005a8a3130630
  | 7, 76 => 0x8c26fa44d96102392c96846258400faa44092c2b8b8d10123187e4d84e0e3165487c052f8c50c260
  | 7, 77 => 0xa8a1f2bedf08c053f62c2fc40356c7918302890842239af88b9484084aa6846265c0fd0c005100cd
  | 7, 78 => 0x8cac7298238789f876730c23b0ae731025c9b0d98842b958d51023e334303642ba4e6aab01a420a8
  | 7, 79 => 0xa762c85a252581a93a6b350058a0c125262afe5f40e2882a303b6a329a162a0d9a161722c3089830
  | 7, 80 => 0xc02bb24308e6b21024a3342b838059e40528aaa2a4307600598249b5624862bd3b67d27c4001273
  | 7, 81 => 0x424400ae3139cd96ee3f1028e08e6b014938a4e193405b083092a81ad84092e4a22c2b82a3c91040
  | 7, 82 => 0xd18282ba8c058c641
  | 8, 0 => 0x160a828059f6e601440b94058525fb94059aad3b92e3852e2b84050aeb5ad2e122eb4b80050ac30
  | 8, 1 => 0x16e1102e80aeefbb804bb6ec9f6b4baee5baae0016b5ba4be0102b82ae0ba214a72e21002bad6e7
  | 8, 2 => 0xc0bebb2e1bb2e3016eeb8ef001440bbaf2ad005baa9c1026ab88400c2e9016e0bc6f0852e8baaf0
  | 8, 3 => 0xb9040016f2bc030bd6e80c20abd2f322e0fbcae4b90409f6f101405b9e0a0169cb8af3bb6f0b8005
  | 8, 4 => 0x9f6f601614012e6bcef50c26ab8ab40aee3bb2eebb2f4b900501430b8ed3bb25fbb830bbc2bbaae2
  | 8, 5 => 0xaee3b8eeeb82f60c0300c2f39aaeaba27db8c05b8405b82efba02bbc48bad6e7bc6eb852b50c005
  | 8, 6 => 0x14040ac05b8aef83ef3102e2bb25fbb25f0aee80c2e8a72e1b8a14baae2016e32f830ad005b86f5
  | 8, 7 => 0xb8af0bc6f10c2eabd430bc2e10aef20c2e8bc2b40ac3082ae2b8ef0ba02bbb25f82ae0bbee522ef0
  | 8, 8 => 0xb96f2a72ee8502b82a0a0aeb4bbc300aee4b9aecbaaecb4ef5bc48b01005bb42b016ecba040bbae3
  | 8, 9 => 0xbd2e5ba6e5014be014400aef3b96f0baeb5b82ef83ee40c0300aee0bc0be102b5b9c30ba6f3b8830
  | 8, 10 => 0xbb030ad20fba0052fae0bb405bb6eabb2ecb92b5b9ee8ad6e7852b5b8c40b9440a7214102149aae0
  | 8, 11 => 0xad6e70ac2bb4eec97ee3bc82bb829c852f0b882bbc005a72f00aef6bcaf2bc2e10167dbb4be10040
  | 8, 12 => 0xbbee72fad3852ebad6f42fab5b9ee6bb25f0c2e4baef49f6f401440852e9b8af582ae983ef0102e8
  | 8, 13 => 0xbb04097ee2b92f6bc2f60c214a72e3016f5b8af1bd2d30166a0142bbc2d39f6e00c29cbb2f1852e3
  | 8, 14 => 0xbc6e3b92e1baae8b86d3ad26ab96e2b92e8baee0ba2e4ad60f016e8bd8bebac30ad6ef100400aeb5
  | 8, 15 => 0xbce14b9aee0c20abae0fbb25fba805bb6b5016ecbd030bd6d3b8ae8b9430ba2e2b8c050c2ee9aaef
  | 8, 16 => 0xaef10142bb948bbcc05016e322c2bbc2e00aeebbd2e3bb6b59aaec016f2ad6e70c0400ac0583c30
  | 8, 17 => 0x16e6bbc30102e92fae90c040b8ab5b9c2bbaaedad69c83c05b9af4b8c8bbc040852149aaf2ad27d
  | 8, 18 => 0xbc08ba70400c0be0aef29f6e1bb25fb4c30012e0ad20f0c2e2b82f4ba6f6b8005b82ed102ecbb25f
  | 8, 19 => 0x1040bb6ecb9af5bac30bdae0a72e8bc65fbd2d3bdaed8282bb4ef3bbeb5b9840bc6f60c030b9430
  | 8, 20 => 0xbca7d9f440b9a6aba2ee016e585040bc02bb4eebbc005bc830016e3b8ee0bac050aee8ad440b8a0f
  | 8, 21 => 0xc2e0bb6e683c30bb6ec85005ba2e49f6ebbbee7ad66ab948bbd2f1bbab5852f0ba82bb8ef6ad6e7
  | 8, 22 => 0x102f2bd88b016f62faf1102e9b8af0b96e2b86e40c2f2016ed102b4b8eecb982bbcee3a70409aa7d
  | 8, 23 => 0xb82d30aef422eeebbae82f840b8eeabaa14ba2e6bd2e882ae8bcee922ef022ef501405b8a0f2fab5
  | 8, 24 => 0xbdab52faebbbc8b2f840ad6e797ef5ba614bc2f3bcee2016e60ae0a0aef5852ee0142bba88b2f830
  | 8, 25 => 0x22ee3ad2ec97c05012e40ae6a01430ba2f6b8ae00c004b86f09a88bb8030bcc400c2e2baeec97c30
  | 8, 26 => 0x16e022e0a82af5a70050ae7d0c2e9bc20f0c0be0100585005b8a14bd430ba2f10167db842ba702b
  | 8, 27 => 0xbc48b
  | 9, 0 => 0x2f8be22c8b2f8be22cbe22cbe22c8b22cbe2f8be22cbe2f88b2f8be22c8b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 2 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 5 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 6 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 7 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 8 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 9 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 98 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 98 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_672 : ∀ i, 672 ≤ i → i < 675 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 672 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 675 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496)))) (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))) (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))))))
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
private theorem z7_752 : ∀ i, 752 ≤ i → i < 763 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 752 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 763 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split z7_720 (range_split z7_736 z7_752))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 208 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 21 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 21 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (3708561964594241568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128736__k11_aux

theorem PEqualNP.Outside.V_meta_128736__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708561964594241568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708561964594241568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128736__k11_aux.upper, PEqualNP.Outside.V_meta_128736__k11_aux.lower⟩
