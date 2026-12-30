# Pole Position

Josh's local job finder. Keep this repo **private**: the code mentions his first name, age and area.

## Set up (about 7 steps)

1. **Code repo.** Make a new private GitHub repo (e.g. `pole-position`) and upload everything in this folder, including the `.streamlit` folder.
2. **Data repo.** Make a second private repo, empty apart from a README (e.g. `pole-position-data`). It holds Josh's profile and applications. It's separate because saving into the code repo would restart the app every time.
3. **GitHub token.** GitHub > Settings > Developer settings > Fine-grained tokens. Give it access to the data repo only, with *Contents: Read and write*.
4. **Gmail app password.** Signed in as Josh:
   - Turn on 2-Step Verification in his Google Account (Security).
   - Go to https://myaccount.google.com/apppasswords, name it "Pole Position" and copy the 16-character code.
   - This is not his normal password, and you can delete it on the same page at any time. Changing his Google password also cancels it.
5. **Streamlit.** Create the app from the code repo, main file `app.py`.
6. **Secrets.** Paste in `SECRETS_TO_PASTE.txt` and fill in the blanks. Never upload that file to GitHub.
7. **My profile.** Sign in, choose Josh's school year, add his phone number and check every line with him.

## If something goes wrong

- *Free map servers are all busy*: wait a minute and search again. Adding the Google key gives a second source.
- *The mailbox rejected the sign-in*: `GMAIL_APP_PASSWORD` must be the 16-character app password.
- *App password option missing in Google*: 2-Step Verification is off, or the account is managed by a school or a parent. The app still works without it: leave the Gmail lines blank and use the "Open in Gmail" button, attaching the CV by hand.

## Where the work rules come from (checked 30 December 2026)

- Hours and breaks: https://www.gov.uk/child-employment/restrictions-on-child-employment
- Wolverhampton permits: https://wolverhampton.gov.uk/news/employers-and-parents-reminded-childrens-rights-workplace
- Wolverhampton allowed and barred workplaces: https://wolverhampton.gov.uk/news/protecting-childrens-rights-workplace-0

The app's notes on workshops and kitchens are cautious guidance. The council's child employment team has the final say.
