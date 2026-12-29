# Changelog

All notable changes to Chronolist are documented here.
The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and the project uses [Semantic Versioning](https://semver.org/).

## [Unreleased]

### Added
- PROGRAM > MINIMIZE TO TRAY (off by default): closing or minimizing the window hides Chronolist in the tray next to the clock instead of the taskbar, and AUTO-CHECK keeps running. Click the tray icon to open the window again; right-click > Exit quits Chronolist. With START MINIMIZED, Chronolist then starts in the tray.
- Running from source: when chronolist.py is started by double-click, the extra console window is hidden. Started from an open terminal, the console stays visible.

## [4.3.1] - 2026-11-29

### Fixed
- New year: on January 1 (or at the first start in the new year) every channel gets its new year card, also while Chronolist keeps running. The new year is selected for START, sits right after the previous year, and gets AUTO if the previous year had it, so AUTO-CHECK keeps adding new videos without any manual step.

## [4.3.0] - 2026-11-29

### Added
- Search terms in custom lists can use modifiers: a term in quotes only matches whole words ("GTA VI" finds "GTA VI Trailer" but no longer "GTA Vice City"), and a star at the end means "word starts with" (zelda* finds "Zelda" and "Zeldas"). Terms without either work as before.
- The list editor no longer shows excluded videos that don't match the rules anyway, and saving the list removes them from its exclusions.

## [4.2.1] - 2026-11-13

### Changed
- Log lines of a run or check for a channel that isn't shown start with that channel's handle in cyan.
- AUTO-CHECK with an interval remembers its last check across restarts: after a restart the next check follows the interval instead of running again after one minute. If the last check is longer ago than the interval, it still runs one minute after the start.

## [4.2.0] - 2026-11-08

### Added
- Custom lists can include videos from other channels in your channel list (VIDEOS FROM in the list editor), for example a main channel plus its live channel. The matches of all chosen channels are mixed in by upload time, the preview shows which channel each video comes from, and a channel that was never scanned is scanned on the next run. AUTO-CHECK of such a list also looks for new uploads on the other channels. Videos found without an exact upload time (channel page in Edge) are dated through the API as soon as quota is available (1 unit per 50), and the next run moves them to the right place.

### Changed
- Clicking a link in the log opens it in your default browser; right-click copies it.

### Fixed
- Shorts uploaded after the channel's shorts list was read once could slip into the current year and into custom lists. New uploads found through the API are now checked against the latest shorts (usually 1 unit), and shorts that already slipped in are removed from the playlists.

## [4.1.0] - 2026-11-08

### Added
- OPEN button on every year and list card that has a playlist: opens it on YouTube in your default browser (all parts if a year is split). The OPEN and AUTO buttons have their own tooltips.
- The playlist check (CHECK, and after each run) finds videos that don't belong in the playlist. A custom list removes videos that no longer match it (for example after a title change or an exclusion) and names them in the log; a year playlist only names them and leaves them in.
- The playlist check names videos that were added but are no longer visible in the playlist (usually because they are private, deleted or members-only now), with links, and counts unavailable entries.

### Fixed
- Duplicates and other entries that the YouTube page hides (for example a second copy of an unavailable video) were not found when the check read the playlist in Edge. The check now reads through the API, which sees them, and removes such entries through the API (50 units each), since Edge can't reach them. Without quota it reads in Edge as before.

## [4.0.1] - 2026-11-07

### Changed
- Edge works a little faster: 4 to 10 seconds between two batches (was 4 to 12), a short cooldown after every 300 videos (was 250) and the long break after every 1,800 videos (was 1,500).

### Fixed
- Adding to a playlist that was deleted on YouTube stopped the run with "EDGE UPLINK // HTTP 404". Chronolist now creates the playlist again and fills it from the start, also without API quota.
- The update note in the app no longer shows the image line of a release banner as text.

## [4.0.0] - 2026-11-07

### Highlights
- Watch several channels at once: every channel with AUTO-CHECK is checked in the background on its own schedule.
- Reading through the YouTube API, writing through Edge: filling playlists no longer uses up the daily quota.
- Edge works invisibly in the background; a window only opens when you need to sign in to YouTube.
- Switch channels at any time, even while a run is active. The channel list shows where something is happening.
- AUTO-CHECK is easier to set up: switching it on watches the current year and all your lists.
- Custom lists can be public, unlisted or private.

### Added
- Several channels at once: every channel in the channel list with AUTO-CHECK on is checked in the background on its own schedule, even while another channel is shown. Checks that are due at the same time run one after another.
- The log names the channel of each background check, the channel list shows its last check, the new video alert names the channel, and the channel card shows "AUTO // 2 CHANNELS" when more than one channel is active.
- AUTO switch per channel right in the channel list: one click turns that channel's AUTO-CHECK on or off.
- You can switch channels while a run or check is active; it keeps working for its own channel in the background. The channel list marks that channel with a blinking status (e.g. EDGE UPLINK), and switching back shows its progress again.
- PROGRAM > YOUTUBE SIGN-IN opens Edge so you can sign in to YouTube once. The sign-in is kept.
- PROGRAM > USE API FOR EVERYTHING (off by default): adds videos through the API as before. 1,000 units of the daily quota stay free for AUTO-CHECK; after that Chronolist continues in Edge.
- A one-time notice on start explains how Chronolist works with YouTube and the risk of automating the YouTube website.
- Custom lists have their own visibility (public, unlisted or private), chosen in the list editor. A change is applied to the existing playlist on the next run.
- Switching on AUTO-CHECK while no card has AUTO yet turns AUTO on for the current year and all custom lists. New lists start with AUTO on when AUTO-CHECK is on.
- A playlist that was deleted on YouTube is noticed on the next run or check (1 API unit per playlist) and created and filled again.
- While videos are being added, the log shows a line with moving dots (also after each cooldown), so you can see that a run is still working, even in another channel.

### Changed
- API for reading, Edge for writing: Chronolist reads through the YouTube API (finding videos, checking playlists, which costs almost no quota) and does everything that changes a playlist in Edge: creating playlists and adding, removing and sorting videos. If the quota is used up, reading continues on the channel page in Edge.
- The FALLBACK option is gone because Edge is now the normal way. The AUTO-CHECK card spans the full width.
- Edge runs invisibly in the background, for runs started by hand and for AUTO-CHECK. If Edge is not signed in to YouTube yet, a run started by hand opens a window for the sign-in and then continues in the background; AUTO-CHECK says so in the log and in a notification.
- AUTO-CHECK no longer stops when the API quota is used up; it reads the channel page in Edge instead.
- The status shows EDGE UPLINK instead of BROWSER UPLINK.
- Deleting a custom list adds an OPEN PLAYLIST link to the log so you can delete its playlist on YouTube right away. If the list never had a playlist, the log says so.

### Fixed
- A due check whose channel has no year or list with AUTO on was skipped without a word; the log now says so.
- An error during a scheduled check could go unnoticed; it is now written to the log.

## [3.5.0] - 2026-11-07

### Added
- Right-click menu in all input fields and the log: cut, copy, paste and select all.
- Channel switcher: CHANNELS on the channel card opens a list of all channels you used. One click switches right away (no API). Each row shows the channel's AUTO-CHECK schedule and its last check with new videos. + ADD CHANNEL enters a new channel; the ✕ (click twice) takes a channel off the list, its data is kept. EDIT in a row edits a channel: fix its name or first year without the API, or LOOK UP AGAIN on YouTube.

### Changed
- Log lines that end in "..." (something is still running) show moving dots while a run is active, so you can see it is still working.

### Fixed
- Picking a TEMPLATE in the list editor no longer replaces filters that are already set (e.g. from a suggestion). It copies name and description; the filter only when none is set yet.
- HIDE DONE did not hide a past year without any videos when it was still checked. Such years are now hidden, and a run or SCAN that finds no videos for a past year unchecks it.

## [3.4.0] - 2026-11-07

### Note
- Updating from 3.3.0 or older inside Chronolist can stop with "The process cannot access the file because it is being used by another process". The new version is already downloaded then. Close Chronolist, delete (or rename) Chronolist.exe in its folder, rename Chronolist.new.exe to Chronolist.exe and start it. From this version on, Chronolist finishes the update by itself after closing.

### Added
- Export and import custom lists: EXPORT in the list editor saves one list, EXPORT ALL under the cards saves all lists of the channel in one file. IMPORT reads such a file and adds the lists as new lists (a name that already exists gets "(2)"). Playlist and progress are not part of the file; single videos the channel does not have are left out.

### Changed
- PLAYLISTS is now called CHANNEL SETTINGS: everything in it applies to the channel shown (playlist templates, visibility, AUTO-CHECK schedule, left-out videos). The card shows the visibility and, with AUTO-CHECK on, the schedule.
- The AUTO-CHECK schedule (interval or fixed times) moved from the PROGRAM settings to the CHANNEL SETTINGS, because it belongs to the channel. NEW VIDEO ALERT stays in the PROGRAM settings under NOTIFICATIONS.
- Playlist templates, visibility and the AUTO-CHECK (on/off and schedule) are now stored per channel. Switching the channel switches them too; a new channel starts with the values of the channel that was active before. Your current values are kept.

### Fixed
- Updating from within Chronolist could fail with "The process cannot access the file because it is being used by another process". Chronolist now closes first and replaces the file afterwards (with several tries, e.g. while the antivirus still checks the download), then starts the new version. If that still fails, the current version starts again and the log says so.
- An own AUTO-CHECK interval (e.g. 75 minutes) was reset to 1 hour when Chronolist restarted.

## [3.3.0] - 2026-11-05

### Added
- API QUOTA display in the header: API units Chronolist used today out of 10,000, as a number and a thin bar (yellow above 80 %, red with the reset time when the quota is used up).
- Cards with AUTO show next to the AUTO switch when the AUTO-CHECK last ran and how many videos it added (e.g. "LAST CHECK 14:02 // +2 NEW").
- NEW VIDEO ALERT in the PROGRAM settings: when the AUTO-CHECK added videos, the taskbar icon flashes, and Windows shows a notification if Chronolist is minimized or in the background. Can be switched off.

### Changed
- PROGRAM settings scroll when the screen is too small, so SAVE is always reachable.
- Hint texts in the channel dialog, the API setup and the list editor now use the same readable color as the settings.

## [3.2.0] - 2026-11-03

### Added
- AUTO-CHECK card in the main window: while Chronolist is open it looks for new videos by itself. When it is on, every card (year or custom list) shows an AUTO switch; only cards with AUTO on are kept up to date. It uses only a few API units, is skipped when the quota is used up and never opens the browser.
- Schedule for the AUTO-CHECK in the PROGRAM settings: either an interval (30 minutes, 1, 2 or 6 hours, or your own value in multiples of 5, at least 15 minutes) or up to four fixed times per day.
- START MINIMIZED in the PROGRAM settings: when Chronolist starts with Windows, the window opens minimized in the taskbar.

### Changed
- The main window's option cards are now AUTO-CHECK, FALLBACK, PLAYLISTS and PROGRAM.
- The release notes window uses the same crisp font as the help.
- New logo for the program window, the program icon (Chronolist.exe) and the project page.
- PLAYLISTS settings: the hint text is now easier to read.
- PROGRAM settings: buttons and cards line up, hint texts are easier to read, and BOOT is now START ON BOOT with START MINIMIZED below it (greyed out while START ON BOOT is off).

## [3.1.0] - 2026-11-03

### Added
- SCAN button: loads all videos and titles of the channel without creating or changing any playlist. This makes SUGGESTIONS and custom lists usable right away, for example with a new channel.
- Quota reserve: Chronolist counts the API units it uses and stops a little early, so 20 units are always left to add or change a channel. The count is an estimate (other programs in the same Google project are not counted).
- Enter a channel manually: under "No API quota? Enter the channel manually" in the channel dialog you can give channel ID, name and first year, so no API call is needed. The section opens by itself when the quota is used up.
- Each channel keeps its own view: selected years and lists, their order and HIDE DONE are stored per channel. Switching back to a channel you used before restores everything as it was, without an API call.

### Changed
- PLAYLISTS settings have two tabs, YEARS and CUSTOM LISTS, each with its own title and description template. Lists get the placeholder {name} (the list name); by default the title is just the name and the description reads "{name}: {count} videos by {channel} in upload order." A list's own description (placeholders allowed) still wins. Visibility applies to both.
- After an update, the release notes appear once in their own window instead of in the log.
- Years without any videos (for example before a channel's first upload) are skipped and deselected instead of stopping the run.

## [3.0.1] - 2026-11-01

### Added
- TEXT SIZE in the PROGRAM settings (90, 95, 100, 105 or 110 %). The default 100 % is larger than before, so text is easier to read on large screens; dialogs never grow larger than the screen. The list editor now uses two columns so it stays compact.

### Changed
- Custom list editor: the keyword fields are now ANY OF / ALL OF / NONE OF under one sentence ("a video is included if its title contains ..."), each with a short hint, and a line below sums up what your input means (e.g. "Matches: (minecraft OR zelda) AND season 1, but NOT live").

## [3.0.0] - 2026-11-01

### Highlights
- Custom lists: collect videos by title keywords into your own playlists (a series, a season, a topic), always in upload order and kept up to date on every run.
- Suggestions: Chronolist finds series in your video titles and prepares a list for each one.
- A real editor for lists: live preview, search, multi-select, exclude / include single videos, year range, own name and description, and templates from existing lists.
- New dashboard: years and lists side by side as TARGETS, large control tiles, HIDE DONE to keep the view short, and links in the log that copy on click.
- Titles are stored while scanning, at no extra quota, which is what makes all of the above possible.
- Thumbnail upload removed: YouTube's API only accepts square playlist images, so set thumbnails in YouTube Studio.

### Added
- SUGGESTIONS button: finds series in the stored titles (same beginning, then an episode number such as "#12", "Folge 3", "Teil 7") and opens the list editor with name and keyword filled in. Series that an existing list already covers are left out. A search box narrows the suggestions by keyword.
- Custom lists can have their own DESCRIPTION (optional). Empty = the description template from the PLAYLISTS settings.
- New list editor offers a TEMPLATE selection when lists already exist (name and filter are copied, not single videos).
- HIDE DONE / SHOW DONE in the TARGETS bar collapses completed cards that are not ticked. Ticked ones (current year, lists) stay visible because they are synced on every start.
- Links in the log copy to the clipboard on click (with a short "link copied" hint).
- Video titles are now stored while scanning (API and channel page, no extra quota). This is the basis for keyword lists.
- Keyword lists: CUSTOM LIST under the years opens an editor with live preview (hit count and titles). Optionally limit a list to a range of years. Exclude single videos or add videos by link/ID. Lists are cards like years (right-click edits) and run after the years.
- Keyword lists (details): a list collects videos by title (any / all / exclude terms, plus single videos added or skipped) and is filled like a year in upload order. Missing titles are loaded from your own playlists (API) or via oEmbed. 

### Changed
- The name of a custom list is now the whole playlist title; the title template from the PLAYLISTS settings only applies to years. Lists that already have a playlist keep their current title.
- Custom list editor: FILTER RESULTS / ALL CHANNEL VIDEOS view, a title search, separate LIST SETTINGS (name) and FILTER (keywords, years) sections, and separate EXCLUDE and INCLUDE buttons. The FILTER always searches all videos (several terms separated by commas), so videos that do not match your keywords can be found and included from either view.
- In the custom list editor you can select several videos (Ctrl/Shift+click, Ctrl+A) and exclude or restore them at once.
- The year list is now called TARGETS (lists and years sit side by side); the button is CUSTOM LIST. Loading missing titles shows count and percent on the list card.
- Cleaner dashboard: only FALLBACK, PROGRAM and PLAYLISTS remain under options. AUTO-RUN and BOOT moved to the program settings.
- Aligned layout: both columns share one grid. START / PAUSE / STOP / CHECK are large tiles as tall as the channel card, all list and option cards have the same height, and right edges line up.
- Skipping ahead to the next ready year is now always on; the SKIP AHEAD switch is gone.

### Removed
- The optional playlist thumbnail upload. YouTube's API only accepts square playlist images (the Studio crops them itself), so the feature was dropped. Set thumbnails in YouTube Studio. Already uploaded thumbnails stay as they are; the old `thumbs` folder in your data folder can be deleted.
- BATCH LIMIT (videos per year and run).

### Fixed
- The progress display no longer freezes (log, PAUSE/STOP stuck) when a custom list reports progress.
- A card no longer says COMPLETE while the run is still working on it (e.g. repairing a playlist). It shows SYNCING, and the repair shows what it is doing from the first moment.
- Window position is now remembered reliably on Windows (also on a second monitor and when maximized). Before, often only the size was restored.

## [2.11.0] - 2026-11-01

### Added
- ALL / NONE next to the year list selects or deselects every year with one click.
- Overall progress of all years (percent and bar) next to the year list.
- Overview of left-out videos (shorts) with titles and links: click the log line "… REMOVED // SHOW ›" or LEFT OUT in the playlist settings.
- Chronolist remembers the window size and position (and whether it was maximized), as long as that monitor is still connected.
- Shorts are left out (detected through the channel's shorts list via the API); livestreams stay in, since some channels used them for regular content such as extra perspectives. After the update every playlist is checked and repaired once.
- The current year (in January also the previous one) is kept up to date: on every run new uploads are appended. It stays selected when done. New channels now select the current year too.
- Years with more than 5,000 videos are split automatically into "Part 1", "Part 2", … (YouTube's playlist limit). Checking and repairing work per part.
- Year cards show what is happening right now with progress (reading the channel page, adding, sorting, checking the playlist), on the card of the year it concerns, e.g. the pre-scan of the next year.
- With FALLBACK on, video lists come from the channel's videos page sorted by oldest (in the Edge window). This is complete, needs no API quota and replaces the gappy API date search for old years. Unscanned years can now be filled entirely without quota.
- Years found earlier through the date search are checked against the channel page; missing videos are added to the playlist and moved to the right position. The whole order is checked each time, so an interrupted repair is completed on the next run.
- After an in-app update, the changelog of the new version is shown once in the log.

### Changed
- The running year's glow pulses more visibly.
- The help button just says HELP.
- PROGRAM and PLAYLISTS settings can be opened during a run. Playlist changes apply to playlists created from then on; a language change restarts Chronolist only after the run.
- Much faster duplicate check: Chronolist remembers the batch in flight and after STOP or on the next start checks only that batch instead of reading the whole playlist. The full check runs at the end of a year and with CHECK; the interval check during a run is gone. Reading a playlist is also faster.
- Browser fallback is faster: 30 videos per batch (was 20), 4 to 12 seconds between batches (was 10 to 25), a short break of about 20 seconds every 250 videos (was about 1 minute every 150) and a long break of about 4 minutes every 1500 videos (was about 10 minutes every 750).
- A new release is shown as a green UPDATE button next to HELP instead of a small text tag. In narrow windows HELP shrinks to "?" so the button always fits.
- Larger, brighter text in the update dialog.

## [2.10.0] - 2026-10-31

### Added
- Year order by drag & drop. Selected years are processed from top to bottom in that order.
- The icon of the running year is a pause/resume button.
- Year cards show their state by color: cyan when running right now, yellow when started and waiting, blue-gray when not started, dimmed green with a check mark when done.
- Years that can only continue after the daily API reset are marked "NEEDS API" in red, with the reset time.

### Changed
- Selected years are simply worked through one after another. Chronolist no longer adds years on its own; SKIP AHEAD only picks from the selected years.
- For a new channel all completed years are selected by default.
- Finished years are deselected automatically.
- Browser fallback: 20 videos per batch (was 15), 10 to 25 seconds between batches (was 15 to 30).

### Fixed
- SKIP AHEAD now continues with the next selected year that is ready or in progress, instead of jumping to a new year behind it.

## [2.9.0] - 2026-10-31

### Added
- Updates inside the app (exe only): click the green update tag in the header, confirm, and Chronolist downloads the new release, replaces itself and restarts. Settings, sign-in and progress are kept. Not possible during a run.

### Changed
- The playlist check during a run now happens every 750 videos instead of every 100. Checks on start, after STOP and at the end of a year stay.

### Fixed
- Restarting the exe (language change) now starts a fully independent new instance.

## [2.8.0] - 2026-10-31

### Added
- Playlist settings in the app (no more editing `settings.json`): title and optional description with placeholders `{channel}`, `{handle}`, `{year}` and `{count}`, insert buttons and a live preview.
- Playlist visibility: public, unlisted or private.
- Optional thumbnail per year (JPG/PNG, max 2 MB). Can be picked before the playlist exists and is uploaded via the API as soon as the playlist exists (experimental).
- Program settings, separate from the playlist settings: language (English / German) and update check on/off. A language change switches interface, tooltips, help and log completely and restarts Chronolist. The default follows the system language.

### Changed
- All action buttons are yellow and, like the panels, have a single cut corner at the bottom right.
- The title in the header is plain red without the glitch effect.
- Default playlist title and description follow the selected language. Existing installations keep their previous templates.
- Development builds are marked with a `-dev` suffix (e.g. `2.8.0-dev`). The update check treats them as newer than every earlier release but older than the final release with the same number.

## [2.7.0] - 2026-10-31

First public release.

### Added
- Update check: on launch, Chronolist asks GitHub once for the latest release and shows a green `UPDATE` tag in the header when a newer version exists. Can be turned off with `"check_updates": false` in `settings.json`.
- Configurable playlist title and description via `playlist_template` and `description_template` in `settings.json` (placeholders `{channel}` and `{year}`).
- "Updates" and "About" sections in the in-app help, including license, repository link and a note that the tool was written entirely with Claude (Anthropic).
- Windows icon (`assets/chronolist.ico`) and automated Windows builds via GitHub Actions.

### Changed
- Neutral UI texts and examples; no personal names or channel-specific defaults.

### Removed
- Migration code for the private predecessor (old file layout and old autostart entry).

## Earlier versions

Versions before 2.7.0 were developed privately and are not published.

[Unreleased]: https://github.com/LooneyN/chronolist/compare/v4.3.1...HEAD
[4.3.1]: https://github.com/LooneyN/chronolist/compare/v4.3.0...v4.3.1
[4.3.0]: https://github.com/LooneyN/chronolist/compare/v4.2.1...v4.3.0
[4.2.1]: https://github.com/LooneyN/chronolist/compare/v4.2.0...v4.2.1
[4.2.0]: https://github.com/LooneyN/chronolist/compare/v4.1.0...v4.2.0
[4.1.0]: https://github.com/LooneyN/chronolist/compare/v4.0.1...v4.1.0
[4.0.1]: https://github.com/LooneyN/chronolist/compare/v4.0.0...v4.0.1
[4.0.0]: https://github.com/LooneyN/chronolist/compare/v3.5.0...v4.0.0
[3.5.0]: https://github.com/LooneyN/chronolist/compare/v3.4.0...v3.5.0
[3.4.0]: https://github.com/LooneyN/chronolist/compare/v3.3.0...v3.4.0
[3.3.0]: https://github.com/LooneyN/chronolist/compare/v3.2.0...v3.3.0
[3.2.0]: https://github.com/LooneyN/chronolist/compare/v3.1.0...v3.2.0
[3.1.0]: https://github.com/LooneyN/chronolist/compare/v3.0.1...v3.1.0
[3.0.1]: https://github.com/LooneyN/chronolist/compare/v3.0.0...v3.0.1
[3.0.0]: https://github.com/LooneyN/chronolist/compare/v2.11.0...v3.0.0
[2.11.0]: https://github.com/LooneyN/chronolist/compare/v2.10.0...v2.11.0
[2.10.0]: https://github.com/LooneyN/chronolist/compare/v2.9.0...v2.10.0
[2.9.0]: https://github.com/LooneyN/chronolist/compare/v2.8.0...v2.9.0
[2.8.0]: https://github.com/LooneyN/chronolist/compare/v2.7.0...v2.8.0
[2.7.0]: https://github.com/LooneyN/chronolist/releases/tag/v2.7.0
